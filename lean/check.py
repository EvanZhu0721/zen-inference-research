"""Rebuild each proof from source and inspect dependencies with Lean 4.10.0.

Set LEAN_PATH to the prebuilt mathlib4 v4.10.0 library and its dependencies,
or run this program under 'lake env' from that checkout. No compiled proof
objects from this project are reused. Each source file is a top-level module, including cross-chapter imports.
"""
import argparse
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
AUDIT = r"""
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[__NAMES__]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let mut checks := 0
    let mut explicitNames := #[]
    let mut st : CollectAxioms.State := {}
    for c in env.header.moduleData[idx.toNat]!.constants do
      if c.isUnsafe && c.name.isInternal then continue
      if c.isUnsafe then throwError "unsafe declaration {c.name}"
      match c with
      | .axiomInfo _ => throwError "axiom {c.name}"
      | .thmInfo _ =>
        checks := checks + 1
        if !c.name.isInternal then
          explicitNames := explicitNames.push c.name.toString
      | _ => pure ()
      let (_, next) := ((CollectAxioms.collect c.name).run env).run st
      st := next
    for a in st.axioms do
      unless allowed.contains a do
        throwError "unapproved axiom {a} in {mod}"
    IO.println s!"MODULE {mod} {checks} {st.axioms.qsort Name.lt |>.toList}"
    for n in explicitNames.qsort (fun a b => decide (a < b)) do
      IO.println s!"NAME {mod} {n}"
"""

def modules(dirs):
    sources = {}
    for path in HERE.glob("*/*.lean"):
        sources.setdefault(path.stem, []).append(path)
    targets = []
    for folder in dirs:
        roots = sorted(folder.glob("*.lean"))
        if not roots:
            raise SystemExit(f"No proof files in {folder}.")
        targets.extend(p.stem for p in roots)
    order = []
    def visit(name, seen):
        if name in seen:
            raise ValueError(f"Local cycle at {name}")
        if name in order:
            return
        if len(sources[name]) != 1:
            raise SystemExit(f"Ambiguous module {name}: {sources[name]}")
        path, = sources[name]
        src = path.read_text(encoding="utf-8")
        if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?(?:unsafe|axiom)\b", src):
            raise SystemExit("Unexpected declaration in " + name)
        for dep in re.findall(r"(?m)^import\s+([A-Za-z0-9_'.]+)", src):
            if dep in sources:
                visit(dep, seen | {name})
        order.append(name)
    for name in targets:
        visit(name, set())
    return {name: sources[name][0] for name in order}


def check(dirs, lean, show_names):
    order = modules(dirs)
    with tempfile.TemporaryDirectory(prefix="read-lean-") as tmp:
        build = Path(tmp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            [tmp] + [str(Path(d).resolve()) for d in env.get("LEAN_PATH", "").split(os.pathsep) if d])
        def run(*args):
            p = subprocess.run([lean, "-j", "1", "-DwarningAsError=true", *args],
                               cwd=build, env=env, text=True, encoding="utf-8",
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode:
                raise SystemExit(f"{args[-1]} failed\n{p.stdout}")
            return p.stdout
        for name, path in order.items():
            print("CHECK", path.relative_to(HERE).as_posix(), flush=True)
            shutil.copyfile(path, build/(name+".lean"))
            run("-o", name+".olean", name+".lean")
        src = "import Lean.Elab.Print\n" + "".join(f"import {n}\n" for n in order)
        src += AUDIT.replace("__NAMES__", ", ".join("`"+n for n in order))
        (build/"VerifyModules.lean").write_text(src, encoding="utf-8")
        output = run("VerifyModules.lean")
        if sum(line.startswith("MODULE ") for line in output.splitlines()) != len(order):
            raise SystemExit(output)
        for line in output.splitlines():
            if line.startswith("MODULE ") or (show_names and line.startswith("NAME ")):
                print(order[line.split()[1]].parent.name, line, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", nargs="*")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--names", action="store_true", help="Include non-internal theorem names")
    args = parser.parse_args()
    version = subprocess.check_output([args.lean, "--version"], encoding="utf-8").strip()
    print(version, flush=True)
    if "version 4.10.0," not in version:
        raise SystemExit("Expected Lean 4.10.0")
    dirs = [HERE/n for n in args.directories] or sorted({p.parent for p in HERE.glob("*/*.lean")})
    check(dirs, args.lean, args.names)
