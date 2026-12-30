/-! Integer verification of the three-level double-mask rule.
Each charge is unnormalised. The second coordinate counts calls three
levels below the root, in thirds. The third counts calls two levels below.
Both symmetrisations sum rather than average, even on repeated factors. -/

namespace DoubleMask

structure Fee where
  mass : Nat
  t3 : Nat
  g : Nat

def plus (a b : Fee) : Fee :=
  ⟨a.mass + b.mass, a.t3 + b.t3, a.g + b.g⟩

def scale (n : Nat) (a : Fee) : Fee :=
  ⟨n * a.mass, n * a.t3, n * a.g⟩

def times (a b : Fee) : Fee :=
  ⟨a.mass * b.mass, a.mass * b.t3 + a.t3 * b.mass,
    a.mass * b.g + a.g * b.mass⟩

def sym {α : Type} (a b c : α → Fee) (x y z : α) : Fee :=
  let pair := fun i j => plus (times (b i) (c j)) (times (b j) (c i))
  plus (times (a x) (pair y z))
    (plus (times (a y) (pair x z)) (times (a z) (pair x y)))

inductive Op where
  | mm | ww | tt | p00 | p01 | p02 | p03 | p12 | p20 | p21 | p30

open Op

def mask (m k : Nat) : Fee := ⟨m, m * k * 3, 0⟩

def pairs (k : Nat) : Nat := (k * (k - 1)) / 2

def gate (a : Op) (k : Nat) : Fee :=
  match a with
  | mm => if 2 ≤ k then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩
  | ww => if k < 2 then ⟨1, 0, 1⟩ else ⟨0, 0, 0⟩
  | tt => if k = 2 then ⟨1, 8, 0⟩ else if k = 3 then ⟨1, 6, 0⟩ else ⟨0, 0, 0⟩
  | p00 => mask 1 0
  | p01 => mask (3 - k) 1
  | p02 => mask (pairs (3 - k)) 2
  | p03 => mask (if k = 0 then 1 else 0) 3
  | p12 => mask (if k = 1 then 1 else 0) 3
  | p20 => mask (pairs k) 2
  | p21 => mask (if k = 2 then 1 else 0) 3
  | p30 => mask (if k = 3 then 1 else 0) 3

abbrev Block := Nat × Nat × Nat

def child (a b c : Op) (x : Block) : Fee :=
  sym (gate a) (gate b) (gate c) x.1 x.2.1 x.2.2

def op000000 := child p00 p00 p00
def op0000WW := child p00 p00 ww
def op00MMMM := child p00 mm mm
def op00MMTT := child p00 mm tt
def op00TTTT := child p00 tt tt
def op00WWWW := child p00 ww ww
def op01MMMM := child p01 mm mm
def op01TTTT := child p01 tt tt
def op02MMMM := child p02 mm mm
def op02MMTT := child p02 mm tt
def op03MMMM := child p03 mm mm
def op03MMTT := child p03 mm tt
def op03TTTT := child p03 tt tt
def op12MMMM := child p12 mm mm
def op12MMTT := child p12 mm tt
def op2020MM := child p20 p20 mm
def op2020TT := child p20 p20 tt
def op2021MM := child p20 p21 mm
def op2021TT := child p20 p21 tt
def op2030TT := child p20 p30 tt
def op20MMMM := child p20 mm mm
def op2121MM := child p21 p21 mm
def op2121TT := child p21 p21 tt
def op2130MM := child p21 p30 mm
def op2130TT := child p21 p30 tt
def op21MMMM := child p21 mm mm
def op3030MM := child p30 p30 mm
def op3030TT := child p30 p30 tt
def op30TTTT := child p30 tt tt
def opMMMMMM := child mm mm mm
def opMMMMWW := child mm mm ww
def opMMTTWW := child mm tt ww
def opMMWWWW := child mm ww ww
def opTTTTWW := child tt tt ww
def opWWWWWW := child ww ww ww

def table (x y z : Block) : Fee :=
  (plus
    (plus
      (plus
        (plus
          (plus
            (scale 134838 (sym op000000 op2020TT op2020TT x y z))
            (plus
              (scale 2094552 (sym op000000 op2021MM opMMMMMM x y z))
              (scale 7550928 (sym op000000 op20MMMM op21MMMM x y z))))
          (plus
            (scale 235818 (sym op000000 op20MMMM opMMMMMM x y z))
            (plus
              (scale 64675908 (sym op000000 op30TTTT opMMMMWW x y z))
              (scale 9929304 (sym op0000WW op00TTTT op2030TT x y z)))))
        (plus
          (plus
            (scale 44288532 (sym op0000WW op01MMMM op01MMMM x y z))
            (plus
              (scale 148673880 (sym op0000WW op01MMMM op12MMMM x y z))
              (scale 5455188 (sym op0000WW op01TTTT op2030TT x y z))))
          (plus
            (plus
              (scale 37514907 (sym op0000WW op02MMMM op2130TT x y z))
              (scale 90145224 (sym op0000WW op03MMMM op03MMMM x y z)))
            (plus
              (scale 60096816 (sym op0000WW op03MMMM op2121MM x y z))
              (scale 14240124 (sym op0000WW op12MMMM op12MMMM x y z))))))
      (plus
        (plus
          (plus
            (scale 24119208 (sym op0000WW op12MMMM op2030TT x y z))
            (plus
              (scale 14978520 (sym op0000WW op2130MM op3030MM x y z))
              (scale 52402869 (sym op0000WW op2130TT opMMMMWW x y z))))
          (plus
            (plus
              (scale 126275436 (sym op0000WW op30TTTT opMMMMWW x y z))
              (scale 3110400 (sym op00MMMM op00MMMM op2121MM x y z)))
            (plus
              (scale 4975020 (sym op00MMMM op00MMMM op21MMMM x y z))
              (scale 18082440 (sym op00MMMM op2021MM opMMMMWW x y z)))))
        (plus
          (plus
            (scale 20761596 (sym op00MMMM op21MMMM opMMMMWW x y z))
            (plus
              (scale 33562188 (sym op00MMMM opMMMMMM opMMMMWW x y z))
              (scale 88850520 (sym op00MMTT op2130TT opMMWWWW x y z))))
          (plus
            (plus
              (scale 37183860 (sym op00TTTT op30TTTT opMMWWWW x y z))
              (scale 7781508 (sym op00WWWW op2121TT op2130TT x y z)))
            (plus
              (scale 44288532 (sym op01MMMM op01MMMM opMMWWWW x y z))
              (scale 148673880 (sym op01MMMM op12MMMM opMMWWWW x y z)))))))
    (plus
      (plus
        (plus
          (plus
            (scale 22212630 (sym op01MMMM op2030TT opMMWWWW x y z))
            (plus
              (scale 45346230 (sym op01MMMM op30TTTT opMMWWWW x y z))
              (scale 3672720 (sym op02MMMM op02MMMM op2121MM x y z))))
          (plus
            (scale 14690880 (sym op02MMMM op12MMMM op2121MM x y z))
            (plus
              (scale 17420346 (sym op02MMTT op03TTTT op3030TT x y z))
              (scale 90145224 (sym op03MMMM op03MMMM opMMWWWW x y z)))))
        (plus
          (plus
            (scale 3731022 (sym op03MMMM op2030TT opWWWWWW x y z))
            (plus
              (scale 34840692 (sym op03MMTT op12MMTT op3030MM x y z))
              (scale 60096816 (sym op03TTTT op2121MM opMMWWWW x y z))))
          (plus
            (plus
              (scale 44798994 (sym op03TTTT op3030MM opWWWWWW x y z))
              (scale 3731022 (sym op03TTTT op30TTTT opMMTTWW x y z)))
            (plus
              (scale 14690880 (sym op12MMMM op12MMMM op2121MM x y z))
              (scale 14240124 (sym op12MMMM op12MMMM opMMWWWW x y z))))))
      (plus
        (plus
          (plus
            (scale 3595680 (sym op2020MM op2130MM op2130TT x y z))
            (plus
              (scale 79904 (sym op2020TT op2030TT op2030TT x y z))
              (scale 319616 (sym op2020TT op2030TT op2130TT x y z))))
          (plus
            (plus
              (scale 477312 (sym op2020TT op2030TT opWWWWWW x y z))
              (scale 6402768 (sym op2020TT op2130TT opWWWWWW x y z)))
            (plus
              (scale 639232 (sym op2021TT op2030TT op2030TT x y z))
              (scale 18941376 (sym op2021TT op2130TT opWWWWWW x y z)))))
        (plus
          (plus
            (scale 5433472 (sym op2030TT op2121TT op2130TT x y z))
            (plus
              (scale 10968744 (sym op2030TT op2121TT opWWWWWW x y z))
              (scale 2876544 (sym op2121TT op2130TT op2130TT x y z))))
          (plus
            (plus
              (scale 17425044 (sym op2121TT op2130TT opWWWWWW x y z))
              (scale 8506296 (sym op2121TT op3030TT opTTTTWW x y z)))
            (plus
              (scale 49367880 (sym op21MMMM opMMMMWW opMMMMWW x y z))
              (scale 31266324 (sym op3030TT op3030TT opMMWWWW x y z))))))))

def den : Nat := 18101556 * 6^4

def check (x y z : Block) : Bool :=
  let f := table x y z
  let b := if ((x.2.1 / 2) + (y.2.1 / 2) + (z.2.1 / 2) ≥ 2) then den else 0
  f.mass == b &&
  8 * f.t3 + 63 * f.g ≤ 437 * b &&
  3 * f.t3 + 24 * f.g ≤ 166 * b

def blocks : List Block := [(0,0,0), (0,0,1), (0,0,2), (0,0,3), (0,1,1), (0,1,2), (0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)]

def checkTail (x : Block) : List Block → Bool
  | [] => true
  | y :: ys => ((y::ys).all fun z => check x y z) && checkTail x ys

def checkCube : List Block → Bool
  | [] => true
  | x :: xs => checkTail x (x::xs) && checkCube xs

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem head0 : checkTail (0,0,0) [(0,0,0), (0,0,1), (0,0,2), (0,0,3), (0,1,1), (0,1,2), (0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head1 : checkTail (0,0,1) [(0,0,1), (0,0,2), (0,0,3), (0,1,1), (0,1,2), (0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head2 : checkTail (0,0,2) [(0,0,2), (0,0,3), (0,1,1), (0,1,2), (0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head3 : checkTail (0,0,3) [(0,0,3), (0,1,1), (0,1,2), (0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head4 : checkTail (0,1,1) [(0,1,1), (0,1,2), (0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head5 : checkTail (0,1,2) [(0,1,2), (0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head6 : checkTail (0,1,3) [(0,1,3), (0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head7 : checkTail (0,2,2) [(0,2,2), (0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head8 : checkTail (0,2,3) [(0,2,3), (0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head9 : checkTail (0,3,3) [(0,3,3), (1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head10 : checkTail (1,1,1) [(1,1,1), (1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head11 : checkTail (1,1,2) [(1,1,2), (1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head12 : checkTail (1,1,3) [(1,1,3), (1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head13 : checkTail (1,2,2) [(1,2,2), (1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head14 : checkTail (1,2,3) [(1,2,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head15 : checkTail (1,3,3) [(1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head16 : checkTail (2,2,2) [(2,2,2), (2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head17 : checkTail (2,2,3) [(2,2,3), (2,3,3), (3,3,3)] = true := by decide

theorem head18 : checkTail (2,3,3) [(2,3,3), (3,3,3)] = true := by decide

theorem head19 : checkTail (3,3,3) [(3,3,3)] = true := by decide

theorem all_sorted_rows : checkCube blocks = true := by
  simp only [blocks, checkCube,
    head0, head1, head2, head3, head4, head5, head6, head7, head8, head9, head10, head11, head12, head13, head14, head15, head16, head17, head18, head19, Bool.and_self]

#print axioms all_sorted_rows

end DoubleMask
