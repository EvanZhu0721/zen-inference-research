# The Calculus of Exact Generation

Yifan Zhu · Preprint

The LaTeX source is self-contained. Compile with Tectonic 0.17.0 from the extracted directory.

~~~sh
tectonic the-calculus-of-exact-generation.tex
~~~

## Selected checks

The checks cover private samples, the three-coin construction, binary refinement chains and signal processing. The last script imports the first. Its per-step inequality uses the sharp constant in the proof of Theorem 9. Run with Python 3.10 or later and assertions enabled. These scripts check finite examples. The analytical proofs are in the paper.

~~~sh
python -B private.py
python -B three.py
python -B stages.py
~~~

AI systems assisted with mathematical derivations, computational checks and parts of the writing.
