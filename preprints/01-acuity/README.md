# The Acuity of Exact Generation

Yifan Zhu · Preprint

The LaTeX source is self-contained. Compile with Tectonic 0.17.0 from the extracted directory.

~~~sh
tectonic the-acuity-of-exact-generation.tex
~~~

## Selected checks

The first three theorems cover one-sample cost, universal uncertainty and the block threshold. The remaining checks cover selected critical regimes, finite profiles and the Gaussian example. Run with Python 3.10 or later and assertions enabled. These scripts check finite examples. The analytical proofs are in the paper.

~~~sh
python -m pip install z3-solver numpy scipy
python -B audit.py
python -B flags.py
python -B profiles.py
python -B slips.py
~~~

AI systems assisted with mathematical derivations, computational checks and parts of the writing.
