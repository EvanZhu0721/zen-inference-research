# Critical Exponents in Generation and Batched Bandits

Yifan Zhu · Preprint

The LaTeX source is self-contained. Compile with Tectonic 0.17.0 from the extracted directory.

~~~sh
tectonic critical-exponents-in-generation-and-batched-bandits.tex
~~~

## Selected checks

The scripts check finite bounds, the reference policy and the path optimization. The generating problem uses Theorem 5 and Proposition 4 of The Acuity of Exact Generation. Run with Python 3.10 or later and assertions enabled. These scripts check finite examples. The analytical proofs are in the paper.

~~~sh
python -m pip install numpy scipy mpmath cvxpy clarabel
python -B bounds.py
python -B policy.py
python -B check.py
~~~

AI systems assisted with mathematical derivations, computational checks and parts of the writing.
