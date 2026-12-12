# Mixed modular circuits for the alternating group on five letters

This research branch studies the size of circuits for testing whether an ordered
product of permutations in the alternating group on five letters is the identity.
The [draft](bounds.tex) gives partial wire bounds and size bounds under structural
hypotheses. The unrestricted superpolynomial gate lower bound is open here.

For dense quadratic scores, Section 8 gives an exponential lower bound when the
quadratic parts lie near a common low-dimensional space. It also shows how to
extract a space of matrices with large minimum rank from any polynomial-size
representation by quadratic residue tests.

The composite output argument uses [Tomar, Theorem 3.40](https://arxiv.org/pdf/2612.00720v5#page=31).

## Reproduce the checks

From this directory, run the following with Python 3.10 or later and a TeX
installation with pdfLaTeX, Latin Modern, AMS fonts, geometry, microtype and hyperref.

```sh
python3 check.py
mkdir -p build
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build bounds.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build bounds.tex
```

Open `build/bounds.pdf`. The [checks](check.py) exercise finite examples.
They do not verify the general arguments. This is AI-assisted research without
Lean verification or human review.
