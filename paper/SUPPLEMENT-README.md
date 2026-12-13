The files described below accompany the earlier manuscript in previous-main.tex. The current manuscript is main.tex. Its sources and finite checks are listed in R051/README.md.

# Numerical supplement for The global 1+2 Goldbach conjecture

The current finite-range proof is accompanied by
`supplement/auxiliary-estimates.zip`. Extract it to a clean directory
and follow its README. It includes the formulas, their dependency
files, and exact rational or directed replays for all auxiliary
estimates in Section 2. Python 3 with NumPy and Node.js are required.

## Preceding endpoint comparisons

Extract supplement/endpoint-comparisons.zip. Its README gives the
Lean 4.36 entry point, the directed rational replay of the principal
switched comparison, and the shorter marked-square verifier.
The marked-square replay uses twenty signed supports below radius
80 and the wheel bounds thereafter.

The earlier replays below retain their original dependency trees.
Extract each earlier archive to its own directory to reproduce that version.

## Preceding uniform finite sieve

In the extracted finite-sieve-certificate directory, run the following
from its root with Python 3 and Node.js.

| Estimate in the manuscript | Command |
| --- | --- |
| Ordinary principal and terminal bounds | `python -B tmp/q248-unify-ordinary-end-check.py` |
| Ordinary conductor, directed bound | `node work/q248-middle/dec06-unify-conductor-directed.cjs` |
| Ordinary conductor, early support | `python -B work/q248-middle/dec06-unify-conductor-early.py 91` |
| Ordinary conductor, three smallest supports | `python -B work/q248-middle/dec05-physical-terminal-small.py` |
| High marked square | `python -B work/q248-middle/dec06-unify-highsquare-agent.py` |
| High marked square, finite radii | `python -B work/q248-middle/dec06-unify-highsquare-agent.py radius` |
| Switched nonprincipal spectrum | `node work/q248-middle/dec06-spectrum-full-rosser-schoenfeld-check.cjs` |
| Coefficients of the final rational inequality | `python -B work/q248-middle/dec05-final-rational-balance.py` |

See the archive README for the formulas, support conventions and
dependency paths. The final rational comparison checks the displayed
prices for the sieve estimates. The conductor, marked-square and spectral
checks establish separate bounds on the corresponding sieve terms.

## Preceding principal switched estimate

In the principal-switch-certificate archive, the principal comparison is in
`work/q248-middle/dec06-radial-hand-certificate.md`. It gives both the
affine comparison on the six finite intervals and the decreasing-error
estimate from 90 onward. Its endpoint enclosures use rational arithmetic
with a fixed Taylor remainder. The signed prime-harmonic argument, the
second Abel summation and the companion estimates are in
`tmp/q248-paper-short-abel.md`. The auxiliary angular and Selberg sum
estimates are documented in the uniform-sieve archive. The principal
comparison used in the manuscript does not require the interpolation
check in the nested archive.

## Half-line

The elementary half-line endpoint calculation appears in the
manuscript. The independent conservative budget and the support checks
are available as `tail/halfline_budget.py`, `tail/interval_product.py`
and `tail/rosser_weights.py` in the source. The Lean development is in
[section-2-3-lean](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/tree/main/section-2-3-lean).
