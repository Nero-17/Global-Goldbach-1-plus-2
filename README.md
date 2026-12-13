# Global Goldbach 1 plus 2

**A uniform weight for the global 1+2 problem**  
*Transporting the ordinary and switching estimates*  
Nero Ziyu Li and Zihao Shen

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](R051/proof/JPrimes.lean) · [Verification log](R051/validation/statements.log)

## Theorem

For each even integer $N\ge 4$, at least $N/(4\cdot10^{11}\log^2 N)$ distinct primes $p$ have both of the following properties.

- $N-p$ is prime or a product of two distinct primes.
- Some prime divisor of $N-p$ exceeds $N^{3/10}$.

The Lean statement [Ideal51.first_primes](R051/proof/JPrimes.lean) expresses the strict inequality as $N^3 < q^{10}$. The [quantitative and existence theorems](R051/proof/JFinal.lean) include the lower bound for the weighted sum.

## Reading the repository

| Location | Contents |
| --- | --- |
| [paper](paper) | The signed manuscript and Overleaf source tree at commit `9af1902`. The earlier article is [previous-main.tex](paper/previous-main.tex). |
| [R051/proof](R051/proof) | Lean 4.36.0 proof modules, build scripts and pinned dependencies |
| [R051/validation](R051/validation) | Final statements, replay logs, module digests and validation scripts |
| [R051/research](R051/research) | Supporting estimates, alternative arguments and early build logs |
| [R051 report](R051/Q248-R051.md) | Research history and verification scope in Chinese |
| [archives](archives) | R047 through R051, including earlier proof routes and their supporting files |

## Reproduction

From the repository root, run the following commands with Python 3.10 or newer and a LaTeX distribution.

~~~sh
python3 paper/R051/verify-R051.py
cd paper
pdflatex main.tex
pdflatex main.tex
~~~

The Python check reads the table in the signed manuscript and verifies 190 comparisons with exact rational arithmetic. It uses 151 ordinary budgets and 132 switching endpoints.

For Lean, see the [build instructions](R051/README.md), [pinned versions](R051/versions.txt) and [build script](R051/proof/verify.sh). The scripts use a Google Cloud Linux environment with an existing Mathlib tree. Large dependency bundles are fetched separately. The [archived evidence](R051/validation/complete.tgz) contains the original machine-specific scripts, per-module logs and hashes.

## Verification scope

The December 13, 2026 run replayed 383 new project modules, 50 reused project modules and 154 additional upstream modules using Lean's checker in the imported environment. A further 12,574 upstream modules matched the pinned R050 digests. The [three final declarations](R051/validation/statements.log) report only `propext`, `Classical.choice` and `Quot.sound`. The run used cached imports. Section 5.1 gives an alternative integral estimate on paper. The Lean proof invokes the existing tail lemma.

The [final run](R051/validation/complete.tgz) supersedes the incomplete run in `r051logs.tgz`. The first pass located ten interface modules under an incorrect search path. The [retry](R051/validation/retry51.log) records the corrected checks.

## Sources and attribution

See [attribution](R051/ATTRIBUTION.md), [third-party notices](R051/NOTICE) and the [included license](R051/LICENSE) for the adapted materials. The paper lists the sources for the finite-range estimates, the high range, the binary prefix and Dirichlet GRH.
