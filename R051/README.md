# Q248 R051

The English article is Q248-R051.pdf. Its source is Q248-R051.tex. Page 11 contains the example and references. The paper proves the same statement as R050 with a different intermediate argument. All 383 new modules compiled on the 128-vCPU instance. All 587 targeted modules passed leanchecker in the pinned import environment. See validation/complete.tgz for 383 new project modules, 50 reused project modules and 154 additional upstream modules. The remaining 12,574 upstream files were matched to their pinned SHA256 values. The earlier interrupted run is documented separately in validation/r051logs.tgz. The signed manuscript is overleaf/main.pdf with the matching main.tex.

## Checking the finite comparison

From the top directory run `python3 verify-R051.py` using Python 3.10 or newer, without optimization flags. Only the standard library is needed. The program reads the actual LaTeX table and the pinned ledger.csv, recomputes the 190 closed intervals, tests the two cutoffs, cube ceilings, ordinary corrections and tangent inequalities by exact rational arithmetic, checks the overlap, and compares every output field against joined.csv. Its scope is Section 4. It does not prove the character estimates or the switching bounds.

## Lean source layout

The project entry is proof/JPrimes.lean. JFinal gives the quantitative conclusion, JAssembly combines the three ranges and JActual supplies the intermediate theorem. JQuick000 through JQuick018 prove ten comparisons each. JPage modules import these results and the analytical inputs. The 151 OAnch files use the raw numerical comparisons of the Change of Basis Project. The 132 JEndpoint files estimate prices at a separate variable. The new binary prefix is ProductPrefix180456514560. MHigh8 uses the strengthened product estimate. The independent integral comparison in Section 5.1 is a paper alternative to the existing tail bound. The Lean route imports the existing tail result.

## Build plan for a Google Cloud Linux VPS

The proof directory contains a build script adapted from R050. Run `bash verify.sh` in that directory with the approved cloud environment. It assumes Lean 4.36.0 and the corresponding prebuilt Mathlib package tree under /mnt/q248 as in R050. See versions.txt. It requires bash, Python 3.10+, curl, GNU tar, sha256sum and 7za. It downloads the fixed public dependency release and CB archive if necessary. The incremental build succeeded. The incremental replay is complete. The full dependency tree was not rebuilt from scratch. The cloud scripts in validation/complete.tgz record this run and refer to machine-specific paths. First-run logs in research/logs precede the fixes and split. The three final declarations and their axiom sets are printed in statements.log. R050's timing cannot be used as a measured R051 run.

## Sources and scope

The data and adapted Lean code use Change of Basis Project revision 386c0473ece2a12587eaa507856d592db79d7045. See LICENSE, NOTICE and ATTRIBUTION.md. The modified proofs extend ordinary estimates, separate the price argument, and combine selected windows. The directory research contains supporting analysis. Some exploratory files describe earlier plans or alternatives. Q248-R051.tex together with joined.csv defines the selected proof. Research scripts that refer to workspace paths are development records. The standalone numerical verifier is at the archive root.
