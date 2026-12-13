# R051 finite comparisons

The current article is main.tex at the project root. Compile it with pdfLaTeX. The authors and acknowledgements are retained from the earlier article, available as previous-main.tex.

Run `python3 R051/verify-R051.py` from the project root with Python 3.10 or later. Use the default interpreter settings with assertions enabled. The script reads the table directly from main.tex and uses exact rational arithmetic to reconstruct the 190 intervals from ledger.csv. It checks every field against joined.csv.

The ledger comes from the Change of Basis Project at revision 386c0473ece2a12587eaa507856d592db79d7045. The paper lists the sources of the ordinary and switching estimates and of the low and high ranges. The script checks the finite comparisons in Section 4.
