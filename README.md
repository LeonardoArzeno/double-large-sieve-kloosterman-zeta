# A Double Spectral Large Sieve for Trilinear Kloosterman Fractions, Unbalanced Convolutions, and the Twisted Second Moment of $\zeta(\frac{1}{2}+it)$ up to $T^{164/303}$

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))  
**Version:** `v1.1.0` (December 22, 2026)  
**Preprint:** [`paper/double_large_sieve_kloosterman_zeta.pdf`](paper/double_large_sieve_kloosterman_zeta.pdf) (LaTeX source [`paper/double_large_sieve_kloosterman_zeta.tex`](paper/double_large_sieve_kloosterman_zeta.tex))  
**MSC 2020:** Primary 11L05; Secondary 11F72, 11M06, 11N37

Self-contained manuscript, independent Python linear-programming/numerical verification suite, and Lean 4 formalization resolving the program suggested in Footnote 4 of Pascadi (`arXiv:2611.34917v1`) by keeping the quadruple of auxiliary variables $(a_1, a_1', a_2, a_2') \sim A$ inside the second Cauchy–Schwarz step and applying a double spectral large sieve with unweighted outer Cauchy–Schwarz ($w_{\tilde\omega} \equiv 1$ on $\Omega^*$).

## Main Results

1. **Balanced Trilinear Kloosterman Fractions — Pure $\ell^2$ in $\alpha, \beta$ (`Theorem 1.1`):**
   Using Kim–Sarnak's bound $\theta = 7/64$, uniformly for $M \asymp N$, $\vartheta = 1$, and $1 \le A \le N^{25/164}$,
   $$\bigl|\mathcal{K}(\alpha, \beta, \nu; 1)\bigr| \;\ll\; N^{1 - \frac{25}{328} + o(1)}\,A^{1/4}\,\|\alpha\|_2\,\|\beta\|_2\,\|\nu\|_4,$$
   saving $N^{25/328 - o(1)} A^{1/2}$ ($25/328 \approx 0.07622$) for flat weights $\nu_a$ (and $N^{1/12 - o(1)} A^{1/2}$ up to $A \le N^{1/6}$ under Selberg's eigenvalue conjecture $\theta = 0$).

2. **Unbalanced Trilinear Bound with Bounded $\beta$ (`Theorem 1.2`) and Small-$A$ Selberg-Free Bound (`Theorem 1.3`):**
   - For $M \ge N$ and pointwise-bounded $\beta$, pure $\ell^2$-norms hold in both $\alpha$ and $\nu$ without needing $G_2$-saving.
   - For $1 \le A \ll N^{1/24}$, a level-averaged Weil bound in `Lemma 2.13` of Pascadi achieves $N^{1/12 - o(1)} A^{1/2}$ using only the elementary Selberg bound $\theta_{\max} \le 1/4$ (no Kim–Sarnak input).

3. **Twisted Second Moment of $\zeta(\frac{1}{2}+it)$ (`Theorem 1.4` & `Corollary 1.5`):**
   An asymptotic formula with power saving holds for Dirichlet polynomials of length $Y = T^\sigma$ with
   $$\sigma \;<\; \frac{164}{303} \;\approx\; 0.541254$$
   unconditionally (surpassing both Pascadi's unconditional $207/389 \approx 0.532134$ and his Selberg-conditional $8/15 \approx 0.533333$; under Selberg's conjecture, $\sigma < 6/11 \approx 0.545455$).

4. **Unbalanced Convolutions in Arithmetic Progressions (`Theorem 1.6`):**
   Equidistribution holds up to
   $$Q \;\le\; x^{-\varepsilon}\min\!\left\{\frac{x^{164/303}}{N^{467/303}},\;\; \frac{x^{164/303}}{|a|^{16/303} N^{451/303}},\;\; \frac{x^{3/4}}{|a|^{1/4} N}\right\},$$
   improving Pascadi's `Corollary 1.4` ($x^{207/389-\varepsilon} N^{-468/389}$) for fixed $a$ whenever $N < x^{1075/39859} \approx x^{0.02697}$ and raising the limiting level of distribution at $N = x^{o(1)}$ to $164/303$.

5. **Nearly Balanced Convolutions in Arithmetic Progressions (`Theorem 1.7`, $N > X^{1/2}$):**
   For $X = MN$ and $X^{1/2} \le Q \le N X^{-\sigma}$, equidistribution holds whenever
   $$\max\!\left(1,\, \frac{|a| Q}{N}\right)^{\!16} N^{467} \;\le\; X^{164 - \sigma} Q^{164}$$
   unconditionally (and $\max(1, |a|Q/N) N^{34} \le X^{12 - \sigma} Q^{12}$ under Selberg's conjecture). Writing $Q = X^\lambda$ and $N = X^\varrho$ for fixed $a$, the unconditional range $467\varrho - 164\lambda < 164$ strictly contains all previous regions of Fouvry–Radziwiłł (`FR18`), Wright (`Wr26`), and Dong–Robles–Zeindler (`DRZ26` Theorem 1.5) throughout $\frac{1}{2} \le \lambda < \varrho$, raising $\varrho$ at $\lambda = \frac{1}{2}$ to $\frac{246}{467} = \frac{1}{2} + \frac{25}{934} \approx 0.52677$ and the limiting modulus exponent to $\frac{164}{303} \approx 0.54125$.

## Repository Structure

- `paper/double_large_sieve_kloosterman_zeta.tex` & `paper/double_large_sieve_kloosterman_zeta.pdf`: Complete self-contained `amsart` manuscript.
- `scripts/verify_double_ls_kloosterman.py` & `scripts/verify_double_ls_kloosterman_output.txt`: Exact rational arithmetic, LP dominance verification over all non-generic divisor blocks $(G_0, G_1, G_2, D, D_0)$, $80 \times 80$ unbalanced grid check, and brute-force verification of the compatibility identity and three-stratum collision bounds.
- `lean/DoubleLargeSieveKloosterman.lean` & `lean/DoubleLargeSieveKloosterman_compile.log`: Lean 4 (`v4.36.0` + Mathlib, zero `sorry`, standard axioms only) formalization of the polynomial compatibility identity, Stratum I injectivity, LP dominance over $\mathbb{Q}$, and exact rational exponent identities.

## Reproducing All Verification Checks

```bash
# 1. Run Python rational/LP/brute-force verification suite (Python 3.10+, numpy, scipy):
python scripts/verify_double_ls_kloosterman.py

# 2. Verify Lean 4 formalization (Lean v4.36.0 + Mathlib):
lake env lean lean/DoubleLargeSieveKloosterman.lean

# 3. Compile manuscript PDF:
pdflatex paper/double_large_sieve_kloosterman_zeta.tex
pdflatex paper/double_large_sieve_kloosterman_zeta.tex
```

## License

Code: MIT License. Manuscript/PDF: CC BY 4.0.
