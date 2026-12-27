# Degree-four Friedlander–Milnor comparison for SL₂(ℂ) and homological stability of slope 7/4

**Peiwei Wu and Qian Peng**  
December 27, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py)

## Results

- **Theorem A** establishes comparison through degree four for SL₂(ℂ), GL₂(ℂ) and PSL₂(ℂ) at every prime. The fourth integral homology of the discrete group SL₂(ℂ) is divisible.
- **Theorem B** gives relative vanishing for consecutive general and special linear groups over an algebraically closed field of characteristic different from ℓ, with coefficients in 𝔽ℓ, whenever `4d < 7m`. Here m is the larger rank. Over ℂ the comparison in rank n holds for `4(i+1) < 7(n+1)` with finite abelian coefficients.
- **Theorem C** gives étale comparison in that range and a uniform, existential support bound for fillings of bar boundaries.

The proof identifies the stabilization kernel with first homology of the double Steinberg module in rank three. Sections 2–4 compute the action of duality and give a separate square identity at two. Section 5 uses relative algebra degree six to propagate the result. Section 7 treats ordered configurations. Appendix A studies the degree-five witness in [Julien Menet’s December 25, 2026 preprint](https://doi.org/10.5281/zenodo.25618794). Over ℂ the witness retains order three integrally and vanishes modulo three.

The results leave the general conjecture, degree five for SL₂(ℂ), degree four for the discrete compact group SU(2), and equality at the stability boundary outside their scope.

## Reproduction

Use Python 3.9 or newer with assertions enabled. The program uses only the standard library, has no external data dependencies and runs offline.

```sh
python3 verify.py
```

A successful run ends with `PASS` and exits with status zero. Run pdfLaTeX three times to resolve references and bookmarks.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## What the program checks

| Calculation | Scope |
| --- | --- |
| Flags and duality | Signed adjacent block mergers derive the exceptional graph, its integral incidence rank and the action on its cokernel. Marked rows are also built by subset deletion. |
| Apartments and products | Two shuffles, 15 ordered trees, the duality table, the scalar component and finite plane tests. Actual product ranks are 56 and 585 over the planes of orders 2 and 3 at coefficient primes 2, 3 and 5. |
| Small primes | Polynomial cross multiplication checks both specializations and their common term. Separate finite parameter tests include fields of orders 23 and 32 at coefficient prime 3. |
| Bar chains and cells | Carry pairings, normalized cyclic boundaries, and the minimum over cell partitions through rank 512. |
| Ordered configurations | Five-term faces and inversion over fields of orders 5, 7 and 11. The eight-point model checks the two signed lists against fixed digests, evaluates the transfer, and tests the cyclic map from order 3 to order 9. |

For the two list digests, normalize the first three points to infinity, zero and one. Express each remaining coordinate as a pair of reduced fraction strings in the basis 1, ω. Sort the pairs consisting of a tuple of coordinates and its signed coefficient, then take SHA-256 of the UTF-8 encoded Python representation of the list.

### Supplementary finite examples

The program also constructs binary polyhedral groups and projective linear groups over three small fields. It checks multiplication tables, stabilizer rows and ordered orbit deletion matrices through column five. Entries in each printed rank list start at degree zero. Group dimensions use periodicity or stable elements. Higher differentials reported for the projective groups are inferred from dimensions.

For the complete finite orbit series, let g be the homology dimensions of the effective group, p those of the first two equivariant columns, and r the ranks of their maps to group homology. In degrees 3 through N−2 on N points, the free quotient by those columns gives `h[i] = g[i] - r[i] + p[i-1] - r[i-1]`. The program uses the resulting formulas for the middle terms and Euler characteristic for the top term. Only the first six boundary ranks are compared with enumerated matrices.

These calculations check explicit identities and finite examples. The infinite-field arguments, convergence and naturality of the spectral sequences, the comparison and cellular theorems, and the ultraproduct proof require the mathematical arguments in the paper.
