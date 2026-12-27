# Sharp homological stability over algebraically closed fields and Friedlander–Milnor comparison

**Peiwei Wu and Qian Peng**  
December 27, 2026

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Checksums](SHA256SUMS.txt)

## Results

Write Gₘ = GLₘ(F), Sₘ = SLₘ(F), and k = 𝔽ℓ. Groups of points are discrete, rank zero is trivial, and stabilization adds a trivial line.

- **Theorem A** gives Friedlander–Milnor comparison through degree four for SL₂(ℂ), GL₂(ℂ) and PSL₂(ℂ). The integral fourth homology of discrete SL₂(ℂ) is divisible.
- **Theorem B** applies to every algebraically closed field F, every prime ℓ including the field characteristic, and every m ≥ 1. First homology of Gₘ with coefficients in the diagonal tensor square of the Steinberg module vanishes. Both H_d(Gₘ,Gₘ₋₁;k) and H_d(Sₘ,Sₘ₋₁;k) vanish for 0 ≤ d < 2m. Over ℂ the top Chern class detects nonvanishing at 2m for GL in every positive rank and SL for m ≥ 2.
- **Complex comparison** holds through degree 2n for GLₙ, SLₙ and PSLₙ with finite abelian coefficients, including primes dividing n. In rank three it reaches degree six. The ordinary relative vanishing also extends to finite abelian coefficients.
- **Theorem C** assumes ℓ is invertible in F. In degrees through 2n it gives étale comparison for GLₙ and SLₙ and a uniform existential bound on the support needed to fill a bar boundary of bounded support.

Sections 2–3 construct compatible lifts of products and a surjection from ordered symbols onto twisted homology. Sections 4–5 use an integral tensor identity and polynomial variation in one slot. Section 6 transfers vanishing to ordinary homology. In rank four the first possible relative cell has degree nine, which excludes a differential hitting ordinary degree seven.

Section 8 identifies the remaining degree-five comparison kernel in rank two. The scalar line must first be removed from second homology with double Steinberg coefficients. The general comparison conjecture, degree five for SL₂(ℂ) and degree four for discrete SU(2) remain open here.

## Menet’s six-point cycle

Appendix A proves that the [six-point class](https://doi.org/10.5281/zenodo.25618794) retains exact order three integrally over ℂ. Away from three, multiply the seven-letter chain B by the inverse of three. At three, the program builds a filling over ℚ(ζ₁₈) on twenty points. It checks all faces both in the dihedral quotient and independently by projective normalization in ℚ[z]/(z⁶ − z³ + 1).

The function `nine_fill()` returns the 1,272-term dictionary on dihedral orbit representatives. Labels 0 and 1 are infinity and zero. Label 2+j represents ζ₁₈ʲ for 0 ≤ j < 18. Values are coefficients modulo three. To print the chain in lexicographic order, run the following command in this directory.

```sh
python3 -I -B -c 'import runpy; fill = runpy.run_path("verify.py")["nine_fill"](); print(sorted(fill.items()))'
```

## Reproduction

Use Python 3.9 or newer with assertions enabled. The verifier runs offline with the standard library alone. A successful run ends with `PASS` and exits with status zero. The checksum command checks the supplied files before rebuilding the PDF. A fresh PDF build can have different creation metadata.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B verify.py
tectonic main.tex
```

## Scope of the checks

| Calculation | Exact scope |
| --- | --- |
| Rank-three identities | Signed mergers and subset deletion, marked rows, the two-block incidence graph, duality, square specializations by polynomial cross multiplication, and scalar and cyclic bar tests. Product ranks in the planes of orders 2 and 3 are 56 and 585 at coefficient primes 2, 3 and 5. |
| Trees and flags | Signed supports, two-slot balance, every split size and antipode examples through rank 6. Direct standard apartment enumeration over 𝔽₂ through rank 5. The rank-4 triangular check covers 20,160 ordered bases and 4,096 pivots. Products use all splits of one representative per level pattern. The extra balance test at rank 4 uses a seeded sample. |
| Tensor identity (11) | Generic and collapsed formal labels in ranks 2–4, including constant denominators. Before taking the shuffle quotient the sums agree over the integers. Polynomial checks through rank 5 project divisors to prime-field roots. They include 52 root choices, 52 leading-coefficient cases, 40 rational cases and 216 power substitutions. |
| Direct descent | Four rank-4 examples expand (9) without the tensor or divisor routine. For distinct and repeated entries the nonzero blocks number 7 and 5 modulo two, 26 and 17 modulo three. Each reduces to zero by shuffle elimination. |
| Degree estimates | Both the auxiliary calculation with improved cell degrees only in ranks 1–3 and the all-rank estimate are tested through rank 512. |
| Ordered configurations | Five-term faces and inversion over fields of orders 5, 7 and 11. Both normalized lists match fixed digests. Four transfer evaluations equal −2. The mod-three filling has 1,342 terms before taking dihedral orbits and its boundary has 36 terms. |

For the two reference digests, normalize the first three points to infinity, zero and one. Encode the remaining coordinates by pairs of reduced fraction strings in the basis 1, ω. Sort the pairs of normalized tails and signed coefficients. The digest is SHA-256 of the UTF-8 encoded Python representation of that sorted list.

### Supplementary finite examples

The program also constructs binary polyhedral groups and small projective linear groups. It checks multiplication, stabilizer rows and ordered orbit deletion matrices through column five. Printed rank lists start in degree zero. Group dimensions use periodicity or stable elements. The projective higher differentials are inferred from dimensions.

For the full orbit series on N points, let g be the homology dimensions of the effective group, p those of the first two equivariant columns, and r the ranks of their maps to group homology. The free quotient by those columns gives `h[i] = g[i] - r[i] + p[i-1] - r[i-1]` for 3 ≤ i ≤ N−2. The program uses the resulting formulas in these degrees and Euler characteristic in top degree. Only the first six boundary ranks are compared with enumerated matrices.

The all-rank proofs, specialization between algebraically closed fields, spectral sequences, comparison theorems, cellular approximation and ultraproduct argument are outside the finite checks. No formal proof assistant is required or bundled.
