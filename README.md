# Slope-two homological stability over fields and Friedlander–Milnor comparison

**Peiwei Wu and Qian Peng** · December 27, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25676487) · [Manuscript](main.pdf) · [LaTeX](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

For consecutive ranks m and m−1, how much of the relative homology of GL and SL vanishes? The answer depends on the field. In rank one over ℚ, for instance, adjoining all square roots kills the first relative GL group modulo two. No single finite extension does so. The paper gives conditions for vanishing, bounds how many successive root adjunctions kill the maps, and computes the first possible relative group over finite fields in cross characteristic.

## Guide to the results

Here ℓ is prime, coefficients are 𝔽ℓ unless indicated, and groups of field-valued points are discrete. Stabilization adds a trivial line. In rank zero both groups are trivial. The rank-one SL pair is trivial throughout.

| Result | Hypotheses and conclusion |
| --- | --- |
| A–C · Sections 2–7 | Over algebraically closed fields, first double Steinberg homology vanishes and relative GL and SL homology vanishes for d < 2m at every prime. Over ℂ, GL, SL and PSL in rank r compare with their Lie groups through 2r with finite abelian coefficients. In particular the fourth integral homology of discrete SL₂(ℂ) is divisible. For GL and SL at invertible primes, Theorem C gives étale comparison through 2r and a uniform bound on the support of fillings. |
| D · Sections 9–11 | Over an infinite field splitting every T^ℓ − a and all polynomials of degrees 2 through ℓ−1, first double Steinberg homology vanishes. Relative GL homology vanishes below 2m. For SL in rank m ≥ 2 require surjectivity of the m-th and (m−1)-st power maps on units. With nonzero finite ℓ-primary coefficients these ranges are sharp away from the characteristic. |
| E · Sections 9–10 | One round of root adjunctions kills the maps on first double Steinberg homology in all ranks. Below 2m, b(m) = m(1 + ⌊log₂ m⌋) rounds kill relative GL maps. In degree d, 2^d(b(m)+1) enriched rounds suffice for SL. Over a finite extension of ℚₚ, or over 𝔽q((t)) for ℓ ≤ char 𝔽q, a single finite extension suffices for all classes through any fixed rank bound. |
| F · Section 11 | At an invertible prime with μℓ in the field, top Chern classes map stabilization cokernels onto Galois cohomology. At two, over number fields and nonarchimedean local fields of characteristic different from two, the range fails at 2m−2 for GL from rank two and SL from rank four. |
| G · Section 12 | In characteristic two with [F : F²] = 2, first double Steinberg homology modulo two is a direct sum of quotients of tensor powers of the square-class space by positive shuffles. This alone does not imply ordinary relative nonvanishing. |
| H · Section 13 | For 𝔽q with ℓ ∤ q and Λ = ℤ/ℓ^h, relative homology vanishes below 2m−1. In that degree it is Λ/(q^m−1)Λ. An extension of degree r acts by 1 + q^m + ⋯ + q^((r−1)m). This holds for GL in rank m ≥ 1 and SL in rank m ≥ 2. |
| I · Section 14 | Proper subfields of ℂ can have comparison through 2r in every rank. The maximal solvable extension of ℚ works for all three groups at 2, 3 and 5. For each prescribed finite set of primes a single proper algebraic subfield works. |
| J · Section 15 | Over ℂ the three comparison kernels in degree 2r+1 agree. Their simultaneous vanishing through rank R is equivalent to vanishing of the product quotients of second double Steinberg homology in ranks 2 through R+1. |

A round adjoins all roots of T^ℓ − a over the starting field, followed by all roots of every degree-j polynomial over the current field, for j descending from ℓ−1 to 2. An enriched round for SL also includes an ℓm(m−1)-st root of every starting unit. A zero map in Theorem E does not require either endpoint group to vanish.

For an algebraic extension of 𝔽p with ℓ ≠ p, Corollary 13.1 gives the full range d < 2m in every rank exactly when the ℓ-adic valuations of finite subfield degrees over 𝔽p are unbounded. Section 13 also treats positive-degree homology at p over infinite algebraic extensions of 𝔽p.

## Limits of the comparison results

Equation (34) leaves two tests for degree seven in rank three. The product quotient D₄ must vanish, and the reduced coproduct from L₄,₁₀ must surject onto (B₁ ⊗ B₃) ⊕ (B₃ ⊗ B₁). Here B₁ is a line and B₃ is the rank-two degree-five comparison kernel. Neither test is settled. Section 8 describes that earlier kernel after removing a scalar line and explains the separate open question in degree four for discrete SU(2).

The observation in Section 11 about a uniform additive loss at the defining prime is conditional on nonzero **absolute** mod-two classes of degree 2m/3 + O(1) in GLₘ(𝔽₂) for unbounded m. No theorem uses this family. The finite-field calculation in Theorem H assumes ℓ ∤ q.

## Menet’s six-point cycle

Appendix A proves that the [six-point class](https://doi.org/10.5281/zenodo.25618794) retains exact order three integrally over ℂ. Away from three, multiply the seven-letter chain B by the inverse of three. At three, the program builds a filling over ℚ(ζ₁₈) on twenty points. It checks all faces both in the dihedral quotient and independently by projective normalization in ℚ[z]/(z⁶ − z³ + 1).

The function `nine_fill()` returns the 1,272-term dictionary on dihedral orbit representatives. Labels 0 and 1 are infinity and zero. Label 2+j represents ζ₁₈ʲ for 0 ≤ j < 18. Values are coefficients modulo three. To print the chain in lexicographic order, run the following command in this directory.

```sh
python3 -I -B -c 'import runpy; fill = runpy.run_path("verify.py")["nine_fill"](); print(sorted(fill.items()))'
```

## Reproduction

Use Python 3.8 or newer with assertions enabled. The verifier runs offline with the standard library alone. A successful run ends with `PASS` and exits with status zero. Rebuilding the paper requires Tectonic and the LaTeX packages used in the source.

```sh
python3 -I -B verify.py
tectonic -X compile main.tex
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

### Field calculations

| Check | Scope |
| --- | --- |
| Signed trees and valuations | 11,464 signed terms through rank six, shuffle splits through rank five and 298 tensor comparisons using three rational valuations. |
| Imperfect fields | 777 quadratic deformations over 𝔽₂(t), including 324 with repeated fixed entries. The test checks the polynomial identities and uses their predicted divisor labels. Binary shuffle and dual unshuffle ranks are compared through length seven. |
| Filtrations | 651 graded dimensions in an exterior-times-polynomial model at 2, 3 and 5. Degree inequalities and determinant recurrences through rank 128. |
| Cyclic pairings | 15 normalized bar cycles and the monomial check for the determinant correction through rank 24. |
| Finite fields | 14,448 restriction cases and 7,776 checks of the prime-power quotient and duality formulas. Twisted conjugation for 32,400 matrix pairs in GL₂(𝔽₄). Cyclic weight bounds in 27 examples. |
| Subfields and next degree | Quintic signs, Eisenstein coefficients and permutation generation in degrees five and seven. Cobar lengths for 13,580 compositions through rank 17 and primitive product signs at four primes. |

### Supplementary finite examples

The program also constructs binary polyhedral groups and small projective linear groups. It checks multiplication, stabilizer rows and ordered orbit deletion matrices through column five. Printed rank lists start in degree zero. Group dimensions use periodicity or stable elements. The projective higher differentials are inferred from dimensions.

For the full orbit series on N points, let g be the homology dimensions of the effective group, p those of the first two equivariant columns, and r the ranks of their maps to group homology. The free quotient by those columns gives `h[i] = g[i] - r[i] + p[i-1] - r[i-1]` for 3 ≤ i ≤ N−2. The program uses the resulting formulas in these degrees and Euler characteristic in top degree. Only the first six boundary ranks are compared with enumerated matrices.

## Mathematical and formal scope

The calculations test identities, finite examples and consequences of the stated models. Compactness, the all-rank bar and cobar arguments, étale descent, the comparison theorems and convergence of the spectral sequences rely on the mathematical proofs and cited results. The verifier does not compute D₄ or the rank-three kernel.

A separate Lean 4 development covers selected earlier arguments, including rank-three symbol relations, cyclic and split-torus chains, and abstract cone and filtration lemmas. For example, the filtered exactness lemma assumes total fillings and a support hypothesis for the graded pieces. Applying it to the geometric filtration requires additional mathematics. Theorems A–C are only partially covered. **No Lean 4 verification is claimed for Theorems D–J.** The files here contain no Lean project.
