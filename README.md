# MathOverflow 179838: Integer-Index Finite-Depth Subfactors and the Kac-Coideal Property

This repository provides a complete, self-contained Lean 4 and Mathlib formalization (together
with an accompanying 20-page paper at `paper/mathoverflow_179838.pdf`) resolving
[MathOverflow question 179838](https://mathoverflow.net/questions/179838), *"Are the integer index
finite depth irreducible subfactors Kac-coideal?"*, posed by Sebastien Palcoux on September 1, 2014
(revised September 28, 2015), in the negative, alongside general Frobenius--Perron quantization
obstructions and a complete Kac-coideal classification for finite-depth Bisch--Haagerup subfactors.

## Mathematical Summary

An irreducible finite-index subfactor $(N \subset M)$ (formalized by its standard invariant in a
spherical unitarily Karoubi-complete rigid $\mathrm{C}^*$-2-category) is *Kac-coideal* if its
standard invariant is equivalent to that of an intermediate subfactor $P \subset Q \subset R$ of an
irreducible finite-index depth-$2$ subfactor $(P \subset R)$, equivalently arising from a nested
pair of left coideal $*$-subalgebras of a finite-dimensional Kac algebra. We prove:

1. **Frobenius--Perron and Markov-trace quantization (Theorems 1.1--1.2).** For every Kac-coideal
   subfactor of generating $1$-morphism $X$ and Jones index $[M : N] = d(X)^2$, every nonzero odd
   subobject $Y$ satisfies $d(Y) = m_Y d(X)$ for an integer $m_Y \ge 1$ (so $d(Y) \ge d(X)$, the
   normalized odd Markov trace is integral, and the odd global dimension is an integer multiple of
   $[M : N]$), while every even subobject has integral Frobenius--Perron dimension.
2. **Negative resolution and sharp index-$4$ minimality (Theorems 1.3--1.4).** The $S_3$
   Bisch--Haagerup composite subfactor $S(S_3, \langle s_1 \rangle, \langle s_2 \rangle)$ of
   principal graph $D_5^{(1)}$ is irreducible, has finite depth $3$ and integer Jones index $4$
   ($d(X) = 2$), yet has odd simple dimensions $(2, 1, 1)$ violating $d(Y) \ge d(X)$, so it is not
   Kac-coideal. Indices $1$ and $2$ are automatically Kac-coideal (and index-$3$ models exist),
   making index $4$ sharply minimal.
3. **Takeuchi realization and six-way Bisch--Haagerup characterization (Theorems 1.5--1.7).** Every
   exact finite-group factorization $G = F_1 \cdot F_2$ separating $H \le F_1$ and $K \le F_2$
   yields a Takeuchi bicrossed-product Kac algebra of dimension $|G|$ with nested left coideal
   $*$-subalgebras of index $|H|\,|K|$, normalized Haar projections, and an exact Hopfness
   criterion. For a finite-depth Bisch--Haagerup inclusion $S(G, H, K)$ ($G = \langle H, K \rangle$),
   the Kac-coideal property is equivalent to conjugate-disjointness $H \cap g K g^{-1} = \{1\}$ for
   all $g \in G$, odd FPdim quantization, finite-overgroup exact factorization, and Takeuchi
   Kac-coideal realizability, and implies $|H|\,|K| \mid |G|$.
4. **Dihedral $D_{m+2}^{(1)}$ dichotomy, squarefree indices, and $A_5$ overgroup necessity
   (Theorems 1.8--1.10).** The dihedral index-$4$ inclusion $S(D_m)$ ($m \ge 2$) is Kac-coideal iff
   $m$ is even (requiring genuinely non-Hopf coideals for all even $m \ge 4$); an integer index
   $n \ge 1$ admits a non-Kac-coideal finite-depth Bisch--Haagerup subfactor iff $n$ is not
   squarefree; and on $A_5$ at index $12$ ($|H| = 4$, $|K| = 3$), $S(A_5, H, K)$ is Kac-coideal via
   a finite overgroup factorization while admitting no ambient exact factorization of $A_5$ itself.

## Key Declarations in `Mathoverflow179838.lean`

All public declarations live in namespace `Mathoverflow179838` and import only
`Mathlib.Analysis.Complex.Polynomial.Basic`, `Mathlib.Data.Nat.Squarefree`,
`Mathlib.GroupTheory.SpecificGroups.Alternating`, and
`Mathlib.GroupTheory.SpecificGroups.Dihedral`.

### Principal Public Specifications (`#L24`--`#L4650`)

- Spherical rigid $\mathrm{C}^*$-2-categories and subfactors:
  `RigidCStar2Cat` ([`#L24`](Mathoverflow179838.lean#L24)),
  `SubfactorInclusion` ([`#L275`](Mathoverflow179838.lean#L275)),
  `SubfactorInclusion.HasOddMarkovTrace` ([`#L301`](Mathoverflow179838.lean#L301)),
  `Unitary2Functor` ([`#L334`](Mathoverflow179838.lean#L334)),
  `SubfactorInclusion.IsKacCoideal` ([`#L388`](Mathoverflow179838.lean#L388)).
- Finite-dimensional Kac algebras, left coideal $*$-subalgebras, and exact factorizations:
  `KacAlgebra` ([`#L2040`](Mathoverflow179838.lean#L2040)),
  `LeftCoidealStarSubalgebra` ([`#L2140`](Mathoverflow179838.lean#L2140)),
  `LeftCoidealStarSubalgebra.IsHaarProjection` ([`#L2179`](Mathoverflow179838.lean#L2179)),
  `IsExactFactorization` ([`#L2185`](Mathoverflow179838.lean#L2185)),
  `AreConjugateDisjoint` ([`#L2189`](Mathoverflow179838.lean#L2189)),
  `AdmitsOvergroupExactFactorization` ([`#L2195`](Mathoverflow179838.lean#L2195)),
  `AdmitsTakeuchiKacCoidealModel` ([`#L2204`](Mathoverflow179838.lean#L2204)).
- Group-graded bimodule 2-category $\mathcal{C}(G)$ and Bisch--Haagerup inclusions:
  `GroupGradedBimod` ([`#L4466`](Mathoverflow179838.lean#L4466)),
  `GroupGradedHom` ([`#L4508`](Mathoverflow179838.lean#L4508)),
  `doubleCosetSet` ([`#L4524`](Mathoverflow179838.lean#L4524)),
  `conjInterSubgroup` ([`#L4528`](Mathoverflow179838.lean#L4528)),
  `GroupSubgroup2Cat` ([`#L4535`](Mathoverflow179838.lean#L4535)),
  `GroupSubgroup2Cat.bischHaagerupSubfactor` ([`#L4638`](Mathoverflow179838.lean#L4638)),
  `GroupSubgroup2Cat.s3D5Subfactor` ([`#L4644`](Mathoverflow179838.lean#L4644)),
  `GroupSubgroup2Cat.dihedralBischHaagerup` ([`#L4650`](Mathoverflow179838.lean#L4650)).

### Exported Theorems

| Declaration | Location | Paper | Statement |
| --- | --- | --- | --- |
| `kacCoideal_odd_fpdim_quantization` | [`#L8780`](Mathoverflow179838.lean#L8780) | Theorem 1.1 | Odd-sector FPdim, Markov-trace, and global-index quantization for Kac-coideal subfactors |
| `kacCoideal_even_integrality_and_index_four_exclusion` | [`#L8810`](Mathoverflow179838.lean#L8810) | Theorem 1.2 | Even-sector FPdim integrality and index-$4$ exclusion |
| `not_mathoverflow_179838` | [`#L8834`](Mathoverflow179838.lean#L8834) | Theorem 1.3 | Irreducible depth-$3$ index-$4$ $S_3$ $D_5^{(1)}$ counterexample and negative resolution |
| `small_integer_indices_and_minimality` | [`#L8912`](Mathoverflow179838.lean#L8912) | Theorem 1.4 | Automatic Kac-coideal property at indices $1, 2$, index-$3$ existence, and minimality of $4$ |
| `takeuchi_kacCoideal_of_exactFactorization` | [`#L8932`](Mathoverflow179838.lean#L8932) | Theorem 1.5 | Takeuchi bicrossed-product Kac algebra, nested coideal $*$-subalgebras, and Hopfness criterion |
| `bischHaagerup_odd_simple_dimensions` | [`#L8960`](Mathoverflow179838.lean#L8960) | Theorem 1.6 | Double-coset odd sectors and Frobenius--Perron dimensions $\sqrt{|H|\,|K|}/|H \cap g K g^{-1}|$ |
| `bischHaagerup_kacCoideal_iff` | [`#L8997`](Mathoverflow179838.lean#L8997) | Theorem 1.7 | Six-way Bisch--Haagerup Kac-coideal equivalence and divisibility $|H|\,|K| \mid |G|$ |
| `dihedral_index4_kacCoideal_dichotomy` | [`#L9129`](Mathoverflow179838.lean#L9129) | Theorem 1.8 | Dihedral $D_{m+2}^{(1)}$ index-$4$ parity dichotomy and genuine non-Hopf coideals for even $m \ge 4$ |
| `exists_nonKacCoideal_bischHaagerup_iff_not_squarefree` | [`#L9177`](Mathoverflow179838.lean#L9177) | Theorem 1.9 | Non-Kac-coideal finite-depth Bisch--Haagerup subfactor at index $n \ge 1$ iff $n$ is not squarefree |
| `a5_overgroup_factorization_strictly_necessary` | [`#L9225`](Mathoverflow179838.lean#L9225) | Theorem 1.10 | Strict necessity of finite overgroup exact factorizations on $A_5$ at index $12$ |

Every exported theorem uses only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`, with zero `sorry`, zero custom axioms, and zero `maxHeartbeats` overrides.

## Repository Layout

- `Mathoverflow179838.lean` -- standalone Lean 4 entry point (50 public definitions, structures,
  and instances, and 10 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 10 exported theorems.
- `paper/mathoverflow_179838.tex`, `paper/mathoverflow_179838.pdf` -- self-contained 20-page AMS
  paper aligned 1-to-1 with `Mathoverflow179838.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
