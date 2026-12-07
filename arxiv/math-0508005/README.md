# Strongly Right Alternative Rings and Bol Loops (`arXiv:math/0508005`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Strongly Right Alternative Rings and Bol Loops* by Michael K. Kinyon,
Kenneth Kunen, and J. D. Phillips (`arXiv:math/0508005`).

## Source & Attribution

- **Title**: *Strongly Right Alternative Rings and Bol Loops*
- **Author(s)**: Michael K. Kinyon, Kenneth Kunen, and J. D. Phillips (arXiv license metadata also
  records Michael Kinyon, J. D. Phillips)
- **Copyright**: Copyright © 2005 the authors (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/math/0508005 (`arXiv:math/0508005v2`; arXiv math.RA, compiled LaTeX
  source revised 28 July 2005, arXiv license record 2025-09-08; no `vN` version suffix is
  present in the arXiv license record)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint.
  Mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, corollaries, and open problems from the source preprint are
formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms:

1. **Right Bol magma calculus & inverse properties**: left-associated powers (`R(a)^n = R(a^n)`),
   uniqueness of left/right/two-sided inverses in unital right Bol magmas, explicit polynomial
   inverses for `R(a)`, `L(a)`, and `L(a * b)`, and existence/uniqueness of a right inverse for
   `a * b` when `a, b ∈ 𝒥(L)`.
2. **Loop structures on `𝒥(L)`**: proof that multiplicative closure of `𝒥(L)` turns `(𝒥(L), ·)`
   into a right Bol loop, together with unconditional closure for torsion (in particular, finite)
   unital right Bol magmas and for flexible unital right Bol magmas (yielding Moufang loops).
3. **Strongly right alternative and alternative rings**: inheritance of right alternativity,
   flexibility, and the right Bol identity by the circle operation `x ○ y = x + y + x * y`, and the
   resulting Bol and Moufang loop structures on the unit set `𝒰(R)` and quasiregular set `𝒬(R)`.
4. **Open problems & separating witnesses**: Goodaire's two open problems (`ProblemUnits`,
   `ProblemCircle`) and the paper's general Bol-magma conjecture (`ConjectureUnclosed`) are
   formalized as `Prop` predicates, accompanied by equivalences between closure and Bol-loop
   structure (`problemUnits_iff_bolLoop`, `problemCircle_iff_bolLoop`) as well as concrete
   nonassociative, non-alternative strongly right alternative rings (`SRA3Ring`, `UnitSRA4Ring`) and
   split integral octonions (`TauCeti.Octonion ℤ`) witnessing joint non-vacuity.

## Source-to-Lean Mapping

| Source Result (`main.tex`) | Lean Declaration |
|:--- |:--- |
| Magma, loop, right Bol magma, Moufang loop | `Loop`, `IsRightBolMagma`, `Loop.IsRightBol`, `Loop.IsMoufang`, `Loop.isMoufang_iff_isRightBol_and_isFlexible` |
| Right alternative, strongly right alternative, alternative rings | `IsRightAlternative`, `IsStronglyRightAlternative`, `IsAlternative`, `IsAlternative.toIsStronglyRightAlternative` |
| Units `𝒰(R)`, two-sided inverses `𝒥(L)` | `NonAssocRing.twoSidedUnits`, `NonAssocRing.IsTwoSidedInverse` |
| Circle operation `○` and quasiregularity `𝒬(R)` | `CircleMul`, `NonAssocRing.IsQuasiregular`, `CircleMul.instIsRightAlternative`, `CircleMul.instIsRightBolMagma` |
| Problem 1 | `Papers.arxiv_math_0508005.ProblemUnits`, `Papers.arxiv_math_0508005.problemUnits_iff_bolLoop` |
| Problem 2 | `Papers.arxiv_math_0508005.ProblemCircle`, `Papers.arxiv_math_0508005.problemCircle_iff_bolLoop` |
| Theorem 1 | `Papers.arxiv_math_0508005.theorem_closed` |
| Torsion generalization (Theorem 1 remark) | `Papers.arxiv_math_0508005.theorem_closed_torsion` |
| Lemma 1 | `Papers.arxiv_math_0508005.lemma_main` |
| Corollary 1 | `Papers.arxiv_math_0508005.corollary_loops_units`, `Papers.arxiv_math_0508005.corollary_loops_circle` |
| Theorem 2 | `Papers.arxiv_math_0508005.theorem_flex` |
| Corollary 2 | `Papers.arxiv_math_0508005.corollary_moufang_units`, `Papers.arxiv_math_0508005.corollary_moufang_circle` |
| Lemma 2 | `Papers.arxiv_math_0508005.lemma_rpa` |
| Lemma 3 | `Papers.arxiv_math_0508005.lemma_LR` |
| Lemma 4 | `Papers.arxiv_math_0508005.lemma_bijections` |
| Lemma 5 | `Papers.arxiv_math_0508005.lemma_left` |
| Lemma 6 | `Papers.arxiv_math_0508005.lemma_torsion` |
| Open Conjecture (Section end) | `Papers.arxiv_math_0508005.ConjectureUnclosed` |
| Non-alternative SRA & Moufang witnesses | `Papers.arxiv_math_0508005.SRA3Ring`, `Papers.arxiv_math_0508005.UnitSRA4Ring`, `octonion_int_witness`, `octonion_int_circle_witness` |

## File Layout

- `Papers/arxiv_math_0508005.lean` — paper umbrella module re-exporting the formalization.
- `Papers/arxiv_math_0508005/BolMagmaInverses.lean` — all paper lemmas, theorems, corollaries,
  open-problem propositions, and separating witnesses.
- `## Formalization Notes` — discrepancy log (`None.`).
- Supporting library modules: `PaperLib.Algebra.BolMagma` (`Basic`, `Circle`),
  `PaperLib.Algebra.Loop.Basic`, `PaperLib.Algebra.NonAssociative.Alternative`,
  `PaperLib.Algebra.NonAssociative.Division`, and `PaperLib.Algebra.Octonion.Basic`.
