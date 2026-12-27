import SPR.N10.Sparse.Data
import DegreeNecessity.RootBands

/-!
# Stability of the two-scale five-interval decic box

Nine successive intervals give the five even roots and four odd roots.
The signed axes are then transformed back to the variable s², where
the strictly interlaced residue theorem applies.
-/

namespace SPR.N10.Sparse

open Polynomial General General.RadiusBound

set_option maxHeartbeats 450000 in
-- Ten exact rational bounds are checked on the same physical coefficients.
private theorem even_signs {a : ℝ[X]} (ha : box.Contains a) :
    let E := fun t ↦ (evenAxis a).eval t
    0 < E 0 ∧ E 1 < 0 ∧ E 16 < 0 ∧ 0 < E 272 ∧ 0 < E 25600 ∧ E (10^12) < 0 ∧
      E (17*10^12) < 0 ∧ 0 < E (256*10^12) ∧ 0 < E (272*10^12) ∧
      E (65536*10^12) < 0 := by
  have h₀ := bounds ha 0
  have h₂ := bounds ha 2
  have h₄ := bounds ha 4
  have h₆ := bounds ha 6
  have h₈ := bounds ha 8
  have h₁₀ := bounds ha 10
  simp [endpoints] at h₀ h₂ h₄ h₆ h₈ h₁₀
  norm_num [eval_even ha.2.1.le, realPart, vec]
  repeat' apply And.intro
  all_goals linarith only [h₀, h₂, h₄, h₆, h₈, h₁₀]

private theorem odd_signs {a : ℝ[X]} (ha : box.Contains a) :
    let O := fun t ↦ (oddAxis a).eval t
    0 < O 1 ∧ O 16 < 0 ∧ O 272 < 0 ∧ 0 < O 25600 ∧ 0 < O (10^12) ∧
      O (17*10^12) < 0 ∧ O (256*10^12) < 0 ∧ 0 < O (272*10^12) := by
  have h₁ := bounds ha 1
  have h₃ := bounds ha 3
  have h₅ := bounds ha 5
  have h₇ := bounds ha 7
  have h₉ := bounds ha 9
  simp [endpoints] at h₁ h₃ h₅ h₇ h₉
  norm_num [eval_odd ha.2.1.le, imagPart, vec]
  repeat' apply And.intro
  all_goals linarith only [h₁, h₃, h₅, h₇, h₉]

private theorem roots {a : ℝ[X]} (ha : box.Contains a) :
    ∃ (e : Fin 5 → ℝ) (o : Fin 4 → ℝ), (∀ i, 0 < e i) ∧ StrictMono e ∧ StrictMono o ∧
      (∀ i : Fin 4, e i.castSucc < o i ∧ o i < e i.succ) ∧
      (∀ i, (evenAxis a).eval (e i) = 0) ∧ (∀ i, (oddAxis a).eval (o i) = 0) := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := even_signs ha
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := odd_signs ha
  have hE : Continuous (fun t ↦ (evenAxis a).eval t) := (evenAxis a).continuous
  have hO : Continuous (fun t ↦ (oddAxis a).eval t) := (oddAxis a).continuous
  obtain ⟨e₀, l₀, r₀, he₀⟩ := DegreeNecessity.root_between' hE (by norm_num) a₀ a₁
  obtain ⟨o₀, l₁, r₁, ho₀⟩ := DegreeNecessity.root_between' hO (by norm_num) b₁ b₂
  obtain ⟨e₁, l₂, r₂, he₁⟩ := DegreeNecessity.root_between hE (by norm_num) a₂ a₃
  obtain ⟨o₁, l₃, r₃, ho₁⟩ := DegreeNecessity.root_between hO (by norm_num) b₃ b₄
  obtain ⟨e₂, l₄, r₄, he₂⟩ := DegreeNecessity.root_between' hE (by norm_num) a₄ a₅
  obtain ⟨o₂, l₅, r₅, ho₂⟩ := DegreeNecessity.root_between' hO (by norm_num) b₅ b₆
  obtain ⟨e₃, l₆, r₆, he₃⟩ := DegreeNecessity.root_between hE (by norm_num) a₆ a₇
  obtain ⟨o₃, l₇, r₇, ho₃⟩ := DegreeNecessity.root_between hO (by norm_num) b₇ b₈
  obtain ⟨e₄, l₈, _, he₄⟩ := DegreeNecessity.root_between' hE (by norm_num) a₈ a₉
  let e : Fin 5 → ℝ := ![e₀, e₁, e₂, e₃, e₄]
  let o : Fin 4 → ℝ := ![o₀, o₁, o₂, o₃]
  have hio (i : Fin 4) : e i.castSucc < o i ∧ o i < e i.succ := by
    fin_cases i
    · exact ⟨r₀.trans l₁, r₁.trans l₂⟩
    · exact ⟨r₂.trans l₃, r₃.trans l₄⟩
    · exact ⟨r₄.trans l₅, r₅.trans l₆⟩
    · exact ⟨r₆.trans l₇, r₇.trans l₈⟩
  have me : StrictMono e := Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ (hio i).1.trans (hio i).2
  have mo : StrictMono o := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (hio i.castSucc).2.trans (hio i.succ).1
  refine ⟨e, o, fun i ↦ l₀.trans_le (me.monotone (Fin.zero_le i)), me, mo, hio, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact he₀ | exact he₁ | exact he₂ | exact he₃ | exact he₄
  · intro i
    fin_cases i <;> first | exact ho₀ | exact ho₁ | exact ho₂ | exact ho₃

private theorem unsigned {m : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ m) (hp : p.coeff m ≠ 0)
    (r : Fin m → ℝ) (hr : StrictMono r) (hz : ∀ i, p.eval (r i) = 0) :
    p.comp (-X) = C (p.coeff m) * ∏ i, (-X - C (r i)) := by
  have hdeg := hd.antisymm (le_natDegree_of_ne_zero hp)
  have hne : p ≠ 0 := fun h ↦ hp (by simp [h])
  have h := factor_of_distinct_roots hne hd r hr.injective hz
  rw [leadingCoeff, hdeg] at h
  conv_lhs => rw [h]
  simp [mul_comp, Polynomial.prod_comp, sub_comp]

/-- All members of the five-interval decic box are strictly Hurwitz. -/
theorem stable : box.Stable := by
  intro a ha
  obtain ⟨e, o, he, me, mo, hio, ze, zo⟩ := roots ha
  have hc : a.coeff 10 = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
  have hec : (evenAxis a).coeff 5 = -1 := by norm_num [coeff_evenAxis, hc]
  have hoc : 0 < (oddAxis a).coeff 4 := by
    have h := (bounds ha 9).1
    simp [endpoints] at h
    norm_num [coeff_oddAxis]
    linarith
  have ef : (evenAxis a).comp (-X) = ∏ i, (X + C (e i)) := by
    rw [unsigned (evenAxis_degree_le ha.2.1.le) (by rw [hec]; norm_num) e me ze, hec]
    simp only [Fin.prod_univ_succ, map_neg, map_one]
    ring
  have ofac : (oddAxis a).comp (-X) =
      C ((oddAxis a).coeff 4) * ∏ i, (X + C (o i)) := by
    rw [unsigned (oddAxis_degree_le ha.2.1.le) hoc.ne' o mo zo]
    simp only [Fin.prod_univ_succ]
    ring
  have ho : ((oddAxis a).comp (-X)).natDegree ≤ 4 := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    exact oddAxis_degree_le ha.2.1.le
  rw [← assemble_axes a, assemble, ef, expand_eq_comp_X_pow, expand_eq_comp_X_pow]
  apply hurwitz_of_positive_residues e he me.injective
  · exact (degree_le_of_natDegree_le ho).trans_lt (by norm_num)
  · intro i
    rw [ofac]
    exact positive_residues_of_interlacing e o me hio hoc i

end SPR.N10.Sparse
