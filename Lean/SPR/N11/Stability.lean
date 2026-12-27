import SPR.N11.Data
import DegreeNecessity.RootBands

/-!
# The ten alternating root intervals

Both quintic axes have negative leading term. Each crosses five times in
the prescribed disjoint brackets on the positive squared-frequency line.
All sign estimates hold on the full independent box.
-/

namespace SPR.N11

open Polynomial General General.RadiusBound

set_option maxHeartbeats 450000 in
-- Exact elimination of ten rational endpoint estimates on one axis.
private theorem even_signs {a : ℝ[X]} (ha : box.Contains a) :
    let E := fun t ↦ (evenAxis a).eval t
    0 < E 0 ∧ E (1/156465000) < 0 ∧ E (1/148352000) < 0 ∧
    0 < E (1/9272000) ∧ 0 < E (1/1159000) ∧ E 1 < 0 ∧
    E 1159000 < 0 ∧ 0 < E 9272000 ∧ 0 < E 148352000 ∧ E 156465000 < 0 := by
  have h₀ := bounds ha 0
  have h₂ := bounds ha 2
  have h₄ := bounds ha 4
  have h₆ := bounds ha 6
  have h₈ := bounds ha 8
  have h₁₀ := bounds ha 10
  simp [hi, lo] at h₀ h₂ h₄ h₆ h₈ h₁₀
  norm_num [eval_even ha.2.1.le, axis, vec]
  repeat' apply And.intro
  all_goals linarith only [h₀, h₂, h₄, h₆, h₈, h₁₀]

set_option maxHeartbeats 450000 in
-- Exact elimination of ten rational endpoint estimates on one axis.
private theorem odd_signs {a : ℝ[X]} (ha : box.Contains a) :
    let O := fun t ↦ (oddAxis a).eval t
    0 < O (1/156465000) ∧ O (1/148352000) < 0 ∧ O (1/9272000) < 0 ∧
    0 < O (1/1159000) ∧ 0 < O 1 ∧ O 1159000 < 0 ∧ O 9272000 < 0 ∧
    0 < O 148352000 ∧ 0 < O 156465000 ∧ O 2430599168000 < 0 := by
  have h₁ := bounds ha 1
  have h₃ := bounds ha 3
  have h₅ := bounds ha 5
  have h₇ := bounds ha 7
  have h₉ := bounds ha 9
  have h₁₁ := bounds ha 11
  simp [hi, lo] at h₁ h₃ h₅ h₇ h₉ h₁₁
  norm_num [eval_odd ha.2.1.le, axis, vec]
  repeat' apply And.intro
  all_goals linarith only [h₁, h₃, h₅, h₇, h₉, h₁₁]

private theorem root_lists {a : ℝ[X]} (ha : box.Contains a) :
    ∃ e o : Fin 5 → ℝ, (∀ i, 0 < e i) ∧ StrictMono e ∧ StrictMono o ∧
      (∀ i : Fin 4, e i.castSucc < o i.castSucc ∧ o i.castSucc < e i.succ) ∧
      e 4 < o 4 ∧ (∀ i, (evenAxis a).eval (e i) = 0) ∧
      (∀ i, (oddAxis a).eval (o i) = 0) := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := even_signs ha
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := odd_signs ha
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
  obtain ⟨e₄, l₈, r₈, he₄⟩ := DegreeNecessity.root_between' hE (by norm_num) a₈ a₉
  obtain ⟨o₄, l₉, _, ho₄⟩ := DegreeNecessity.root_between' hO (by norm_num) b₉ b₁₀
  let e : Fin 5 → ℝ := ![e₀, e₁, e₂, e₃, e₄]
  let o : Fin 5 → ℝ := ![o₀, o₁, o₂, o₃, o₄]
  have heo (i : Fin 5) : e i < o i := by
    fin_cases i
    · exact r₀.trans l₁
    · exact r₂.trans l₃
    · exact r₄.trans l₅
    · exact r₆.trans l₇
    · exact r₈.trans l₉
  have hoe (i : Fin 4) : o i.castSucc < e i.succ := by
    fin_cases i
    · exact r₁.trans l₂
    · exact r₃.trans l₄
    · exact r₅.trans l₆
    · exact r₇.trans l₈
  have me : StrictMono e := Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ (heo i.castSucc).trans (hoe i)
  have mo : StrictMono o := Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ (hoe i).trans (heo i.succ)
  refine ⟨e, o, fun i ↦ l₀.trans_le (me.monotone (Fin.zero_le i)), me, mo,
    fun i ↦ ⟨heo i.castSucc, hoe i⟩, heo 4, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact he₀ | exact he₁ | exact he₂ | exact he₃ | exact he₄
  · intro i
    fin_cases i <;> first | exact ho₀ | exact ho₁ | exact ho₂ | exact ho₃ | exact ho₄

private theorem quintic {p : ℝ[X]} (hd : p.natDegree ≤ 5) (hp : p.coeff 5 < 0)
    (r : Fin 5 → ℝ) (hr : StrictMono r) (hz : ∀ i, p.eval (r i) = 0) :
    p = C (-p.coeff 5) * ∏ i, (C (r i) - X) := by
  have hdeg := hd.antisymm (le_natDegree_of_ne_zero hp.ne)
  have hne : p ≠ 0 := fun h ↦ hp.ne (by simp [h])
  have h := factor_of_distinct_roots hne hd r hr.injective hz
  rw [leadingCoeff, hdeg] at h
  refine h.trans ?_
  simp only [Fin.prod_univ_succ, map_neg]
  ring

/-- All polynomials of the four-interval box are strictly Hurwitz. -/
theorem stable : box.Stable := by
  intro a ha
  obtain ⟨e, o, he, me, mo, hio, hl, ze, zo⟩ := root_lists ha
  have pe : (evenAxis a).coeff 5 < 0 := by
    have h := (bounds ha 10).1
    simp [lo] at h
    norm_num [coeff_evenAxis]
    linarith
  have po : (oddAxis a).coeff 5 < 0 := by
    have h := (bounds ha 11).1
    simp [lo] at h
    norm_num [coeff_oddAxis]
    linarith
  have ef := quintic (evenAxis_degree_le ha.2.1.le) pe e me ze
  have ofac := quintic (oddAxis_degree_le ha.2.1.le) po o mo zo
  rw [← assemble_axes a, ef, ofac]
  exact Loss.odd_stable_of_interlacing (m := 4) e o (neg_pos.mpr pe) (neg_pos.mpr po)
    he me hio hl

end SPR.N11
