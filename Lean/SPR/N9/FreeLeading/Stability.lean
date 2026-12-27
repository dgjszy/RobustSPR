import SPR.N9.FreeLeading.Data
import DegreeNecessity.RootBands

/-!
# Uniform interlacing on the enlarged nonic box

The alternating list of brackets has rational squared frequencies. All bounds
are coefficientwise, so no stability theorem for a finite subset of sources is
needed. The final step uses the odd-order positive-residue theorem.
-/

namespace SPR.N9.FreeLeading

open Polynomial General General.WideBoxes General.RadiusBound

private theorem even_signs {S : Finset (Fin 10)} {a : ℝ[X]} (ha : (box S).Contains a) :
    let E := fun t ↦ (evenAxis a).eval t
    0 < E 0 ∧ E (1/1000000) < 0 ∧ E (12/1000000) < 0 ∧ 0 < E (156/1000000) ∧
    0 < E 1 ∧ E (1000000/156) < 0 ∧ E (1000000/12) < 0 ∧ 0 < E 1000000 := by
  have h₀ := outer_bounds ha 0
  have h₂ := outer_bounds ha 2
  have h₄ := outer_bounds ha 4
  have h₆ := outer_bounds ha 6
  have h₈ := outer_bounds ha 8
  simp [hi, lo] at h₀ h₂ h₄ h₆ h₈
  norm_num [eval_even ha.1.le, axis, vec]
  repeat' apply And.intro
  all_goals linarith only [h₀, h₂, h₄, h₆, h₈]

private theorem odd_signs {S : Finset (Fin 10)} {a : ℝ[X]} (ha : (box S).Contains a) :
    let O := fun t ↦ (oddAxis a).eval t
    0 < O (1/1000000) ∧ O (12/1000000) < 0 ∧ O (156/1000000) < 0 ∧ 0 < O 1 ∧
    0 < O (1000000/156) ∧ O (1000000/12) < 0 ∧ O 1000000 < 0 ∧ 0 < O 100000000000 := by
  have h₁ := outer_bounds ha 1
  have h₃ := outer_bounds ha 3
  have h₅ := outer_bounds ha 5
  have h₇ := outer_bounds ha 7
  have h₉ := outer_bounds ha 9
  simp [hi, lo] at h₁ h₃ h₅ h₇ h₉
  norm_num [eval_odd ha.1.le, axis, vec]
  repeat' apply And.intro
  all_goals linarith only [h₁, h₃, h₅, h₇, h₉]

private theorem root_lists {S : Finset (Fin 10)} {a : ℝ[X]} (ha : (box S).Contains a) :
    ∃ e o : Fin 4 → ℝ, (∀ i, 0 < e i) ∧ StrictMono e ∧ StrictMono o ∧
      (∀ i : Fin 3, e i.castSucc < o i.castSucc ∧ o i.castSucc < e i.succ) ∧
      e 3 < o 3 ∧ (∀ i, (evenAxis a).eval (e i) = 0) ∧
      (∀ i, (oddAxis a).eval (o i) = 0) := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := even_signs ha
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
  obtain ⟨o₃, l₇, _, ho₃⟩ := DegreeNecessity.root_between hO (by norm_num) b₇ b₈
  let e : Fin 4 → ℝ := ![e₀, e₁, e₂, e₃]
  let o : Fin 4 → ℝ := ![o₀, o₁, o₂, o₃]
  have heo (i : Fin 4) : e i < o i := by
    fin_cases i
    · exact r₀.trans l₁
    · exact r₂.trans l₃
    · exact r₄.trans l₅
    · exact r₆.trans l₇
  have hoe (i : Fin 3) : o i.castSucc < e i.succ := by
    fin_cases i
    · exact r₁.trans l₂
    · exact r₃.trans l₄
    · exact r₅.trans l₆
  have me : StrictMono e := Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ (heo i.castSucc).trans (hoe i)
  have mo : StrictMono o := Fin.strictMono_iff_lt_succ.mpr
    fun i ↦ (hoe i).trans (heo i.succ)
  refine ⟨e, o, fun i ↦ l₀.trans_le (me.monotone (Fin.zero_le i)), me, mo,
    fun i ↦ ⟨heo i.castSucc, hoe i⟩, heo 3, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact he₀ | exact he₁ | exact he₂ | exact he₃
  · intro i
    fin_cases i <;> first | exact ho₀ | exact ho₁ | exact ho₂ | exact ho₃

private theorem quartic {p : ℝ[X]} (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (r : Fin 4 → ℝ) (hr : StrictMono r) (hz : ∀ i, p.eval (r i) = 0) :
    p = C (p.coeff 4) * ∏ i, (C (r i) - X) := by
  have hdeg := hd.antisymm (le_natDegree_of_ne_zero hp.ne')
  have hne : p ≠ 0 := fun h ↦ hp.ne' (by simp [h])
  have h := factor_of_distinct_roots hne hd r hr.injective hz
  rw [leadingCoeff, hdeg] at h
  refine h.trans ?_
  simp only [Fin.prod_univ_succ]
  ring

/-- Every independent member, including all boundary and degenerate choices, is stable. -/
theorem stable (S : Finset (Fin 10)) : (box S).Stable := by
  intro a ha
  obtain ⟨e, o, he, me, mo, hio, hl, ze, zo⟩ := root_lists ha
  have pe : 0 < (evenAxis a).coeff 4 := by
    norm_num [coeff_evenAxis]
    exact ((box S).positive 8).trans_le (ha.2 8).1
  have po : 0 < (oddAxis a).coeff 4 := by
    norm_num [coeff_oddAxis]
    exact ((box S).positive 9).trans_le (ha.2 9).1
  have ef := quartic (evenAxis_degree_le ha.1.le) pe e me ze
  have ofac := quartic (oddAxis_degree_le ha.1.le) po o mo zo
  rw [← assemble_axes a, ef, ofac]
  exact Loss.odd_stable_of_interlacing (m := 3) e o pe po he me hio hl

end SPR.N9.FreeLeading
