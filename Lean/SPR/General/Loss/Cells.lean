import SPR.General.Loss.Angle

/-!
# Open phase cells and the two signed axes

These general lemmas retain the floor convention of `N8.PhaseCells`.
The strictly monotone lift for the given reference supplies cell numbers
at all off-axis frequencies, independently of either vanishing endpoint.
-/

namespace SPR.General.Loss

open Polynomial Complex Set Filter RadiusBound
open scoped Topology

noncomputable section

local notation "quarter" => (Real.pi / 2)

/-- The open phase cell between two consecutive axis levels. -/
def InPhaseCell (n : ℕ) (θ : ℝ) : Prop :=
  (n : ℝ) * quarter < θ ∧ θ < ((n : ℝ) + 1) * quarter

/-- The cell number of a nonnegative phase off the axes. -/
def phaseCell (θ : ℝ) : ℕ := ⌊θ / quarter⌋₊

private theorem quadrant_boundary (n : ℕ) :
    Real.cos ((n : ℝ) * quarter) = 0 ∨ Real.sin ((n : ℝ) * quarter) = 0 := by
  rcases eq_or_ne (n % 2) 0 with h | h
  · right
    have hn : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
    rw [hn, show 2 * ((n / 2 : ℕ) : ℝ) * quarter = ((n / 2 : ℕ) : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi _
  · left
    have hn : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
    rw [hn, show (2 * ((n / 2 : ℕ) : ℝ) + 1) * quarter =
      ((n / 2 : ℕ) : ℝ) * Real.pi + quarter by ring]
    rw [Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

/-- A phase off both axes lies strictly inside its unique floor cell. -/
theorem phaseCell_spec {θ : ℝ} (hθ : 0 ≤ θ)
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) : InPhaseCell (phaseCell θ) θ := by
  have hq := Real.pi_div_two_pos
  have hlo : (phaseCell θ : ℝ) * quarter ≤ θ :=
    (le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hθ hq.le))
  refine ⟨lt_of_le_of_ne hlo ?_, (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)⟩
  intro he
  rcases he ▸ quadrant_boundary (phaseCell θ) with h | h
  · exact hcos h
  · exact hsin h

theorem phaseCell_unique {θ : ℝ} {m n : ℕ}
    (hm : InPhaseCell m θ) (hn : InPhaseCell n θ) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    exact (hm.2.trans_le (mul_le_mul_of_nonneg_right hmn Real.pi_div_two_pos.le)).not_gt hn.1
      |>.elim
  · exact h
  · have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    exact (hn.2.trans_le (mul_le_mul_of_nonneg_right hnm Real.pi_div_two_pos.le)).not_gt hm.1
      |>.elim

theorem InPhaseCell.add_quarter {θ : ℝ} {n : ℕ} (h : InPhaseCell n θ) :
    InPhaseCell (n + 1) (θ + quarter) := by
  obtain ⟨hl, hh⟩ := h
  unfold InPhaseCell
  push_cast
  exact ⟨by linarith, by linarith⟩

theorem InPhaseCell.index_le {θ : ℝ} {r m : ℕ} (h : InPhaseCell r θ)
    (hm : (m : ℝ) * quarter ≤ θ) : m ≤ r := by
  by_contra! hlt
  have hrm : (r : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
  exact h.2.not_ge ((mul_le_mul_of_nonneg_right hrm Real.pi_div_two_pos.le).trans hm)

theorem InPhaseCell.index_lt {θ : ℝ} {r m : ℕ} (h : InPhaseCell r θ)
    (hm : θ ≤ (m : ℝ) * quarter) : r < m := by
  by_contra! hge
  have hmr : (m : ℝ) ≤ r := by exact_mod_cast hge
  exact h.1.not_ge (hm.trans (mul_le_mul_of_nonneg_right hmr Real.pi_div_two_pos.le))

theorem InPhaseCell.index_mono {θ φ : ℝ} {r s : ℕ}
    (hr : InPhaseCell r θ) (hs : InPhaseCell s φ) (h : θ ≤ φ) : r ≤ s :=
  hs.index_le (hr.1.le.trans h)

/-- Whether the even channel of a phase cell is strictly negative. -/
def quadrantEvenNegative (n : ℕ) : Bool := decide (n % 4 = 1 ∨ n % 4 = 2)

/-- Whether the odd channel of a phase cell is strictly negative. -/
def quadrantOddNegative (n : ℕ) : Bool := decide (n % 4 = 2 ∨ n % 4 = 3)

/-- Inside an open cell both axes are nonzero and their strict signs
are those of the corresponding quadrant. -/
theorem InPhaseCell.trig_signs_ne_zero {θ : ℝ} {n : ℕ} (h : InPhaseCell n θ) :
    decide (Real.cos θ < 0) = quadrantEvenNegative n ∧
      decide (Real.sin θ < 0) = quadrantOddNegative n ∧
      Real.cos θ ≠ 0 ∧ Real.sin θ ≠ 0 := by
  let t := θ - (n : ℝ) * quarter
  have ht : 0 < t := sub_pos.mpr h.1
  have ht' : t < quarter := by
    dsimp [t]
    linarith only [h.2]
  have hc := Real.cos_pos_of_mem_Ioo
    (show t ∈ Ioo (-quarter) quarter from ⟨(neg_neg_of_pos Real.pi_div_two_pos).trans ht, ht'⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (ht'.trans (half_lt_self Real.pi_pos))
  have heq : θ - (n / 4 : ℕ) * (2 * Real.pi) = t + (n % 4 : ℕ) * quarter := by
    have hn : (n : ℝ) = (n % 4 : ℕ) + 4 * (n / 4 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div n 4).symm
    dsimp only [t]
    linarith only [congrArg (fun z : ℝ ↦ z * quarter) hn]
  have hf := congrArg Real.cos heq
  have hg := congrArg Real.sin heq
  simp only [Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi] at hf hg
  rw [hf, hg]
  unfold quadrantEvenNegative quadrantOddNegative
  have hm := Nat.mod_lt n (show 0 < 4 by decide)
  interval_cases hn : n % 4
  · simp [hc.not_gt, hs.not_gt, hc.ne', hs.ne']
  · simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hs, hc.not_gt, hc.ne', hs.ne']
  · have htwo : (2 : ℝ) * quarter = Real.pi := by ring
    simp [htwo, Real.cos_add_pi, Real.sin_add_pi, hc, hs, hc.ne', hs.ne']
  · have hthree : t + (3 : ℝ) * quarter = (t + quarter) + Real.pi := by ring
    simp [hthree, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, hc, hs.not_gt, hc.ne', hs.ne']

/-- The strict axis signs determine the selected corner in an open cell. -/
theorem InPhaseCell.trig_signs {θ : ℝ} {n : ℕ} (h : InPhaseCell n θ) :
    decide (Real.cos θ < 0) = quadrantEvenNegative n ∧
      decide (Real.sin θ < 0) = quadrantOddNegative n :=
  ⟨h.trig_signs_ne_zero.1, h.trig_signs_ne_zero.2.1⟩

theorem phase_pos {a : ℝ[X]} (hs : IsHurwitz a) (hd : 0 < a.natDegree)
    {w : ℝ} (hw : 0 < w) : 0 < rootPhase a w := by
  have h := rootPhase_strictMono hs hd hw
  rwa [rootPhase_zero] at h

theorem phase_lt_limit {a : ℝ[X]} (hs : IsHurwitz a)
    (hd : 0 < a.natDegree) (w : ℝ) :
    rootPhase a w < (a.natDegree : ℝ) * quarter := by
  have hm := (rootPhase_strictMono hs hd) (lt_add_of_pos_right w zero_lt_one)
  have hle : rootPhase a (w + 1) ≤ (a.natDegree : ℝ) * Real.pi / 2 := by
    apply ge_of_tendsto (rootPhase_tendsto hs)
    exact (eventually_ge_atTop (w + 1)).mono fun _ h ↦ (rootPhase_strictMono hs hd).monotone h
  linarith only [hm, hle]

/-- Removing the origin factor lowers the degree by one exactly in that branch. -/
theorem ReferencePhase.core_degree {b : ℝ[X]} (B : ReferencePhase b) :
    B.core.natDegree + (if B.origin then 1 else 0) = b.natDegree := by
  have he := congrArg natDegree B.factor
  rw [natDegree_C_mul_of_isUnit B.scale_pos.ne'.isUnit] at he
  cases h : B.origin
  · simpa only [h, Bool.false_eq_true, if_false, add_zero] using he.symm
  · simpa only [h, if_true, natDegree_X_mul B.monic.ne_zero] using he.symm

/-- The phase lift starts at cell zero, or cell one when the reference
contains an origin factor. At every finite frequency it is below its
degree times one quadrant. -/
theorem ReferencePhase.angle_bounds {b : ℝ[X]} (B : ReferencePhase b)
    (hb : 2 ≤ b.natDegree) {w : ℝ} (hw : 0 < w) :
    ((if B.origin then 1 else 0 : ℕ) : ℝ) * quarter < B.angle w ∧
      B.angle w < (b.natDegree : ℝ) * quarter := by
  have hdeg := B.core_degree
  have hn : 0 < B.core.natDegree := by
    have ho : (if B.origin then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  have hlo := phase_pos B.hurwitz hn hw
  have hhi := phase_lt_limit B.hurwitz hn w
  have hc : (b.natDegree : ℝ) =
      (B.core.natDegree : ℝ) + ((if B.origin then 1 else 0 : ℕ) : ℝ) := by
    exact_mod_cast hdeg.symm
  unfold ReferencePhase.angle
  rw [hc]
  cases h : B.origin <;> simp only [h, if_true, if_false, Bool.false_eq_true,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero] at * <;> constructor <;> linarith

/-- Real and imaginary axis evaluations of a polynomial written with a phase. -/
theorem axis_values_of_phase {a : ℝ[X]} {w A m : ℝ} (hw : 0 < w)
    (h : Segment.value a (axis w) = (m : ℂ) * Complex.exp ((A : ℂ) * I)) :
    (evenAxis a).eval (w ^ 2) = m * Real.cos A ∧
      (oddAxis a).eval (w ^ 2) = m / w * Real.sin A := by
  have hE := congrArg Complex.re h
  have hO := congrArg Complex.im h
  simp only [axis, value_evenAxis, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hE
  simp only [axis, value_oddAxis, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hO
  refine ⟨hE, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hw.ne').mpr
  linear_combination hO

theorem ReferencePhase.angle_strictMono {b : ℝ[X]} (B : ReferencePhase b)
    (hb : 2 ≤ b.natDegree) : StrictMono B.angle := by
  have hd := B.core_degree
  have ho : (if B.origin then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  exact (rootPhase_strictMono B.hurwitz (by omega)).add_const _

/-- A real signed height means that the actual denominator is the reference
evaluation multiplied by the frequency on the imaginary axis and that height. -/
theorem value_of_physical_height {a b : ℝ[X]} {w l : ℝ}
    (he : (evenAxis a).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l)
    (ho : (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l) :
    Segment.value a (axis w) = axis w * (l : ℂ) * Segment.value b (axis w) := by
  apply Complex.ext
  · simp only [axis, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, one_mul, zero_sub, zero_add, sub_zero]
    rw [value_evenAxis, value_oddAxis, he]
    ring
  · simp only [axis, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, mul_zero, one_mul, zero_add, sub_zero]
    rw [value_oddAxis, value_evenAxis, ho]
    ring

/-- The positive physical frequency order agrees with the compactified order. -/
theorem sq_lt_of_compact_frequency_lt {w v : ℝ}
    (h : w ^ 2 / (1 + w ^ 2) < v ^ 2 / (1 + v ^ 2)) : w ^ 2 < v ^ 2 := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h
  linarith

end
end SPR.General.Loss

