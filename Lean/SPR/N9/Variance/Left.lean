import SPR.N9.Variance.Data

/-!
# The first and second weights of the four-node bound

The two possible losses are estimated together.  If the gap between the
two root ratios is too small to pay the quadratic term, the endpoint
must be one.  The factor retained from the first weight then supplies
exactly the additional mixed term required by the normal form.
-/

namespace SPR.N9.Variance.Data

variable (S : Data)

theorem one_add_n : 1 + S.n = 1 / (1 - S.P) := by
  have h := sub_pos.mpr S.Pl
  unfold n
  field_simp
  ring

theorem price_split : 1 + S.n / (1 - S.s) = S.m := by
  have h := sub_pos.mpr S.Pl
  have h' := sub_pos.mpr S.Pα
  have he : 1 - S.s = (S.α - S.P) / (1 - S.P) := by
    unfold s θ
    field_simp
    ring
  rw [he]
  unfold n m
  field_simp
  ring

theorem alpha_split : (1 + S.n) / S.s - 1 = S.α / S.θ := by
  have h := sub_pos.mpr S.Pl
  have h' := S.θp
  rw [S.one_add_n, s]
  field_simp
  unfold θ
  ring

theorem left_core :
    4 * S.q + S.q ^ 2 + (1 + S.q) * (S.n - S.q) < S.q * S.m + S.α / S.θ := by
  have h := low_ratio_square S.qp S.qn.le S.sp S.sl
  rw [S.price_split, add_sub_assoc, S.alpha_split] at h
  exact h

theorem qL : S.q * S.L = S.J := div_mul_cancel₀ _ S.Lp.ne'
theorem nP : S.n * (1 - S.P) = S.P := div_mul_cancel₀ _ (sub_pos.mpr S.Pl).ne'

/-- The difficult case forces an endpoint and separates the two root ratios. -/
theorem small_gap (hs : (1 + S.q) * (S.n - S.q) < S.q ^ 2) :
    S.z = 1 ∧ S.P * S.q < S.x * (1 + S.q) := by
  have hq := S.qp
  have hqn := S.qn
  have h₁ : S.n < S.q * (1 + S.q) := by
    linarith only [hs, mul_lt_mul_of_pos_left hqn hq]
  have h₂ : S.P < S.q * (1 + S.q) * (1 - S.P) := by
    have h := mul_lt_mul_of_pos_right h₁ (sub_pos.mpr S.Pl)
    rwa [S.nP] at h
  have hz : S.z = 1 := by
    rcases S.endZ with hz | hz
    · have hqP : S.q < S.P := by simpa [q,L,hz] using S.JP
      have hk : (1 + S.q) * (1 - S.P) < 1 := by
        linarith only [hqP, mul_pos hq S.Pp]
      have hh := mul_lt_of_lt_one_right hq hk
      linarith only [hh, hqP, h₂]
    · exact hz
  refine ⟨hz, ?_⟩
  have hx : S.q * (1 - S.x) < S.P := by
    have h := S.qL.trans_lt S.JP
    simpa only [L,hz,one_mul] using h
  apply (mul_lt_mul_iff_right₀ hq).mp
  linarith only [h₂, mul_lt_mul_of_pos_left hx (show 0 < 1 + S.q by positivity)]

theorem gain_eq : S.g = S.b * S.P * S.θ / ((S.x - S.b) * (S.α - S.P)) := by
  have ha := sub_pos.mpr S.al
  have hb := sub_pos.mpr S.bu
  have hx := sub_pos.mpr S.bx
  have hα := sub_pos.mpr S.Pα
  have hp := S.p_pos
  have hθ : S.b * S.θ = S.b - S.a := by
    unfold θ α
    have := S.bp
    field_simp
  unfold g A d m J
  field_simp
  linear_combination -S.P * hθ

theorem D_gain (hz : S.z = 1) : S.b * S.q * (1 + S.q) < S.D * S.g := by
  have h₁ := sub_pos.mpr S.Pα
  have h₂ := sub_pos.mpr S.Pl
  have hx := sub_pos.mpr S.bx
  have ht := S.θp
  have hl := S.Lp
  have hq := S.qp
  have hb := S.bp
  have hp := S.Pp
  have he : S.D * S.g = S.b * (S.P / S.L) * (1 / (S.α - S.P)) := by
    rw [S.gain_eq, D, hz]
    field_simp
  rw [he]
  have ha : 1 + S.q < 1 / (S.α - S.P) := by
    apply lt_trans (add_lt_add_right S.qn 1)
    rw [S.one_add_n]
    exact one_div_lt_one_div_of_lt h₁ (sub_lt_sub_right S.αl _)
  have hq' : S.q < S.P / S.L := div_lt_div_of_pos_right S.JP hl
  exact mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_left hq' hb) ha.le
    (by positivity) (by positivity)

theorem large_D (hz : S.z = 1) (hx : S.P * S.q < S.x * (1 + S.q)) :
    S.q ^ 2 * (1 - S.b) < S.D := by
  have ha := sub_pos.mpr S.al
  have hb := sub_pos.mpr S.bl
  have hp := S.p_pos
  have hx₀ := S.xp
  have hl := S.Lp
  have ht := S.θp
  have hq := S.qp
  have h₁ : (1 + S.q) * S.θ < 1 := by
    have h := add_lt_add_right S.qn 1
    rw [S.one_add_n] at h
    exact (lt_div_iff₀ ht).1 (h.trans
      (one_div_lt_one_div_of_lt ht (sub_lt_sub_left S.Pα 1)))
  have h₂ : S.q * (S.P * S.θ) < S.x := by
    linarith only [mul_lt_mul_of_pos_right hx ht, mul_lt_mul_of_pos_left h₁ hx₀]
  have he : S.D = S.q * (1 - S.a) * S.x / (S.P * S.θ) := by
    rw [D, hz, q, J, P]
    field_simp
  rw [he, lt_div_iff₀ (mul_pos S.Pp ht)]
  linarith only [mul_lt_mul_of_pos_left h₂ (mul_pos hq hb),
    mul_lt_mul_of_pos_right (sub_lt_sub_left S.ab 1) (mul_pos hq hx₀)]


/-- If the unweighted ratio gap is small, the additional retained factor
from one of the two low rows is sufficient. -/
theorem gap_paid (hs : (1 + S.q) * (S.n - S.q) < S.q ^ 2) :
    S.q ^ 2 ≤ S.D + 2 * S.c * S.q * (1 + S.q) := by
  have hq := S.qp
  have hc := S.cp
  obtain ⟨hz,hx⟩ := S.small_gap hs
  rcases le_or_gt (S.q ^ 2) S.D with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hb : S.b < S.c := by
    apply lt_min S.bl
    have h₁ := S.D_gain hz
    have h₂ := mul_lt_mul_of_pos_right h S.gp
    apply (mul_lt_mul_iff_left₀ (pow_pos hq 2)).mp
    linarith only [h₁,h₂,mul_pos S.bp hq]
  linarith only [S.large_D hz hx, mul_lt_mul_of_pos_right hb (pow_pos hq 2),
    mul_pos hc hq, mul_pos hc (pow_pos hq 2)]

theorem left_scalar :
    4 * S.q + 2 * S.q ^ 2 <
      S.q * S.m + S.α / S.θ + S.D + 2 * S.c * S.q * (1 + S.q) := by
  rcases lt_or_ge ((1 + S.q) * (S.n - S.q)) (S.q ^ 2) with hs | hs
  · linarith only [S.left_core, S.gap_paid hs,
      mul_nonneg (add_pos one_pos S.qp).le (sub_nonneg.mpr S.qn.le)]
  have hp : 0 < 2 * S.c * S.q * (1 + S.q) := by
    have := S.cp
    have := S.qp
    positivity
  linarith only [S.left_core, hs, hp, S.Dp]

theorem low_weight :
    S.L * (1 + S.α / S.θ + S.D + (1 - S.y) / S.y) ≤ S.B := by
  have hy := S.yp
  have hy' := sub_pos.mpr S.yl
  have ht := S.θp
  have hl := S.Lp
  have ha := S.αp
  have hz := S.zp
  have hx := sub_pos.mpr S.bx
  have h₁ : S.L + S.z * (S.x - S.b) = 1 - S.z * S.b := by unfold L; ring
  have h₂ : S.θ + S.α = 1 := by unfold θ; ring
  rw [B, ← h₁, D]
  field_simp
  linarith only [congrArg (fun w : ℝ ↦ S.L * S.y * w) h₂,
    mul_pos (mul_pos hl hy') ha, mul_nonneg (mul_nonneg hz hx.le) hy'.le, h₂,
    congrArg (fun w : ℝ ↦ S.L * w) h₂]

/-- Left-hand coefficient inequality directly in the units of the chart. -/
theorem left :
    S.L * (4 * S.q + 2 * S.q ^ 2) <
    S.J * S.m + S.B - S.L * (1 + (1 - S.y) / S.y) +
      S.L * (2 * S.c * S.q * (1 + S.q)) := by
  have h := mul_lt_mul_of_pos_left S.left_scalar S.Lp
  linarith only [h,S.low_weight,congrArg (fun u : ℝ ↦ u * S.m) S.qL]

end SPR.N9.Variance.Data

