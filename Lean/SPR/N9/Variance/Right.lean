import SPR.N9.Variance.Data

/-!
# The right-hand weight and the one-quarter threshold

The right-hand weight need not pay the full endpoint price.  A deficit
forces the third node below one quarter of the outer scale, which also
bounds the cross term. No assumption on the centre is used here.
-/

namespace SPR.N9.Variance.Data

variable (S : Data)

/-- Decreasing the first node to its strict lower bound can only
decrease the indicated difference. -/
theorem first_low :
    S.b * S.P * ((1 - S.x) - (1 - S.b / S.x) * ((1 - S.P) / (1 - S.P * S.b))) ≤
      S.a * S.L - S.J * (S.b - S.a) := by
  have hb := S.bl
  have ha := S.al
  have hpa : S.P * S.b < S.a := S.pa
  have hpb := sub_pos.mpr (hpa.trans ha)
  have ha' := sub_pos.mpr ha
  have hx := S.xp
  have h₁ : (S.b - S.a) / (1 - S.a) ≤ (S.b - S.P * S.b) / (1 - S.P * S.b) := by
    rw [div_le_div_iff₀ ha' hpb]
    linarith only [mul_pos (sub_pos.mpr hpa) (sub_pos.mpr hb)]
  have he : S.b * S.P * ((1 - S.x) - (1 - S.b / S.x) *
      ((1 - S.P) / (1 - S.P * S.b))) =
      S.P * S.b * (1 - S.x) - S.p * (S.x - S.b) * ((S.b - S.P * S.b) / (1 - S.P * S.b)) := by
    unfold P
    field_simp
  rw [he]
  apply sub_le_sub
  · exact mul_le_mul hpa.le S.lowerL (sub_pos.mpr S.xl).le S.ap.le
  · unfold J
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (mul_pos S.p_pos (sub_pos.mpr S.bx)).le

/-- The second loss is minimized at unit gain. -/
theorem gain_low :
    S.b ^ 2 * (1 - S.x) * ((1 - S.x ^ 2) / (1 - S.b * S.x)) ≤
      S.a * S.L - S.J * (S.b - S.a) := by
  have hpa : S.P * S.b < S.a := S.pa
  have hxb : S.x * S.b < 1 := (mul_lt_of_lt_one_right S.xp S.bl).trans S.xl
  have hx₁ := sub_pos.mpr hxb
  have hp₁ := sub_pos.mpr (hpa.trans S.al)
  have hx := S.xp
  have h₁ : (1 - S.P) / (1 - S.P * S.b) ≤ (1 - S.x) / (1 - S.x * S.b) := by
    rw [div_le_div_iff₀ hp₁ hx₁]
    linarith only [mul_nonneg (sub_nonneg.mpr S.xP) (sub_pos.mpr S.bl).le]
  have h₂ : 0 < 1 - S.b / S.x := sub_pos.mpr ((div_lt_one hx).2 S.bx)
  have he :
      S.b * S.x * ((1 - S.x) - (1 - S.b / S.x) * ((1 - S.x) / (1 - S.x * S.b))) =
      S.b ^ 2 * (1 - S.x) * ((1 - S.x ^ 2) / (1 - S.b * S.x)) := by
    rw [mul_comm S.b S.x]
    field_simp
    ring
  have hx₂ := sub_pos.mpr (show S.x ^ 2 < 1 by nlinarith only [S.xl,hx])
  have hb := S.bp
  have hx₃ := sub_pos.mpr S.xl
  have hx₄ : 0 < 1 - S.b * S.x := by rwa [mul_comm S.b S.x]
  have h₃ : 0 < (1 - S.x) - (1 - S.b / S.x) * ((1 - S.x) / (1 - S.x * S.b)) :=
    pos_of_mul_pos_right (he.trans_gt (by positivity)) (mul_pos hb hx).le
  rw [← he]
  apply le_trans _ S.first_low
  exact mul_le_mul (mul_le_mul_of_nonneg_left S.xP hb.le)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ h₂.le) _) h₃.le (mul_pos hb S.Pp).le

/-- The ratio lost in the previous step is controlled by the distance
from the third node, even when the intermediate root is very near it. -/
theorem right_margin :
    S.b ^ 2 * (1 - S.u) * (1 - S.y) < S.a * S.L - S.J * (S.b - S.a) := by
  have hp := S.bp
  have hb := sub_pos.mpr S.bu
  have hx := sub_pos.mpr ((mul_lt_of_lt_one_right S.bp S.xl).trans S.bl)
  have h₁ : 1 - S.y < (1 - S.x ^ 2) / (1 - S.b * S.x) := by
    unfold y
    rw [lt_div_iff₀ hx]
    field_simp
    linarith only [mul_pos (sub_pos.mpr S.bx)
      (sub_pos.mpr ((mul_lt_of_lt_one_right S.up S.xl).trans S.ul))]
  apply lt_of_lt_of_le _ S.gain_low
  exact mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_left
    (sub_lt_sub_left S.xu _) (pow_pos hp 2)) h₁.le (sub_pos.mpr S.yl)
    (mul_nonneg (sq_nonneg _) (sub_pos.mpr S.xl).le)


theorem deficit_identity :
    (S.u - S.a) * (S.L - S.C) = S.J * (S.b - S.a) - S.a * S.L +
      (1 - S.y) * ((S.u - S.b) * (S.z * S.u - S.p * (S.u - S.b) / (1 - S.u))) := by
  have hu := sub_pos.mpr S.ul
  have ha := sub_pos.mpr S.au
  have hb := sub_pos.mpr S.bu
  unfold C L y
  field_simp
  ring

theorem loss_bound (h : S.C < S.L) :
    S.b ^ 2 * (1 - S.u) <
      (S.u - S.b) * (S.u - S.p * (S.u - S.b) / (1 - S.u)) := by
  have h₁ := mul_pos (sub_pos.mpr S.au) (sub_pos.mpr h)
  have h₂ := mul_le_of_le_one_left S.up.le S.zl
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr S.yl)).mp
  linarith only [S.deficit_identity, S.right_margin, h₁,
    mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (sub_pos.mpr S.yl).le (sub_pos.mpr S.bu).le)]

/-- A deficit in the third weight forces the entire four-point prefix
up to the third node into the first quarter of the scale. -/
theorem quarter (h : S.C < S.L) : S.u < 1 / 4 := by
  have hu := sub_pos.mpr S.ul
  have hb := sub_pos.mpr S.bu
  have hp := S.bp
  have h₁ : S.b ^ 2 * (1 - S.u) ^ 2 < (S.u - S.b) * (S.b - S.u ^ 2) := by
    have h₂ := S.loss_bound h
    have h₃ : S.b ^ 2 * (1 - S.u) ^ 2 <
        (S.u - S.b) * (S.u * (1 - S.u) - S.p * (S.u - S.b)) := by
      field_simp at h₂
      linarith only [h₂]
    linarith only [h₃, mul_nonneg (sub_nonneg.mpr S.pp) (sq_nonneg (S.u - S.b))]
  have h₄ : 4 * S.u * (S.b ^ 2 * (1 - S.u) ^ 2) < 1 * (S.b ^ 2 * (1 - S.u) ^ 2) := by
    linarith only [mul_lt_mul_of_pos_left h₁ (mul_pos (by norm_num : (0:ℝ) < 4) S.up),
      sq_nonneg (S.b * (1 + S.u) - 2 * S.u ^ 2)]
  have hi := (mul_lt_mul_iff_left₀ (show 0 < S.b ^ 2 * (1 - S.u) ^ 2 by positivity)).1 h₄
  linarith only [hi]

theorem below_third (h : S.C < S.L) : S.q < 1 / 3 := by
  have hu := sub_pos.mpr S.ul
  have hb := sub_pos.mpr S.bu
  have ha := sub_pos.mpr S.al
  have ht : S.u - S.p * (S.u - S.b) / (1 - S.u) > 0 :=
    pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg (sq_nonneg _) hu.le)
      (S.loss_bound h)) hb.le
  have h₁ := (div_lt_iff₀ hu).mp (sub_pos.mp ht)
  have h₂ : S.J < S.u := by
    rw [J, div_lt_iff₀ ha]
    linarith only [h₁, mul_pos S.p_pos (sub_pos.mpr S.xu),
      mul_pos S.up (sub_pos.mpr S.au)]
  rw [q, div_lt_iff₀ S.Lp]
  linarith only [h₂,S.quarter h,S.lowerL,S.xu]

theorem right : S.L ≤ S.C ∨ (S.L - S.L * (1 - S.y) / 3 ≤ S.C ∧ S.q < 1 / 3) := by
  rcases le_or_gt S.L S.C with hl | hl
  · exact Or.inl hl
  refine Or.inr ⟨?_, S.below_third hl⟩
  have h₁ := sub_pos.mpr S.au
  have h₂ := sub_pos.mpr S.yl
  have h₃ := sub_pos.mpr S.bu
  have h₄ : S.J * (S.b - S.a) - S.a * S.L < 0 := by
    have hu := sub_pos.mpr S.ul
    linarith only [S.right_margin, mul_nonneg (mul_nonneg (sq_nonneg S.b) hu.le) h₂.le]
  have h₅ : S.z * S.u - S.p * (S.u - S.b) / (1 - S.u) < S.u :=
    sub_lt_self _ (div_pos (mul_pos S.p_pos h₃) (sub_pos.mpr S.ul)) |>.trans_le
      (mul_le_of_le_one_left S.up.le S.zl)
  have hu : S.u < S.L / 3 := by linarith only [S.quarter hl,S.lowerL,S.xu]
  have h₆ := mul_lt_mul_of_pos_left (h₅.trans hu) (mul_pos h₂ h₃)
  have h₇ := mul_pos (mul_pos h₂ S.Lp) (sub_pos.mpr S.ab)
  apply (mul_le_mul_iff_right₀ h₁).1
  linarith only [S.deficit_identity, h₄,h₆,h₇]

end SPR.N9.Variance.Data

