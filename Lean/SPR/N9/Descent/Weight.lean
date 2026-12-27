import SPR.N9.Pencil.Frame

/-!
# Ordinary high-factor loss without translating the first low root
-/

namespace SPR.N9.Descent

noncomputable section

open Split Pencil

/-- Only the original ordinary width enters this cost. -/
def slack (p t : ℝ) := min 1 (1 - t + 2 * (p - 1) * t)

theorem slack_pos {p t : ℝ} (hp : 1 < p) (ht : 0 < t) (hu : t < 1) :
    0 < slack p t := lt_min one_pos (add_pos (sub_pos.mpr hu)
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) ht))

theorem slack_le (p t : ℝ) : slack p t ≤ 1 := min_le_left _ _

theorem slack_anti {p a b : ℝ} (ha : 0 < a) (hab : a < b) : slack p b ≤ slack p a := by
  apply le_min (slack_le _ _)
  rcases le_total 0 (2 * p - 3) with h|h
  · linarith only [slack_le p b,mul_nonneg h ha.le]
  linarith only [show slack p b ≤ 1 - b + 2 * (p-1) * b from min_le_right _ _,
    mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hab.le)]

namespace Weight
variable (S : Scale) {t : ℝ}

def upper (t : ℝ) := (1 - S.y * t) * (1 - S.z * t)
def lower (t : ℝ) := (1 - S.x * t) * (1 - S.w * t)

theorem diff (t : ℝ) : upper S t - lower S t =
    t * (S.T * (1 - S.x * t) + S.B * t) := by
  unfold upper lower Scale.T Scale.B
  ring

theorem shift (ht : 0 < t) (hu : t < 1) {j : ℝ} (hj : j < 1) :
    0 < 1 - j * t :=
  sub_pos.mpr ((mul_lt_of_lt_one_left ht hj).trans hu)

theorem wp : S.w < S.z := mul_lt_mul_of_pos_left S.H.ar S.pos

theorem upper_pos (ht : 0 < t) (hu : t < 1) : 0 < upper S t :=
  mul_pos (shift ht hu S.yu) (shift ht hu S.zu)

theorem lower_pos (ht : 0 < t) (hu : t < 1) : 0 < lower S t :=
  mul_pos (shift ht hu S.lt) (shift ht hu ((wp S).trans S.zu))

theorem easy (ht : 0 < t) (hu : t < 1) :
    (1 - t) * upper S t ≤ lower S t := by
  have h₁ := shift ht hu S.yu
  have h₂ := shift ht hu S.zu
  have h₃ : (1-t) * (1-S.y*t) ≤ 1-S.x*t :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hu.le) (sub_le_self _ (mul_pos S.yp ht).le)).trans
      (sub_le_sub_left (mul_le_of_le_one_left ht.le S.lt.le) _)
  rw [upper,← mul_assoc]
  exact mul_le_mul h₃ (sub_le_sub_left (mul_le_mul_of_nonneg_right (wp S).le ht.le) _)
    h₂.le (shift ht hu S.lt).le

theorem small (h : S.Positive) (ht : 0 < t) (hu : t < 1) (hp : S.p * t ≤ 1) :
    (1-t) * (upper S t - lower S t) ≤ 2 * (S.p-1) * t * lower S t := by
  have h₁ := shift ht hu S.lt
  have h₂ := shift ht hu ((wp S).trans S.zu)
  have h₃ := sub_nonneg.mpr (mul_le_of_le_one_left ht.le S.lt.le)
  have h₄ := sub_nonneg.mpr (mul_le_of_le_one_left ht.le ((wp S).trans S.zu).le)
  have hb : S.D * t ≤ 1 - S.w * t := by
    have hh := mul_le_mul_of_nonneg_right h.Tlt.le ht.le
    unfold Scale.D
    unfold Scale.T at hh
    linarith only [hh,hp]
  have hr : S.B * t ≤ S.T * (1 - S.w * t) := by
    have hh : S.B < S.D * S.T := sub_pos.mp h.Rpos
    exact (mul_le_mul_of_nonneg_right hh.le ht.le).trans
      (by rw [mul_comm S.D,mul_assoc]; exact mul_le_mul_of_nonneg_left hb h.Tpos.le)
  have hv : (1-t) * (S.T * (1-S.x*t)) ≤ S.T * lower S t := by
    rw [mul_comm (1-t),lower,← mul_assoc S.T]
    exact mul_le_mul_of_nonneg_left (show 1-t ≤ 1-S.w*t by linarith only [h₄])
      (mul_pos h.Tpos h₁).le
  have hw : (1-t) * (S.B*t) ≤ S.T * lower S t := by
    apply le_trans (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu.le))
    rw [lower,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show 1-t ≤ 1-S.x*t by linarith only [h₃]) h₂.le) h.Tpos.le
  rw [diff,mul_left_comm, mul_add]
  have hvw := mul_le_mul_of_nonneg_left (add_le_add hv hw) ht.le
  linarith only [hvw,mul_le_mul_of_nonneg_right h.Tlt.le (mul_pos ht (lower_pos S ht hu)).le]

end Weight

end
end SPR.N9.Descent

