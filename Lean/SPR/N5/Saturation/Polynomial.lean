import SPR.N5.Saturation.Base
import SPR.N5.FixedFirst.Contacts

/-!
# A cubic correction through all three contacts

The leading coefficient of the physical even part is −b, while its odd
part has leading coefficient one before the axes are rescaled.
-/

namespace SPR.N5.FixedFirst.Frame

noncomputable section

variable (K : Frame)

/-- The sheared even part has a cubic correction. -/
def cubic (k t : ℝ) := (k - t) * K.P t + K.gainSum * K.E t * (t - K.z)

/-- The odd part has the new root k, beyond all three contacts. -/
def quadratic (k t : ℝ) := (k - t) * (K.h - t)

/-- Undo the shear before testing a physical corner. -/
def physical (k t : ℝ) := K.cubic k t - K.A * K.J * t * K.quadratic k t

variable {k t : ℝ}

theorem correction_coef (hk : K.Window k) (ht : 0 ≤ t) :
    0 ≤ (k - t) * K.R + K.gainSum * (t - K.z) := by
  have h := hk.cap
  unfold gainSum at h ⊢
  linarith only [h, mul_nonneg K.hy ht]

private theorem slope : 0 < K.m - K.j := by
  linarith only [K.ZL, mul_nonneg K.hZ K.hL.le, K.hy, K.hx, K.xz, show K.y = 1 - K.j by rfl]

private theorem concave {t : ℝ} (hl : 1 ≤ t) (hu : t ≤ K.x) :
    K.P t - K.R * K.E t < 0 := by
  have h₀ : K.P 1 < 0 := by
    have hh := K.matched
    unfold u L v at hh
    unfold P v
    linarith only [hh, mul_pos K.wt K.slope]
  have h₁ : K.P K.x < 0 := by
    have hh := mul_pos (mul_pos K.hv (show 0 < 1 - K.τ by linarith only [K.half])) K.xp
    unfold P
    linarith only [hh]
  have h₂ : 0 < (K.x - t) * (-K.P 1) + (t - 1) * (-K.P K.x) := by
    rcases eq_or_lt_of_le hu with rfl | h
    · exact add_pos_of_nonneg_of_pos (by simp) (mul_pos
        (sub_pos.mpr K.hx) (neg_pos.mpr h₁))
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (neg_pos.mpr h₀))
      (mul_nonneg (sub_nonneg.mpr hl) (neg_pos.mpr h₁).le)
  have h₃ := mul_nonneg K.hu.le (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  apply neg_of_mul_neg_right _ K.hu.le
  unfold u at h₃ ⊢
  unfold P E
  unfold P at h₂
  linarith only [h₂, h₃]

theorem negative (hk : K.Window k) (hl : 1 ≤ t) (hu : t ≤ K.x) :
    K.cubic k t < 0 := by
  have ht := hu.trans_lt (K.xz.trans hk.above)
  have he : K.E t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hl) (sub_nonpos.mpr hu)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos
    (K.correction_coef hk (zero_le_one.trans hl)) he
  have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr ht) (K.concave hl hu)
  unfold cubic
  linarith only [h₁, h₂]

theorem cubic_zero (hk : K.Window k) : 0 < K.physical k 0 := by
  unfold physical cubic P E
  linarith only [mul_lt_mul_of_pos_left hk.cap K.xp, mul_nonneg (mul_pos hk.pos K.xp).le K.dh]

end
end SPR.N5.FixedFirst.Frame
