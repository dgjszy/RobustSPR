import SPR.N9.Fifth115.Interpolation
import SPR.N9.SingleScale.Volumes

/-!
# The weak lower reading between s and i, and at x

Cancel the same signed factor before comparing with the first contact.
-/
noncomputable section
namespace SPR.N9.SingleWindow
open Twelve
variable (D : Frame)

def base (t : ℝ) := (t - D.c) * (D.d - t) * (D.j - t)
def pot (t : ℝ) := t * (D.β - t) * (D.ν - t)
def burden (t : ℝ) := (t - D.r) * (t - D.s) / (t - D.c) * ((t - D.α) / t)*
    ((D.i - t) / (D.d - t)) * ((D.h - t) * D.bundle t)

theorem odd (t : ℝ) : D.odd t = base D t * pot D t * (t - D.η) := by
  rw [Frame.odd,base,pot,← neg_sub D.d,← neg_sub D.j,← neg_sub D.β,← neg_sub D.ν]
  simp only [mul_neg,neg_mul,neg_neg]
  ac_rfl

set_option maxHeartbeats 650000 in
theorem scale {t : ℝ} (hp : 0 < t) (hc : D.c < t) (hd : D.d ≠ t)
    (hj : t < D.j) (hb : t < D.β) (hn : t < D.ν) :
    base D t * pot D t * burden D t = -(D.weak t * D.low t) := by
  have hc' := sub_pos.mpr hc
  have hd' := sub_ne_zero.mpr hd
  have hj' := sub_pos.mpr hj
  have hb' := sub_pos.mpr hb
  have hn' := sub_pos.mpr hn
  rw [base,pot,burden,← D.unbundle,Frame.scaleRoot,Frame.weak,Frame.low]
  rw [← neg_sub D.i,← neg_sub D.h,← neg_sub D.l,← neg_sub D.k,← neg_sub D.n]
  simp only [mul_neg,neg_mul,neg_neg]
  field_simp

theorem identity {t : ℝ} (hp : 0 < t) (hc : D.c < t) (hd : D.d ≠ t)
    (hj : t < D.j) (hb : t < D.β) (hn : t < D.ν) :
    D.S t = base D t * pot D t * (D.g * (t - D.η) - burden D t) := by
  rw [Frame.S,odd,mul_sub _ _ (burden D t),scale D hp hc hd hj hb hn,sub_neg_eq_add,add_comm]
  congr 1
  ac_rfl

theorem pot_pos {t : ℝ} (hp : 0 < t) (hb : t < D.β) (hn : t < D.ν) :
    0 < pot D t := mul_pos (mul_pos hp (sub_pos.mpr hb)) (sub_pos.mpr hn)

end SPR.N9.SingleWindow
end
