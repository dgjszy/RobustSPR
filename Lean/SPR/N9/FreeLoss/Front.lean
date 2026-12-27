import SPR.N9.FreeLoss.Bend
import SPR.N9.FreeOptics.Angle

/-!
# A single multiplicative loss at the true first root
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def firstLoss (t : ℝ) := C.z * (C.q - C.v) / ((C.q - C.z) * t)
def combinedLoss (t : ℝ) := C.shapeLoss t + C.firstLoss t
def relDist (t : ℝ) := (C.q - t) / (C.q - C.v)

theorem firstLoss_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.firstLoss t :=
  div_pos (mul_pos C.zpos (sub_pos.mpr C.vq))
    (mul_pos (sub_pos.mpr C.zq) (C.vpos.trans_le ht))

theorem firstRatio_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.firstRatio t :=
  div_pos (sub_pos.mpr (C.α_v.trans_le ht)) (C.vpos.trans_le ht)

theorem firstRatio_gap {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q) :
    C.firstRatio t < C.firstRatio C.q := by
  rw [firstRatio,firstRatio,div_lt_div_iff₀ (C.vpos.trans_le ht) (C.vpos.trans C.vq)]
  linarith only [mul_pos (C.origin.trans C.ωα) (sub_pos.mpr hq)]

theorem firstRatio_loss {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q) :
    C.firstRatio C.q - C.firstRatio t <
      C.firstLoss t * C.relDist t * C.firstRatio C.q := by
  have h := C.vpos.trans_le ht
  have hq' := h.trans hq
  have := sub_pos.mpr C.zq
  have := sub_pos.mpr C.vq
  unfold firstRatio firstLoss relDist
  field_simp
  linarith only [mul_pos (mul_pos hq' (sub_pos.mpr C.αz)) (sub_pos.mpr hq)]

theorem relDist_pos {t : ℝ} (hq : t < C.q) : 0 < C.relDist t :=
  div_pos (sub_pos.mpr hq) (sub_pos.mpr C.vq)

theorem combine_head {t : ℝ} (ht : C.v ≤ t) (hq : t < C.q) :
    (1 - C.combinedLoss t * C.relDist t) * C.leadingPart C.q < C.leadingPart t := by
  have h := (lt_div_iff₀ (sub_pos.mpr C.vq)).mpr (C.shape_compare ht hq)
  rw [mul_div_assoc] at h
  change C.upperShape C.q - C.upperShape t < C.shapeLoss t * C.relDist t at h
  have he := mul_lt_mul_of_pos_right h (C.firstRatio_pos ht)
  have hh := mul_lt_mul_of_pos_left (C.firstRatio_loss ht hq) (C.upperShape_pos C.vq.le)
  have hb := (C.firstRatio_gap ht hq).trans
    (lt_mul_of_one_lt_left (C.firstRatio_pos C.vq.le) (C.upperShape_gt C.vq.le))
  unfold combinedLoss leadingPart
  linarith only [he,hh,mul_lt_mul_of_pos_left hb
    (mul_pos (C.shapeLoss_pos ht) (C.relDist_pos hq))]


end SPR.N9.FreePin.Layout
end
