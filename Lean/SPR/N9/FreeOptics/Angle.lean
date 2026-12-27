import SPR.N9.FreeOptics.Product

/-!
# Separating the positive first-root quotient and the falling even factor
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def leadingPart (t : ℝ) := C.upperShape t * C.firstRatio t
def evenBill (t : ℝ) := C.K - C.i + C.evenGap + C.evenProduct / (t - C.α)
def evenAngle (t : ℝ) := 1 + C.evenBill t / (t - C.K)
def angleRise := C.evenGap / (C.q - C.K + C.evenGap) * ((C.q - C.v) / (C.p - C.K))
def relativeSpan := (C.q - C.p) / (C.q - C.v)

theorem leadingPart_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.leadingPart t :=
  mul_pos (C.upperShape_pos ht)
    (div_pos (sub_pos.mpr (C.α_v.trans_le ht)) (C.vpos.trans_le ht))

theorem evenBill_gt {t : ℝ} (ht : C.v ≤ t) : C.evenGap < C.evenBill t := by
  have h := div_pos C.evenProduct_pos (sub_pos.mpr (C.α_v.trans_le ht))
  unfold evenBill
  linarith only [h,C.iK]

theorem evenAngle_gt {t : ℝ} (ht : C.v ≤ t) : 1 < C.evenAngle t :=
  lt_add_of_pos_right _ (div_pos (C.evenGap_pos.trans (C.evenBill_gt ht))
    (sub_pos.mpr (C.Kv.trans_le ht)))

theorem φ_eq {t : ℝ} (ht : C.v ≤ t) : C.φ t = C.leadingPart t * C.evenAngle t := by
  have h := sub_pos.mpr (C.α_v.trans_le ht)
  have hk := sub_pos.mpr (C.Kv.trans_le ht)
  have hp := C.vpos.trans_le ht
  rw [φ,leadingPart,mul_assoc]
  congr 1
  unfold firstRatio evenAngle evenBill evenProduct evenGap
  field_simp
  ring

theorem angleRise_pos : 0 < C.angleRise :=
  mul_pos (div_pos C.evenGap_pos (add_pos (sub_pos.mpr (C.Kv.trans C.vq)) C.evenGap_pos))
    (div_pos (sub_pos.mpr C.vq) (sub_pos.mpr (C.Kv.trans C.vp)))
theorem relativeSpan_pos : 0 < C.relativeSpan := div_pos (sub_pos.mpr C.pq) (sub_pos.mpr C.vq)
theorem relativeSpan_lt : C.relativeSpan < 1 :=
  (div_lt_one (sub_pos.mpr C.vq)).mpr (sub_lt_sub_left C.vp C.q)

theorem relativeSpan_eq : C.relativeSpan * C.chord.S = C.chord.S - C.chord.T := by
  have := sub_pos.mpr C.vp
  have := sub_pos.mpr C.vq
  change C.relativeSpan * C.backPt C.p = C.backPt C.p - C.backPt C.q
  unfold relativeSpan backPt
  field_simp
  ring

theorem angle_cost_eq :
    C.angleRise * C.relativeSpan = C.evenGap / (C.q - C.K + C.evenGap) * ((C.q - C.p) / (C.p - C.K)) := by
  have := sub_pos.mpr C.vq
  unfold angleRise relativeSpan
  field_simp


end SPR.N9.FreePin.Layout
end
