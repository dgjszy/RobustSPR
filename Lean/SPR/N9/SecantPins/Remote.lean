import SPR.N9.SecantPins.Exact

/-!
# Evaluate the odd weak block at the last upper root
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def span := C.δ-C.v
def toEnd (t : ℝ) := (C.δ-t)/(t-C.v)

theorem span_pos : 0 < span C := sub_pos.mpr (vδ C)
theorem vk : C.v < C.k := C.vd.trans (C.dx.trans C.xk)
theorem kδ : C.k < C.δ :=
  C.kY.trans (C.Yγ.trans (C.γn.trans (C.ny.trans ((yp C).trans (C.pN.trans C.Nδ)))))
theorem pδ : C.p < C.δ := C.pN.trans C.Nδ
theorem yδ : C.y < C.δ := (yp C).trans (pδ C)
theorem δpos : 0 < C.δ := C.zero_v.trans (vδ C)
theorem cv : C.c < C.v := (cu C).trans C.uv

theorem end_pos {t : ℝ} (ht : C.v < t) (hd : t < C.δ) : 0 < toEnd C t :=
  div_pos (sub_pos.mpr hd) (sub_pos.mpr ht)

theorem before {a b : ℝ} (ha : C.v < a) (hab : a < b) :
    toEnd C b < toEnd C a := by
  rw [toEnd,toEnd,div_lt_div_iff₀ (sub_pos.mpr (ha.trans hab)) (sub_pos.mpr ha)]
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr (vδ C))]

def remote := C.δ/C.v * toEnd C C.k
theorem remote_pos : 0 < remote C := mul_pos (div_pos (δpos C) C.zero_v)
  (end_pos C (vk C) (kδ C))

theorem gain_odd :
    remote C * toEnd C C.p <
      grow C C.c C.δ * toEnd C C.d * toEnd C C.j := by
  have hc : C.δ/C.v < grow C C.c C.δ := by
    have h := grow_eq C (cv C) C.δ
    have hp := sub_pos.mpr (cv C)
    have he := mul_pos (span_pos C) (C.origin.trans (C.ωα.trans (C.αρ.trans C.ρc)))
    unfold span at he
    rw [div_lt_iff₀ C.zero_v]
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [he,congrArg (fun t => t*C.v) h]
  have hp := end_pos C (vp C) (pδ C)
  have hk := end_pos C (vk C) (kδ C)
  have hd := before C C.vd (C.dx.trans C.xk)
  have hj := before C (vj C) C.jp
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc hk) hp).trans
    ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hd
      ((div_pos (δpos C) C.zero_v).trans hc)) hp).trans
      (mul_lt_mul_of_pos_left hj (mul_pos (growing C (cv C) (vδ C)) (hk.trans hd))))

end
end SPR.N9.SecantPins
