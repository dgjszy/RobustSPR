import SPR.N9.LongPair.Match

/-!
# Both gap inequalities, including the far endpoint
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

open PairJet
theorem cap : 2*(C.q-C.N) < C.γ-C.Y+2*(C.N-C.γ) := by
  have h : C.Z C.Y+C.Z C.γ < C.Z C.N :=
    (lt_add_of_pos_right _ (inv_pos.mpr (sub_pos.mpr (C.ql.trans C.lW)))).trans C.price
  unfold Z at h
  have hp := sub_pos.mpr C.γq
  have hy := sub_pos.mpr (C.Yγ.trans C.γq)
  have hn := sub_pos.mpr (C.Nδ.trans C.δq)
  field_simp at h
  have hh : 4*(C.q-C.N) < (C.q-C.Y)+(C.q-C.γ) := by
    apply lt_of_mul_lt_mul_right _ (add_pos hy hp).le
    linarith only [h,sq_nonneg ((C.q-C.Y)-(C.q-C.γ))]
  linarith only [hh]

def stage : Stage where
  toSpan := C.span
  α := C.α
  i := C.i
  Y := C.Y
  γ := C.γ
  N := C.N
  δ := C.δ
  αi := C.αi
  iY := C.iK.trans C.KY
  Yγ := C.Yγ
  γp := C.γp
  pN := C.pN
  Nδ := C.Nδ
  δq := C.δq
  cap := C.cap

theorem γW : C.γ < C.W := C.γq.trans C.qW
theorem remote_gap : (C.q-C.γ)^2 < (C.N-C.γ)*(C.W-C.γ) := by
  have h : C.Z C.γ+(C.W-C.q)⁻¹ < C.Z C.N := by
    have hp : 0 < C.Z C.Y := inv_pos.mpr (sub_pos.mpr C.Yq)
    linarith only [C.price,hp]
  unfold Z at h
  have hn := sub_pos.mpr (C.Nδ.trans C.δq)
  have hg := sub_pos.mpr C.γq
  have hw := sub_pos.mpr C.qW
  field_simp at h
  linarith only [h]

theorem far : C.stage.Remote (C.W-C.γ) 1 := by
  refine ⟨sub_pos.mpr C.γW,zero_le_one,?_⟩
  rw [one_mul,C.stage.ae,C.stage.be]
  exact C.remote_gap.le

end Chart

end
end SPR.N9.LongPair
