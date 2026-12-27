import SPR.N9.Terminal.Match

/-!
# The endpoint order implies the whole open gap constraint
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

open PairJet
theorem cap : 2*(C.q-C.N) < C.γ-C.Y+2*(C.N-C.γ) := by
  have h := C.price
  unfold Z at h
  have hp := sub_pos.mpr C.γq
  have hy := sub_pos.mpr (C.Yγ.trans C.γq)
  have hn := sub_pos.mpr (C.Nδ.trans C.δq)
  field_simp at h
  have hh : 4*(C.q-C.N) < (C.q-C.Y)+(C.q-C.γ) := by
    apply lt_of_mul_lt_mul_right _ (add_pos hy hp).le
    linarith only [h,sq_nonneg ((C.q-C.Y)-(C.q-C.γ))]
  linarith only [hh]

theorem γp : C.γ < C.p := C.γn.trans (C.ny.trans (C.yj.trans C.jp))
theorem Ki : C.K < C.Y := C.Kv.trans (C.vd.trans (C.dx.trans (C.xk.trans C.kY)))
theorem αi : C.α < C.i :=
  sub_lt_sub_right (C.ok.upper true false (by decide : (0 : Fin 4) < 1)) _

def stage : Stage where
  toSpan := C.B
  α := C.α
  i := C.i
  Y := C.Y
  γ := C.γ
  N := C.N
  δ := C.δ
  αi := C.αi
  iY := C.iK.trans C.Ki
  Yγ := C.Yγ
  γp := C.γp
  pN := C.pN
  Nδ := C.Nδ
  δq := C.δq
  cap := C.cap

end Chart

end
end SPR.N9.Terminal
