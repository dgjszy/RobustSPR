import SPR.N9.Terminal.Cap

/-!
# Feeding the two actual widths and the proved gap to the comparison
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

theorem αpos : 0 < C.α := C.origin.trans C.ωα
theorem ipos : 0 < C.i := C.αpos.trans C.αi
theorem Kp : C.K < C.p := C.Ki.trans (C.Yγ.trans C.γp)
theorem πK : C.π < C.K := C.πb.trans (C.bu.trans C.above)
theorem ρK : C.ρ < C.K := C.ρη.trans (C.ηξ.trans (C.ξπ.trans C.πK))

theorem at_lower {x : ℝ} (h : (C.F false).eval x = 0) :
    (C.normWidth true).eval x = plus C.stage C.ρ C.π x := by
  rw [normWidth,eval_mul,eval_C,C.even,eval_sub,h,sub_zero,C.Fplus]
  rw [show C.lead true true = C.focus true from rfl,inv_mul_cancel_left₀ (C.focus_pos true).ne']
  rfl

theorem fee (z : ℝ) (hz : C.p ≤ z) :
    (C.normWidth false).eval z ≤
      C.stage.G.a/C.stage.G.d*(z-C.i)*(z-C.ξ)*(z-C.K)*z^(1:ℕ)*1 := by
  have hωη := C.ωα.trans (C.αρ.trans C.ρη)
  have hηk : C.η < C.k :=
    sub_lt_sub_right (C.ok.upper false true (by decide : (1 : Fin 4) < 2)) _
  have hd := C.normal false
  have hw := late_bound (P := C.stage) hd.coeff C.origin hωη hηk C.kY (hd.pos _ C.origin)
    C.ipos C.γn (C.ny.trans (C.yj.trans C.jp)) (C.ξπ.trans (C.πK.trans C.Kp)) C.Kp
    (div_pos (C.lead_pos false true) (C.focus_pos false)) C.oddEval hz
  refine hw.le.trans_eq ?_
  change C.stage.G.a/C.stage.G.d*(z-C.i)*cubic 0 C.ξ C.K z = _
  unfold cubic
  ring

def pack : Package where
  P := C.stage
  ρ := C.ρ
  π := C.π
  K := C.K
  ξ := C.ξ
  s := 1
  A := 1
  k := 0
  E := C.normWidth true
  D := C.normWidth false
  α0 := C.αpos.le
  iK := C.iK
  ρK := C.ρK
  Kp := C.Kp
  ξπ := C.ξπ
  πp := C.πK.trans C.Kp
  even := (C.normal true).coeff
  evenDeg := (C.normal true).degree
  odd := (C.normal false).coeff
  oddDeg := (C.normal false).degree
  oddPos := (C.normal false).pos
  low := C.at_lower (by
    change (C.F false).eval C.α = 0
    rw [F,taylor_eval,α,sub_add_cancel]
    exact C.ok.root _ _ _)
  mid := C.at_lower (by
    change (C.F false).eval C.i = 0
    rw [F,taylor_eval,i,sub_add_cancel]
    exact C.ok.root _ _ _)
  high := C.at_lower (by
    change (C.F false).eval C.Y = 0
    rw [F,taylor_eval,Y,sub_add_cancel]
    exact C.ok.root _ _ _)
  remote := ⟨one_pos,le_rfl,by rw [zero_mul,mul_one]; exact C.stage.G.ap.le⟩
  price := C.fee

end Chart

end
end SPR.N9.Terminal
