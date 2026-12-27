import SPR.N9.Delayed.Gap

/-!
# One late bound at two choices of the pole
-/
namespace SPR.N9.Delayed
noncomputable section

open Polynomial Bands Ratio Shift
open SPR.N9.Terminal

namespace Chart
variable (C : Chart)

open SecPair PairWidth

theorem αpos : 0 < C.α := C.origin.trans C.ωα
theorem ipos : 0 < C.i := C.αpos.trans C.αi
theorem Kp : C.K < C.p := C.Ki.trans (C.Yγ.trans C.γp)
theorem πK : C.π < C.K := C.πi.trans C.iK
theorem ρK : C.ρ < C.K := C.ρη.trans (C.ηξ.trans (C.ξπ.trans C.πK))

theorem at_lower {x : ℝ} (h : (C.F false).eval x = 0) :
    (C.normWidth true).eval x = plus C.stage C.ρ C.π x := by
  rw [normWidth,eval_mul,eval_C,C.even,eval_sub,h,sub_zero,C.Fplus]
  rw [show C.lead true true = C.focus true from rfl,inv_mul_cancel_left₀ (C.focus_pos true).ne']
  rfl

theorem feeAt {i : ℝ} (hi : 0 < i) (hiY : i < C.Y) (z : ℝ) (hz : C.p ≤ z) :
    (C.normWidth false).eval z ≤
      (C.N-C.γ)/(C.γ-i)*(z-i)*(z-C.ξ)*(z-C.K)*z := by
  have hωη : C.ω < C.η := C.ωα.trans (C.αz.trans (C.zr.trans
    (C.ra.trans (C.aρ.trans C.ρη))))
  have hηk : C.η < C.k :=
    sub_lt_sub_right (C.ok.upper false true (by decide : (1 : Fin 4) < 2)) _
  have hd := C.normal false
  let P := { C.stage with i := i, α := 0, αi := hi, iY := hiY }
  have hw := late_bound (P := P) hd.coeff C.origin hωη hηk C.kY (hd.pos _ C.origin)
    hi C.γn (C.ny.trans (C.yj.trans C.jp)) (C.ξπ.trans (C.πK.trans C.Kp)) C.Kp
    (div_pos (C.lead_pos false true) (C.focus_pos false)) C.oddEval hz
  refine hw.le.trans_eq ?_
  rw [P.ae,P.de]
  change (C.N-C.γ)/(C.γ-i)*(z-i)*cubic 0 C.ξ C.K z = _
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
  price := by
    intro z hz
    rw [C.stage.ae,C.stage.de,pow_one,mul_one]
    exact C.feeAt C.ipos (C.iK.trans C.Ki) z hz

theorem newFee (z : ℝ) (hz : C.p ≤ z) : (C.normWidth false).eval z ≤
    C.stage.G.a/(C.stage.G.d+C.stage.I)*(z-C.α)*(z-C.ξ)*(z-C.K)*z := by
  rw [C.stage.ae,C.stage.de,PairJet.Stage.I,sub_add_sub_cancel]
  exact C.feeAt C.αpos (C.αi.trans (C.iK.trans C.Ki)) z hz

end Chart

namespace Chart
variable (C : Chart)

open SecPair PairWidth

def scale := C.hi*C.focus true*C.focus true*C.focus false
theorem scale_pos : 0 < C.scale :=
  mul_pos (mul_pos (mul_pos C.hp (C.focus_pos _)) (C.focus_pos _)) (C.focus_pos _)

theorem real_F : C.topF = const (C.focus true)*C.pack.evenPart := C.jetF

theorem real_H : C.topH = const (C.focus false)*C.pack.oddPart := by
  have he : C.stage.tilt 1 0 = 1 := by simp [PairJet.Stage.tilt]
  change C.topH = const (C.focus false) *
    (C.B.X^1 * C.S C.ξ * C.S C.K * C.S C.N * C.stage.tilt 1 0)
  rw [he,pow_one,mul_one]
  exact C.jetH

theorem determinant :
    C.topF*C.D₀ + C.topH*C.E = const (C.focus true)*const (C.focus false)*C.pack.det := by
  rw [C.real_F,C.real_H]
  have h (b : Bool) : jet C.B (C.width b) =
      const (C.focus b)*jet C.B (C.normWidth b) := by
    rw [C.regular,map_mul,jet_C]
  rw [D₀,E,h,h]
  change _ = _*(C.pack.evenPart*jet C.B (C.normWidth false) +
    C.pack.oddPart*jet C.B (C.normWidth true))
  ring

end Chart

end
end SPR.N9.Delayed
