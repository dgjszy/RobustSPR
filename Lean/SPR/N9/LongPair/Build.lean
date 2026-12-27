import SPR.N9.LongPair.Fee
import SPR.N9.LongPair.Cap

/-!
# The regular instance of the common determinant obstruction
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

theorem at_lower {x : ℝ} (h : (C.F false).eval x = 0) :
    (C.normWidth false).eval x = plus C.stage C.ρ C.π x := by
  rw [normWidth,eval_mul,eval_C,C.even,eval_sub,h,sub_zero,F,root_value C.R.ref.stable,
    Fin.prod_univ_four]
  change _ * (C.focus false * ((x-C.ρ)*(x-C.π)*(x-C.γ)*(x-C.δ))) = _
  rw [inv_mul_cancel_left₀ (C.focus_pos false).ne']
  rfl

theorem fee (y : ℝ) (hy : C.p ≤ y) :
    (C.normWidth true).eval y ≤
      C.stage.G.a/C.stage.G.d*(y-C.i)*(y-C.ξ)*(y-C.K)*y^(0:ℕ)*(C.W-C.γ) := by
  rw [C.stage.ae,C.stage.de,pow_zero,mul_one]
  exact C.terminal_fee hy

def pack : Package where
  P := C.stage
  ρ := C.ρ
  π := C.π
  K := C.K
  ξ := C.ξ
  s := 0
  A := C.W-C.γ
  k := 1
  E := C.normWidth false
  D := C.normWidth true
  α0 := C.origin.le
  iK := C.iK
  ρK := C.ρK
  Kp := C.Kp
  ξπ := C.ξπ
  πp := C.πK.trans C.Kp
  even := (C.normal false).coeff
  evenDeg := (C.normal false).degree
  odd := (C.normal true).coeff
  oddDeg := C.odd_bound
  oddPos := (C.normal true).pos
  low := C.at_lower (root_eval C.R.ref.stable false false 0)
  mid := C.at_lower (root_eval C.R.ref.stable false false 1)
  high := C.at_lower (root_eval C.R.ref.stable false false 2)
  remote := C.far
  price := C.fee

end Chart

end
end SPR.N9.LongPair
