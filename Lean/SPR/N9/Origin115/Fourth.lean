import SPR.N9.Origin115.Odd

/-!
# The fourth physical mark at w uses the same amplitude as a and b
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8 SPR.N9.Twelve
variable (C : Chart)

def probe := (C.w-C.r)*(C.s-C.w)*(C.w-C.ρ)*(C.π-C.w) /
  ((C.w-C.c)*(C.w-C.ε)*(C.ξ-C.w))

theorem probe_pos : 0 < C.probe :=
  div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (C.rc.trans C.cw)) (sub_pos.mpr C.ws))
    (sub_pos.mpr (C.ρc.trans C.cw))) (sub_pos.mpr C.wπ))
    (mul_pos (mul_pos (sub_pos.mpr C.cw) (sub_pos.mpr C.wε)) (sub_pos.mpr C.wξ))

def lateOdd (u : Bool) := if u then C.lead false true*((C.β-C.w)*(C.ν-C.w))
  else C.lead false false*((C.u-C.w)*(C.N-C.w))

theorem late_pos : 0 < C.lateOdd true := mul_pos (C.lp _ _)
  (mul_pos (sub_pos.mpr C.wβ) (sub_pos.mpr C.wν))

theorem late_charge_w : C.lateOdd false * C.oddFactor < C.lateOdd true := by
  have hk : 0 < C.β-C.w-C.oddGap := by linarith only [C.wu,C.odd_open.2]
  rw [oddFactor,← mul_div_assoc,div_lt_iff₀ hk]
  have he := mul_lt_mul_of_pos_right C.odd_reserve (sub_pos.mpr C.wβ)
  exact he.trans_eq (by simp [lateOdd]; ring)

set_option maxHeartbeats 750000 in
theorem fourth_eq (hs : C.row = 6) (L : Twin.Pair) :
    C.probe * C.lateOdd true = (C.capture hs L).cash C.w * C.lateOdd false := by
  have hw := C.balance C.at_w
  have hc := sub_pos.mpr C.cw
  have he := sub_pos.mpr C.wε
  have hx := sub_pos.mpr C.wξ
  have hh := sub_pos.mpr (C.wβ.trans C.βh)
  have hl := sub_pos.mpr (C.wN.trans C.Nl)
  have hg := sub_pos.mpr (C.wm.trans (C.mγ hs))
  have hd := sub_pos.mpr (C.wN.trans C.Nδ)
  have hu := C.sp true
  change C.probe * C.lateOdd true =
    C.gain true*((C.d-C.w)/(C.h-C.w)*((C.j-C.w)/(C.l-C.w))*
      ((C.β-C.w)/(C.γ-C.w))*((C.ν-C.w)/(C.δ-C.w))) * C.lateOdd false
  simp only [probe,lateOdd,if_true,Bool.false_eq_true,if_false,gain,cost]
  field_simp
  rw [← neg_sub C.s,← neg_sub C.h,← neg_sub C.l,← neg_sub C.π,← neg_sub C.γ,← neg_sub C.δ,
    ← neg_sub C.d,← neg_sub C.j,← neg_sub C.ξ,← neg_sub C.u,← neg_sub C.N] at hw
  simp only [neg_mul,mul_neg,neg_neg] at hw
  convert congrArg (fun x => x*(C.lead false true*(C.β-C.w)*(C.ν-C.w))) hw using 1 <;>
    generalize C.w - C.r = x₁, C.s - C.w = x₂, C.h - C.w = x₃, C.l - C.w = x₄,
      C.w - C.ρ = y₁, C.π - C.w = y₂, C.γ - C.w = y₃, C.δ - C.w = y₄,
      C.w - C.c = z₁, C.d - C.w = z₂, C.j - C.w = z₃, C.w - C.ε = z₄,
      C.ξ - C.w = u₁, C.u - C.w = u₂, C.N - C.w = u₃, C.β - C.w = u₄,
      C.ν - C.w = u₅ <;> ring

end
end SPR.N9.Pole44.Chart
