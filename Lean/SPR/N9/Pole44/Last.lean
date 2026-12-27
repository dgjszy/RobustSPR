import SPR.N9.Pole44.Early
import SPR.N9.Pole44.Extra

/-!
# Exact ratio of upper readings at the last two contacts
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

theorem shift_bound : -C.ε < C.ξ - C.η := by
  have ha := C.αp.trans (C.ατ.trans (C.τr.trans (C.ra.trans (C.aρ.trans C.ρη))))
  have h := (C.width false).mono (x := 0) le_rfl ha.le
  change C.W.eval 0 ≤ C.W.eval C.η at h
  rw [C.evalW,C.evalW,C.odd_zero,C.evalJ1,C.evalJ0,C.evalJ0] at h
  refine displacement C.ordered ha C.ηξ (C.ξπ.trans (C.πi.trans C.iu))
    (C.um.trans C.mN) ?_
  apply le_of_mul_le_mul_left _ (C.lp false false)
  linarith only [h]

theorem balance {t : ℝ} (h : (C.S false true).eval t = 0) :
    C.scale true * (((t-C.r)*(t-C.s)*(t-C.h)*(t-C.l)) *
      ((t-C.ρ)*(t-C.π)*(t-C.γ)*(t-C.δ))) =
    -(C.lo*C.lead false false) * (((t-C.c)*(t-C.d)*(t-C.j)) *
      ((t-C.ε)*(t-C.ξ)*(t-C.u)*(t-C.N))) := by
  rw [C.read,C.evalF1,C.evalJ0] at h
  change C.hi*((C.r-t)*(C.s-t)*(C.h-t)*(C.l-t))*_ -
    C.lo*((C.c-t)*(C.d-t)*(C.j-t))*_ = 0 at h
  rw [sub_eq_zero,← neg_sub t C.r,← neg_sub t C.s,← neg_sub t C.h,
    ← neg_sub t C.l,← neg_sub t C.c,← neg_sub t C.d,← neg_sub t C.j] at h
  simp only [neg_mul,mul_neg,neg_neg] at h
  unfold scale
  simp only [neg_mul]
  rw [mul_mul_mul_comm C.hi, mul_mul_mul_comm C.lo]
  exact h

open SPR.N8.Chord

theorem ratio (he : C.row = 7) :
    let f := Chord.dist C.m C.p
    f C.r * f C.s * f C.h * f C.l * (f C.ρ * f C.π * f C.γ * f C.δ) =
      (f C.c * f C.d * f C.j) * (f C.ε * f C.ξ * f C.u * f C.N) := by
  have hh := congrArg₂ (fun x y : ℝ => |x| / |y|) (C.balance C.at_p) (C.balance (C.at_m he))
  simp only [abs_mul,abs_neg] at hh
  rw [mul_div_mul_left _ _ (abs_ne_zero.mpr (C.sp true).ne'),
    mul_div_mul_left _ _ (mul_ne_zero (abs_ne_zero.mpr C.lop.ne')
      (abs_ne_zero.mpr (C.lp false false).ne'))] at hh
  dsimp only [Chord.dist]
  simp only [div_mul_div_comm]
  exact hh
end Chart
end
end SPR.N9.Pole44
