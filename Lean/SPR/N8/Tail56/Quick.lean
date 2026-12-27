import SPR.N8.Tail56.Fast

/-!
# Positive residual derivative after transferring the extra power
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

theorem quick (h : T.fast = true) (hc : 0 < T.c) (L : Twin.Pair)
    (hm : 0 < L.val T.m) (hl : L.p < L.m * T.m) :
    T.Good (fastDiv L) := by
  have h₁ := T.mh
  have h₂ := T.ph
  have h₃ := sub_pos.mpr T.mp
  have h₄ := sub_pos.mpr hl
  have h₅ := L.pp
  have h₆ := pos_of_mul_pos_left (L.pp.trans hl) h₁.le
  have h₇ := sub_pos.mpr (hl.trans (mul_lt_mul_of_pos_left T.mp h₆))
  have ha : 0 ≤ 2*(L.m*T.m-L.p)/T.m^3 := by positivity
  have hr : (T.p-T.m)*T.z*(2*(L.m*T.m-L.p)/T.m^3) ≤ fastDiv L T.p-fastDiv L T.m := by
    unfold z fastDiv
    field_simp
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_nonneg h₅.le (sq_nonneg (T.p-T.m))]
  refine ⟨div_pos hm (sq_pos_of_pos h₁),sub_nonneg.mp
    ((mul_nonneg (mul_pos h₃ T.zp).le ha).trans hr),_,_,fast_deriv L h₁,fast_deriv L h₂,
    by positivity,T.fast_bound h hc ha ?_ hr⟩
  unfold z
  field_simp
  linarith only [mul_pos h₃ h₅]

end Meter

end
end SPR.N8.Tail56
