import SPR.N8.Tail56.Slow

/-!
# The secant of L/t lies below its derivative at the right endpoint
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

open Five

theorem steady (h : T.fast = false) (hc : 0 < T.c) (L : Twin.Pair)
    (hm : 0 < L.val T.m) (hl : L.p < T.m * T.p) :
    T.Good (pairDiv L) := by
  have h₁ := T.mh
  have h₂ := T.ph
  have h₃ := sub_pos.mpr T.mp
  have h₄ := sub_pos.mpr hl
  have h₅ := L.pp
  have hv : 0 ≤ 1-L.p/T.p^2 := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [hl,mul_lt_mul_of_pos_right T.mp h₂]
  have ht : pairDiv L T.m ≤ pairDiv L T.p := by
    rw [pairDiv,pairDiv,div_le_div_iff₀ h₁ h₂]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_pos h₃ h₄]
  refine ⟨div_pos hm h₁,ht,_,_,pairDerivative L h₁,pairDerivative L h₂,hv,
    T.slow_bound h hc ?_ hv (sub_nonneg.mpr ht) ?_ ?_⟩
  · exact sub_le_sub_left (div_le_div_of_nonneg_left h₅.le (by positivity)
      (pow_le_pow_left₀ h₁.le T.mp.le 2)) _
  all_goals
    unfold pairDiv
    field_simp
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_nonneg h₅.le (sq_nonneg (T.p-T.m))]

end Meter

end
end SPR.N8.Tail56
