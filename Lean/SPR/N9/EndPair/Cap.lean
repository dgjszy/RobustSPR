import SPR.N9.EndPair.Edges

/-!
# The third even root caps the true normalized odd width
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open PairBridge PairBridge.Desk RightEven

theorem Bγ : C.B < C.γ := C.BY.trans C.Yγ
theorem ηB : C.η < C.B := C.band true false true false 0 1 (by decide) (by decide)
theorem γN : C.γ < C.N := C.γp.trans C.pN
theorem NW : C.N < C.W := C.Nδ.trans (C.δO.trans C.OW)
theorem KN : C.K < C.N := C.Kγ.trans C.γN
theorem LN : C.L < C.N := C.Lw.trans (C.wj.trans (C.jp.trans C.pN))

theorem cubic_at (x : ℝ) :
    (C.H false).eval x = -C.μ * ((x-C.η)*(x-C.B)*(x-C.L)) := by
  rw [C.H_fact]
  simp only [eval_mul,eval_C,eval_sub,eval_X]

theorem cap : C.Dₒ.eval C.γ ≤ (C.γ-C.ξ)*(C.γ-C.K)*area C.P := by
  rw [C.odd_gap,RightPair.gap]
  simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X]
  have h := mul_neg_of_pos_of_neg (div_pos C.μp C.θp)
    (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr (C.ηB.trans C.Bγ)) (sub_pos.mpr C.Bγ))
      (sub_neg.mpr C.γL))
  refine (add_lt_of_neg_right _ h).le.trans_eq ?_
  change _ = (C.γ-C.ξ)*(C.γ-C.K)*((C.N-C.γ)*(C.W-C.γ))
  ring

theorem data : OddData C.P C.Dₒ C.ξ C.K (area C.P) :=
  ⟨C.coeffs true,C.size true,C.odd_top,C.ξp,(C.ξπ.trans C.πi).le,C.iK,C.Kγ,C.cap⟩

theorem floor1 : C.P.g^3 / C.P.d ≤ area C.P := by
  have hp := gp C.P
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_div_assoc,← pow_succ']
  rw [div_le_iff₀ C.P.dp]
  apply (C.data.dominates hp).trans
  apply C.cap.trans
  rw [mul_right_comm C.P.g]
  have h := mul_le_mul (sub_le_self C.γ C.ξp.le) (sub_le_sub_left C.iK.le C.γ)
    (sub_pos.mpr C.Kγ).le hp.le
  exact mul_le_mul_of_nonneg_right h (mul_pos (sub_pos.mpr C.γN)
    (sub_pos.mpr (C.γN.trans C.NW))).le

end Chart

end
end SPR.N9.EndPair
