import SPR.N9.Delayed.Scale

/-!
# A derivative at the true odd zero separates the last root
-/
namespace SPR.N9.Delayed
noncomputable section

open SecPair PairWidth Polynomial

theorem early_peak {D : ℝ[X]} (hd : PositiveCoeffs D)
    {s ω η ξ k n K N : ℝ} (hs : 0 < s) (hp : 0 < ω) (hω : ω < η)
    (hη : η < ξ) (hk : ξ < k) (hn : k < n) (hK : ξ < K) (hN : K < N)
    (e : ∀ x, D.eval x = cubic 0 ξ K x*(N-x) + s*cubic ω η k x*(x-n)) :
    ξ-η < n-ξ := by
  have hξ := hp.trans (hω.trans hη)
  have he : D = X*(X-C ξ)*(X-C K)*(C N-X) +
      C s*((X-C ω)*(X-C η)*(X-C k))*(X-C n) := by
    apply Polynomial.funext
    intro t
    simp only [e,cubic,sub_zero,eval_add,eval_mul,eval_sub,eval_C,eval_X]
  have hz : 0 ≤ (derivative D).eval ξ := by
    apply PositiveCoeffs.eval _ hξ.le
    intro j
    rw [coeff_derivative]
    exact mul_nonneg (hd _) (by positivity)
  rw [he] at hz
  simp only [derivative_add,derivative_mul,derivative_sub,derivative_C,derivative_X,
    eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_one,eval_zero,sub_self,
    sub_zero,mul_zero,zero_mul,zero_add,add_zero,one_mul,mul_one] at hz
  by_contra! h
  have h₁ := mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (sub_pos.mpr (hω.trans hη)) (sub_pos.mpr hk)).le (sub_nonpos.mpr h)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos
    (mul_pos (sub_pos.mpr hη) (sub_pos.mpr (hk.trans hn))).le
    (show k-ξ-(ξ-ω) ≤ 0 by linarith only [h,hω,hn])
  linarith only [hz,mul_nonpos_of_nonneg_of_nonpos hs.le (add_nonpos h₁ h₂),
    mul_pos (mul_pos hξ (sub_pos.mpr hK)) (sub_pos.mpr (hK.trans hN))]

namespace Chart
variable (C : Chart)

theorem wK : C.w < C.K := C.wξ.trans (C.ξπ.trans C.πK)
theorem bw : C.b < C.w := C.bc.trans C.cw
theorem distance : C.ξ-C.b < C.p-C.ξ := by
  have h := early_peak (C.normal false).coeff
    (div_pos (C.lead_pos false true) (C.focus_pos false)) C.origin
    (C.ωα.trans (C.αz.trans (C.zr.trans (C.ra.trans (C.aρ.trans C.ρη))))) C.ηξ
    ((C.ξπ.trans C.πK).trans (C.Kv.trans (C.vd.trans (C.dx.trans C.xk))))
    (C.kh.trans C.hn) (C.ξπ.trans C.πK) (C.Kp.trans C.pN) C.oddEval
  exact (sub_lt_sub_left C.ηb _).trans (h.trans
    (sub_lt_sub_right (C.ny.trans (C.yj.trans C.jp)) _))

end Chart

end
end SPR.N9.Delayed
