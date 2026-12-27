import SPR.N9.Beam.DriftLine

/-!
# Dividing the same spectrum by the four marked squares
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


open Polynomial Ratio SPR.General.RadiusBound

theorem four :
    ∃ k d : ℝ, 0 ≤ k ∧ 0 ≤ d ∧
      ∀ t, P.L.P.eval t = (k * t + d) *
        ((t - P.L.a) * (t - P.b) * (t - P.w) * (t - P.y)) ^ 2 := by
  have hr := quartet P.ab (P.bh.trans P.hw) P.wy
  have hp (i : Fin 4) : 0 < ![P.L.a,P.b,P.w,P.y] i :=
    P.L.ap.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : P.L.P.eval (![P.L.a,P.b,P.w,P.y] i) = 0 := by
    fin_cases i
    · exact P.L.first.zero true false (by decide) (by decide)
    · exact P.next.zero true false (by decide) (by decide)
    · exact P.early.zero true false (by decide) (by decide)
    exact P.late.zero true false (by decide) (by decide)
  obtain ⟨p,he,hs⟩ := Sheet.divide (m := 1) (P.L.ok.sheet true false) hr.injective hp hz
  refine ⟨p.coeff 1,p.coeff 0,hs.affine 1,hs.affine 0,fun t => ?_⟩
  rw [he,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_four]
  have ht : p.eval t = p.coeff 1 * t + p.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hs.degree]
    simp only [eval_add,eval_mul,eval_C,eval_X]
  rw [ht,mul_comm]
  rfl

theorem vw : P.L.v < P.w := P.L.vh.trans P.hw
theorem vy : P.L.v < P.y := P.vw.trans P.wy
theorem vj : P.L.v < P.L.j := P.vy.trans P.yj
theorem vl : P.L.v < P.L.l := P.vj.trans P.L.jl
theorem vz : P.L.v < P.L.z := P.vl.trans P.L.lz

theorem affine {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d) (hf : 0 < k * P.L.v + d) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ P.e ∧
      Jet P.drift 1 (fun t => k * t + d) (1 + τ * P.z) τ := by
  let τ := P.e * d / (k * P.L.v + d)
  have he : τ * (k * P.L.v + d) = P.e * d := div_mul_cancel₀ _ hf.ne'
  refine ⟨τ,div_nonneg (mul_nonneg P.ep.le hd) hf.le,(div_le_iff₀ hf).mpr ?_,?_,?_⟩
  · linarith only [mul_nonneg P.ep.le (mul_nonneg hk P.L.vp.le)]
  · change P.drift.m ^ 1 * (k * P.L.u + d) = (k * P.L.v + d) * (1 + τ * P.z)
    rw [pow_one,mul_add,mul_left_comm,P.pay,P.shift]
    linarith only [congrArg (fun x => x * P.z) he]
  change SPR.N8.Fourth.Rate P.L.v _ ((τ + (1 : ℕ) * -P.e) / -(P.L.v * P.e))
  unfold SPR.N8.Fourth.Rate
  simp only [Nat.cast_one,one_mul]
  rw [← mul_div_assoc,show (k * P.L.v + d) * (τ + -P.e) / -(P.L.v * P.e) = k by
    rw [div_eq_iff (neg_ne_zero.mpr (mul_pos P.L.vp P.ep).ne')]
    linarith only [he]]
  simpa using ((hasDerivAt_id' P.L.v).const_mul k).add_const d

end View

end
end SPR.N9.Beam

