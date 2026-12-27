import SPR.N9.SecantPins.Rates

/-!
# An interior identity obtained by a single application of Rolle's theorem
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

theorem den_rate {t : ℝ} (ht : t ∈ Icc C.u C.v) : Rate t (rhs C) (g C t) := by
  have ha := (au C).trans_le ht.1
  have hb := (C.bs.trans C.su).trans_le ht.1
  have hp := ht.2.trans_lt (vp C)
  have hq := ht.2.trans_lt (vq C)
  have hα := (αu C).trans_le ht.1
  have hY := ht.2.trans_lt (vY C)
  have hO := ht.2.trans_lt (vO C)
  have h : Rate t (big C)
      (0+2*(1/(t-C.a)+1/(t-C.b)+1/(t-C.p)+1/(t-C.q))) := by
    change Rate t (fun z => (source C).big.eval z) _
    simp_rw [(source C).square]
    exact (Rate.constant _).mul ((((Rate.linear ha.ne').mul (Rate.linear hb.ne')).mul
      (Rate.linear hp.ne)).mul (Rate.linear hq.ne)).square
  have hF := ((Rate.constant (C.lead true false)).mul
    (((Rate.linear hα.ne').mul (Rate.linear hY.ne)).mul (Rate.linear hO.ne))).mul
      (Rate.constant (-1))
  unfold rhs Fbar
  convert h.mul hF using 1
  unfold g left right
  rw [← neg_sub t C.p,← neg_sub t C.q,← neg_sub t C.Y,← neg_sub t C.O]
  simp only [div_neg]
  ring

theorem crossing : ∃ t ∈ Ioo C.u C.v, f C t = g C t := by
  let F := fun t => num C t / rhs C t
  have hd (t : ℝ) (ht : t ∈ Icc C.u C.v) :
      HasDerivAt F ((num C t * f C t * rhs C t - num C t * (rhs C t * g C t)) /
        (rhs C t)^2) t :=
    HasDerivAt.div (num_rate ht) (den_rate C ht) (rhs_pos ht).ne'
  have he : F C.u = F C.v := by
    unfold F num
    rw [at_u,at_v,mul_div_cancel_right₀ _ (rhs_pos (left_mem_Icc.mpr C.uv.le)).ne',
      mul_div_cancel_right₀ _ (rhs_pos (right_mem_Icc.mpr C.uv.le)).ne']
  have hc : ContinuousOn F (Icc C.u C.v) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hr⟩ := exists_hasDerivAt_eq_zero (f := F)
    (f' := fun t => (num C t * f C t * rhs C t - num C t * (rhs C t * g C t)) /
        (rhs C t)^2) C.uv hc he (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have h := Ioo_subset_Icc_self ht
  have hp := rhs_pos h
  have hn : 0 < num C t := mul_pos (affine_pos h.2) (lhs_pos h)
  rw [div_eq_zero_iff] at hr
  refine ⟨t,ht,mul_left_cancel₀ (mul_pos hn hp).ne' ?_⟩
  linarith only [hr.resolve_right (sq_pos_of_pos hp).ne']

end
end SPR.N9.SecantPins
