import SPR.N9.Seven.Chord
import SPR.N9.Seven.Rates

/-!
# The fourth even distance absorbs the extra odd derivative
-/

namespace SPR.N9.Seven

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Bridge112

namespace Stage

variable (B : Stage)

open Fourth Filter Topology

variable (A : B.Source)
include A

theorem slope_identity :
    B.U A * (B.tSlope - B.eSlope) =
    B.allowance - (A.e - B.P.H B.P.w) / (B.P.M B.P.w * (B.o - B.P.w)) := by
  have h := B.slopeE
  have k := B.slopeT
  unfold Rate at h k
  have hm : IsLocalMin (fun t => B.P.E t - B.T t * (B.H t + A.D t)) B.P.w := by
    filter_upwards [lt_mem_nhds B.P.wp] with t ht
    change B.P.E B.P.w - _ ≤ _
    rw [A.thirdEq,sub_self]
    exact A.nonneg _ ht
  have hh : HasDerivAt B.H
      (-(B.P.M B.P.w) * B.allowance * (B.o - B.P.w) - B.P.H B.P.w) B.P.w := by
    simpa only [H,mul_neg_one,← sub_eq_add_neg] using!
      B.slopeH.mul ((hasDerivAt_id' B.P.w).const_sub B.o)
  have he := hm.hasDerivAt_eq_zero (h.sub (k.mul (hh.add A.diff)))
  rw [A.thirdEq] at he
  have h₀ := B.P.Mw
  have h₁ := sub_pos.mpr B.wo
  unfold U
  field_simp
  apply mul_left_cancel₀ B.Tw.ne'
  linear_combination -he

theorem slope_cost :
    B.U A * (1 / (B.P.f - B.P.w) + 1 / (B.P.w - B.P.a)) < B.allowance := by
  have h₁ := B.P.left_lt B.P.ra B.P.aw
  have h₂ := B.P.left_lt (B.P.re.trans B.P.eb) B.P.bw
  have h₃ : B.P.right B.P.j ≤ B.P.right B.P.γ :=
    one_div_le_one_div_of_le (sub_pos.mpr B.P.wg) (sub_le_sub_right B.P.gj _)
  have h₄ := B.P.right_lt B.P.wδ B.dz
  have h₅ : 0 < B.P.right B.P.l := one_div_pos.mpr (sub_pos.mpr B.P.wl)
  have h₆ : 0 < 1 / B.P.w := one_div_pos.mpr B.P.wp
  change B.U A * (B.P.right B.P.f + B.P.left B.P.a) < _
  have hs : B.P.right B.P.f + B.P.left B.P.a < B.tSlope - B.eSlope := by
    unfold tSlope eSlope
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,B.P.wedge_of (B.chord A),
      (show 0 < B.P.left B.P.a from one_div_pos.mpr (sub_pos.mpr B.P.aw))]
  refine (mul_lt_mul_of_pos_left hs (B.Upos A)).trans_le ?_
  rw [B.slope_identity A]
  have ht : B.P.H B.P.w < 0 := mul_neg_of_pos_of_neg B.P.Mw (sub_neg.mpr B.P.ew)
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (ht.le.trans A.ep))
    (mul_pos B.P.Mw (sub_pos.mpr B.wo)).le)

theorem early : Early B.G :=
  B.toDistances.early (B.chord A) ((B.toll A).trans (B.slope_cost A))

end Stage

end
end SPR.N9.Seven

