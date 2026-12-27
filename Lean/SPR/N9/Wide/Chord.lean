import SPR.N9.Wide.Stage
import SPR.N8.Lower445.Chord

/-!
# The two distances to the third contact
-/
namespace SPR.N9.Wide
noncomputable section

open SPR.N8 SPR.N8.Bridge112

namespace Stage

variable (B : Stage)

open Fourth Filter Topology

private theorem down {x : ℝ} (h : B.P.w < x) :
    Rate B.P.w (fun t => x - t) (-B.P.right x) := by
  rw [Positions.right,← div_neg_eq_neg_div,neg_sub]
  exact Rate.linear h.ne

private theorem up {x : ℝ} (h : x < B.P.w) :
    Rate B.P.w (fun t => t - x) (B.P.left x) := by
  unfold Rate Positions.left
  rw [mul_one_div,div_self (sub_pos.mpr h).ne']
  exact (hasDerivAt_id' B.P.w).sub_const x

def eSlope := B.P.left B.P.r + -B.P.right B.P.s + -B.P.right B.P.h + -B.P.right B.P.l +
  -B.P.right B.P.f + -B.P.right B.P.γ + -B.P.right B.P.δ + B.P.left B.P.ρ

def tSlope := 1 / B.P.w + -B.P.right B.P.d + -B.P.right B.P.j + B.P.left B.P.c + -B.P.right B.z


theorem slopeE : Rate B.P.w B.P.E B.eSlope :=
  (((((((B.up B.P.rw').mul (B.down B.P.ws)).mul (B.down B.P.wh)).mul
    (B.down B.P.wl)).mul (B.down B.P.wf)).mul (B.down B.P.wg)).mul (B.down B.P.wδ)).mul
    (B.up B.P.rwρ)

theorem slopeT : Rate B.P.w B.T B.tSlope := by
  have hi : Rate B.P.w (fun x => x) (1 / B.P.w) := by
    unfold Rate
    rw [mul_one_div,div_self B.P.wp.ne']
    exact hasDerivAt_id' _
  exact (((hi.mul (B.down B.P.wd)).mul (B.down B.P.wj)).mul (B.up B.P.cw)).mul (B.down B.wz)

theorem slopeH : HasDerivAt B.P.H (-(B.P.M B.P.w) * B.allowance) B.P.w := by
  have hm : Rate B.P.w B.P.M (0 + -B.P.right B.P.β + -B.P.right B.P.N) :=
    ((Rate.constant B.P.g).mul (B.down B.P.wβ)).mul (B.down B.P.wn)
  unfold Rate at hm
  convert! hm.mul ((hasDerivAt_id' B.P.w).const_sub B.P.η) using 1
  unfold Distances.allowance
  ring


end Stage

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

namespace Distances
variable (B : Distances)

theorem step {x v : ℝ} (hx : 0 < x) (he : x * (v - B.P.s) = B.R) :
    (v - B.P.w) / (v - B.P.a) = 1 / (1 + (B.G.a - B.G.w) * rate B.G.w x) := by
  rw [B.unit_ratio hx.ne' (B.far B.w he) (B.far B.a he)]
  have ha := B.G.ap
  have hw := B.G.wp
  have hh := add_pos zero_lt_one (mul_pos (sub_pos.mpr B.G.wa) (rate_pos hw hx))
  rw [div_eq_div_iff (by positivity) hh.ne', rate]
  field_simp
  ring

theorem center (x t : ℝ) (h : B.R * x = B.P.s - t) :
    B.G.Δ * (t-B.P.τ) = B.R*(1-x*B.G.Δ) := B.first h

theorem refined (h : B.P.low B.P.a < B.P.low B.P.w) : span B.G < B.G.m0 := by
  have hh := Lower445.attenuation B.P (B.P.head.trans B.P.ra) B.P.aw
    (B.P.wf.trans B.P.fi) (show 1 * B.P.low B.P.a < B.P.low B.P.w from (one_mul _).trans_lt h)
  rw [B.step B.G.dp B.d,B.step B.G.yp B.y,one_mul] at hh
  have ha := sub_pos.mpr B.G.wa
  have hd := add_pos zero_lt_one (mul_pos ha (rate_pos B.G.wp B.G.dp))
  have hy := add_pos zero_lt_one (mul_pos ha (rate_pos B.G.wp B.G.yp))
  rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hy,mul_one,mul_one,lt_div_iff₀ hd] at hh
  have ht : 0 < 1 - B.G.a*B.G.Δ :=
    sub_pos.mpr ((mul_lt_of_lt_one_right B.G.ap B.G.D1).trans B.G.a1)
  have h₁ := mul_lt_mul_of_pos_left hh B.G.Δp
  simp only [← mul_assoc,B.center _ _ B.a,B.center _ _ B.w] at h₁
  rw [Geometry.m0,lt_div_iff₀ ht]
  apply lt_of_mul_lt_mul_left _ (mul_pos B.rp ha).le
  unfold span
  linarith only [h₁]

end Distances

end
end SPR.N9.Wide
