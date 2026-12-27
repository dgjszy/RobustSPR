import SPR.N9.Seven.Stage

/-!
# Logarithmic derivatives at the actual upper contact
-/

namespace SPR.N9.Seven

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Bridge112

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

end
end SPR.N9.Seven

