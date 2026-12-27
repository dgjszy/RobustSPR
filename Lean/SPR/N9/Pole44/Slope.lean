import SPR.N9.Pole44.Rows

/-!
# Exact cancellation of the Laurent term by the coordinate factor
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Bridge112

namespace Rows
variable (P : Rows)

open Fourth Filter Topology

private theorem down {x : ℝ} (h : P.w < x) :
    Rate P.w (fun t => x - t) (-P.right x) := by
  rw [Positions.right,← div_neg_eq_neg_div,neg_sub]
  exact Rate.linear h.ne

private theorem up {x : ℝ} (h : x < P.w) :
    Rate P.w (fun t => t - x) (P.left x) := by
  unfold Rate Positions.left
  rw [mul_one_div,div_self (sub_pos.mpr h).ne']
  exact (hasDerivAt_id' P.w).sub_const x

def eSlope := P.left P.r + -P.right P.s + -P.right P.h + -P.right P.l +
  -P.right P.f + -P.right P.γ + -P.right P.δ + P.left P.ρ

def tSlope := 1/P.w + -P.right P.d + -P.right P.j + P.left P.c

def alpha := 1-(P.w-P.η)*(P.right P.β+P.right P.N)

theorem slopeE : Rate P.w P.E P.eSlope :=
  (((((((P.up P.rw').mul (P.down P.ws)).mul (P.down P.wh)).mul
    (P.down P.wl)).mul (P.down P.wf)).mul (P.down P.wg)).mul (P.down P.wδ)).mul
    (P.up P.rwρ)

theorem slopeT : Rate P.w P.T P.tSlope := by
  have hi : Rate P.w (fun x => x) (1/P.w) := by
    unfold Rate
    rw [mul_one_div,div_self P.wp.ne']
    exact hasDerivAt_id' _
  exact ((hi.mul (P.down P.wd)).mul (P.down P.wj)).mul (P.up P.cw)

theorem slopeH : HasDerivAt P.H (-(P.M P.w) * P.alpha) P.w := by
  have hm : Rate P.w P.M (0 + -P.right P.β + -P.right P.N) :=
    ((Rate.constant P.g).mul (P.down P.wβ)).mul (P.down P.wn)
  unfold Rate at hm
  convert! hm.mul ((hasDerivAt_id' P.w).const_sub P.η) using 1
  unfold alpha
  ring

theorem slope_identity :
    P.U * (P.tSlope - P.eSlope) = P.alpha - P.e / P.M P.w := by
  have h := P.slopeE
  have k := P.slopeT
  unfold Rate at h k
  have hm : IsLocalMin (fun t => P.E t - P.T t*(P.H t+P.D t)) P.w := by
    filter_upwards [lt_mem_nhds P.wp] with t ht
    change P.E P.w - _ ≤ _
    rw [P.thirdEq,sub_self]
    exact P.nonneg _ ht
  have he := hm.hasDerivAt_eq_zero (h.sub (k.mul (P.slopeH.add P.diff)))
  rw [P.thirdEq] at he
  have h₀ := P.Mw
  unfold U
  field_simp
  apply mul_left_cancel₀ P.Tw.ne'
  linear_combination -he

/-- The extra reciprocal of w is present on both sides.
Removing it too early would require a nonnegative derivative of D. -/
theorem slope_cost : P.U * (1 / (P.f - P.w) + 1 / (P.w - P.a)) < P.alpha + (P.w - P.η) / P.w := by
  have h₁ := P.left_lt P.ra P.aw
  have h₂ := P.left_lt (P.re.trans P.eb) P.bw
  have h₃ : P.right P.j ≤ P.right P.γ :=
    one_div_le_one_div_of_le (sub_pos.mpr P.wg) (sub_le_sub_right P.gj _)
  have h₄ : 0 < P.right P.δ := one_div_pos.mpr (sub_pos.mpr P.wδ)
  have h₅ : 0 < P.right P.l := one_div_pos.mpr (sub_pos.mpr P.wl)
  have h₆ : 0 < 1/P.w := one_div_pos.mpr P.wp
  change P.U * (P.right P.f+P.left P.a) < _
  have hs : P.right P.f+P.left P.a < P.tSlope-P.eSlope - 1/P.w := by
    unfold tSlope eSlope
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,P.wedge_of P.chord,
      (show 0 < P.left P.a from one_div_pos.mpr (sub_pos.mpr P.aw))]
  refine (mul_lt_mul_of_pos_left hs P.Upos).trans_le ?_
  rw [mul_sub,P.slope_identity]
  have hw := P.wp
  have hm := P.Mw
  unfold U Positions.H
  field_simp
  linarith only [P.ep]

end Rows
end
end SPR.N9.Pole44
