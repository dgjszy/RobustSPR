import SPR.N8.Recovery.Heights
import SPR.N8.Recovery.Finite

/-!
# Strict order of the limiting nodes

If two positive rows coalesce then the two crossed corners give
opposite inequalities on their odd readings. At zero both odd
readings are positive. In either case adjacent rows cannot coalesce.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

theorem cross_odd {j k : Fin 9} {x : ℝ}
    (hj : (u.S (u.sideE j) (u.sideH j)).eval x = 0)
    (hk : (u.S (u.sideE k) (u.sideH k)).eval x = 0)
    (hx : 0 < x) (hq : u.Q.eval x ≠ 0) :
    (u.H (u.sideH j)).eval x = (u.H (u.sideH k)).eval x := by
  have h₁ := u.S_nonneg (u.sideE j) (u.sideH k) hx.le
  have h₂ := u.S_nonneg (u.sideE k) (u.sideH j) hx.le
  simp only [u.S_eval] at hj hk h₁ h₂
  apply mul_left_cancel₀ (mul_ne_zero hx.ne' hq)
  linarith only [hj,hk,h₁,h₂]

theorem coincident {j k : Fin 9} {x : ℝ}
    (hj : Tendsto (fun n ↦ u.point n j) atTop (𝓝 x))
    (hk : Tendsto (fun n ↦ u.point n k) atTop (𝓝 x)) :
    0 ≤ u.slope j x * u.slope k x := by
  rcases (u.point_nonneg hj).eq_or_lt with ht | ht
  · subst x
    have hp := u.positive_at_zero hj
    exact (mul_pos (div_pos (u.odd_zero _) hp) (div_pos (u.odd_zero _) hp)).le
  have h := u.cross_odd (u.limit_zero hj) (u.limit_zero hk) ht (u.limit_axes hj).2.1
  rw [slope,slope,h]
  exact mul_self_nonneg _

theorem strict_nodes {x : Fin 9 → ℝ}
    (hl : ∀ j, Tendsto (fun n ↦ u.point n j) atTop (𝓝 (x j))) : StrictMono x := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have h : x i.castSucc ≤ x i.succ := le_of_tendsto_of_tendsto (hl _) (hl _)
    (Eventually.of_forall fun n ↦ u.point_mono n |>.monotone Fin.castSucc_lt_succ.le)
  refine h.lt_of_ne fun he ↦ ?_
  have hv := hl i.castSucc
  rw [he] at hv
  have hn := u.coincident hv (hl i.succ)
  have hsign := mul_pos (u.slope_sign hv) (u.slope_sign (hl i.succ))
  have heq : (-1 : ℝ)^(8-i.castSucc.val) * (-1)^(8-i.succ.val) = -1 := by
    fin_cases i <;> norm_num
  rw [mul_mul_mul_comm,heq,neg_one_mul] at hsign
  exact hn.not_gt (neg_pos.mp hsign)

end
end SPR.N8.Shift.Run
