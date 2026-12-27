import SPR.N8.Packet.Factors
import SPR.N8.Recovery.Uniqueness

/-!
# The common cubic widths and the limiting minimizing signs

The four products are linked by the same two polynomials from the
unshifted box. Their ordinary coefficients are nonnegative, and
their values are positive even at the new origin. Each finite row
retains the two strict signs, including any first row at zero.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Translated and contracted even width. -/
def ΔE := u.F - u.A

/-- Translated odd width. -/
def ΔH := u.H true - u.H false

theorem even_equation : u.ΔE = C u.θ * taylor u.α (evenWidth K) := by
  rw [ΔE,F,A,even_upper,even_lower,add_sub_cancel_left]

theorem odd_equation : u.ΔH = taylor u.α (oddWidth K) := by
  rw [ΔH,H,H,odd,odd,← map_sub,oddEnd_gap]

/-- The exact common widths, allowing any subset of zero ordinary coefficients. -/
theorem widths : u.ΔE.natDegree ≤ 3 ∧ u.ΔH.natDegree ≤ 3 ∧
    (∀ j, 0 ≤ u.ΔE.coeff j ∧ 0 ≤ u.ΔH.coeff j) ∧
    ∀ x, 0 ≤ x → 0 < u.ΔE.eval x ∧ 0 < u.ΔH.eval x := by
  have hp := (firstEven_pos u.base.stable).le
  refine ⟨?_,?_,fun j ↦ ?_,fun x hx ↦ ?_⟩
  · rw [u.even_equation]
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_taylor]; exact evenWidth_degree K)
  · rw [u.odd_equation,natDegree_taylor]
    exact oddWidth_degree K
  · rw [u.even_equation,u.odd_equation,coeff_C_mul]
    exact ⟨mul_nonneg u.retained.1.le (taylor_nonneg hp (fun i ↦ (width_coeff_nonneg K i).1) _),
      taylor_nonneg hp (fun i ↦ (width_coeff_nonneg K i).2) _⟩
  · rw [ΔE,ΔH,eval_sub,eval_sub]
    exact ⟨sub_pos.mpr (u.even_gap_pos hx),sub_pos.mpr (u.odd_gap_pos hx)⟩

theorem even_difference (v : Bool) : u.S true v - u.S false v = u.P * u.ΔE := by
  change u.P * u.F + X * u.Q * u.H v - (u.P * u.A + X * u.Q * u.H v) = _
  rw [ΔE]
  ring

theorem odd_difference (e : Bool) : u.S e true - u.S e false = X * u.Q * u.ΔH := by
  unfold S ΔH
  ring

private theorem retain_sign {f : ℕ → ℝ} {x : ℝ} {e : Bool}
    (hf : Tendsto f atTop (nhds x)) (hn : x ≠ 0) (hs : ∀ n, e = true ↔ f n < 0) :
    if e then x < 0 else 0 < x := by
  split
  · next h => exact lt_of_le_of_ne (le_of_tendsto hf
      (Eventually.of_forall fun n ↦ ((hs n).mp h).le)) hn
  · next h => exact lt_of_le_of_ne (ge_of_tendsto hf
      (Eventually.of_forall fun n ↦ le_of_not_gt (fun hh ↦ h ((hs n).mpr hh)))) hn.symm

theorem finite_signs {j : Fin 9} {x : ℝ}
    (h : Tendsto (fun n ↦ u.point n j) atTop (nhds x)) :
    (if u.sideE j then u.P.eval x < 0 else 0 < u.P.eval x) ∧
    (if u.sideH j then u.Q.eval x < 0 else 0 < u.Q.eval x) := by
  obtain ⟨hp,hq,_⟩ := u.limit_axes h
  exact ⟨retain_sign (u.tend_even h) hp (fun n ↦ (u.sides n j).1),
    retain_sign (u.tend_odd h) hq (fun n ↦ (u.sides n j).2)⟩

end
end SPR.N8.Shift.Run
