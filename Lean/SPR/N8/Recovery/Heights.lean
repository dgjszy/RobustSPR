import SPR.N8.Recovery.Tangent
import SPR.N8.Recovery.Active

/-!
# Physical limiting heights and their strict signs

Read the height from the odd endpoint. Both factors in this quotient
are nonzero, including at zero. Thus the original strict alternating
signs survive. The proof works one row at a time.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Height of an actual limiting row in the ordinary physical coordinate. -/
def slope (j : Fin 9) (x : ℝ) := (u.H (u.sideH j)).eval x / u.P.eval x

theorem tend_E {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) (e : Bool) :
    Tendsto (fun n ↦ (evenEnd (u.s n).source e).eval (x n)) atTop (𝓝 ((u.E e).eval t)) := by
  cases e
  · exact u.tend_lower hx
  · exact u.tend_upper hx

variable {j : Fin 9} {x : ℝ} (hx : Tendsto (fun n ↦ u.point n j) atTop (𝓝 x))

include hx

theorem point_nonneg : 0 ≤ x :=
  ge_of_tendsto hx (Eventually.of_forall fun n ↦ (u.point_pos n j).le)

theorem limit_zero : (u.S (u.sideE j) (u.sideH j)).eval x = 0 := by
  rw [u.S_eval]
  have h := ((u.tend_even hx).mul (u.tend_E hx (u.sideE j))).add
    ((hx.mul (u.tend_odd hx)).mul (u.tend_end hx (u.sideH j)))
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ (u.contact n j).symm))

theorem limit_axes :
    u.P.eval x ≠ 0 ∧ u.Q.eval x ≠ 0 ∧ (u.H (u.sideH j)).eval x ≠ 0 := by
  rcases (u.point_nonneg hx).eq_or_lt with he | ht
  · subst x
    exact ⟨(u.positive_at_zero hx).ne',u.Q_zero.ne',(u.odd_zero _).ne'⟩
  have hz := u.limit_zero hx
  exact ⟨u.contact_P_ne ht hz,u.contact_Q_ne ht hz,u.contact_H_ne ht hz⟩

theorem limit_readings :
    (u.E (u.sideE j)).eval x = -x * u.Q.eval x * u.slope j x ∧
    (u.H (u.sideH j)).eval x = u.P.eval x * u.slope j x := by
  have hn := (u.limit_axes hx).1
  have hh : (u.H (u.sideH j)).eval x = u.P.eval x * u.slope j x :=
    (mul_div_cancel₀ _ hn).symm
  have hz := u.limit_zero hx
  rw [u.S_eval,hh] at hz
  refine ⟨mul_left_cancel₀ hn ?_,hh⟩
  linear_combination hz

theorem tend_height :
    Tendsto (fun n ↦ u.height n j) atTop (𝓝 (u.slope j x)) := by
  have hn := (u.limit_axes hx).1
  have he := u.tend_even hx
  apply ((u.tend_end hx (u.sideH j)).div he hn).congr'
  filter_upwards [he.eventually_ne hn] with n h
  change (oddEnd (u.s n).source (u.sideH j)).eval (u.point n j) /
    (evenAxis (u.s n).weak).eval (u.point n j) = u.height n j
  rw [(u.readings n j).2,mul_div_cancel_left₀ _ h]

/-- Height alternation is strict even for the first limiting contact. -/
theorem slope_sign : 0 < (-1 : ℝ)^(8-j.val) * u.slope j x := by
  obtain ⟨hn,_,hh⟩ := u.limit_axes hx
  refine lt_of_le_of_ne ?_ (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (div_ne_zero hh hn)).symm
  exact ge_of_tendsto (tendsto_const_nhds.mul (u.tend_height hx))
    (Eventually.of_forall fun n ↦ (u.height_sign n j).le)

end
end SPR.N8.Shift.Run
