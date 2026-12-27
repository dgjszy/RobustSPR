import SPR.N8.Recovery.Escape
import SPR.N8.Recovery.Tangent

/-!
# Recovering the second equation at infinity

Separate the top term of the compactified even reference. It has
positive coefficient on each strict layer. The other terms give a
nonpositive divided limit at an escaping contact, and the limiting
spectrum gives the reverse inequality.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

private theorem split_top (P : ℝ[X]) (y : ℝ) :
    compactScalarEval 4 P y = (1-y)*compactScalarEval 3 P y + P.coeff 4 * y^4 := by
  norm_num [compactScalarEval,Finset.sum_range_succ]
  ring

theorem live_top (i : ℕ) : 0 < (evenAxis (u.s i).weak).coeff 4 := by
  have hd : (u.s i).weak.natDegree = 8 :=
    (natDegree_numeratorPoly_le _).antisymm (le_natDegree_of_ne_zero (u.live i).regular.2)
  have hg : 0 < (u.s i).weak.coeff 8 := by
    rw [← hd,coeff_natDegree]
    exact (weakReference_properties (u.s i).witness.stable (u.s i).witness.cert).2.2.1
  norm_num [coeff_evenAxis]
  exact hg

theorem low_top (h : u.top = 0) : u.P.natDegree ≤ 3 := by
  have hd : u.P.natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
  have hz : u.P.coeff 4 = 0 := by
    rw [P,coeff_evenAxis]
    exact mul_eq_zero_of_right _ h
  by_contra! hh
  have hn : u.P ≠ 0 := fun he ↦ by simp [he] at hh
  have he : u.P.natDegree = 4 := by omega
  rw [← he,coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr hn) hz

/-- The physical degree-seven comparison at the dropped top. -/
def tailValue (v : Bool) := u.P.coeff 3 + u.Q.coeff 3 * (u.H v).coeff 3

theorem tail_nonneg (h : u.top = 0) (v : Bool) : 0 ≤ u.tailValue v := by
  let f (y : ℝ) := compactScalarEval 3 u.P y * compactScalarEval 4 u.A y +
    y * compactScalarEval 3 u.Q y * compactScalarEval 3 (u.H v) y
  have hc : Continuous f := by
    unfold f compactScalarEval
    fun_prop
  have ha : u.A.coeff 4 = 1 := even_top _ _ _ _
  have he : f 1 = u.tailValue v := by simp [f,ha,tailValue]
  rw [← he]
  apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Iio 1) (x := 1))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with y hy hy'
  obtain ⟨w,rfl⟩ := finite_compactification_surj (show 0 < y from hy').le hy
  have ht := sq_nonneg w
  have hh : f (w^2/(1+w^2)) =
      (u.P.eval (w^2)*u.A.eval (w^2) + w^2*u.Q.eval (w^2)*(u.H v).eval (w^2)) /
        (1+w^2)^7 := by
    unfold f
    rw [compactScalarEval_at_physical (u.low_top h) ht,
      compactScalarEval_at_physical (show u.A.natDegree ≤ 4 from even_degree _ _ _ _) ht,
      compactScalarEval_at_physical (show u.Q.natDegree ≤ 3 from
        oddAxis_degree_le (natDegree_numeratorPoly_le _)) ht,
      compactScalarEval_at_physical (show (u.H v).natDegree ≤ 3 from odd_degree _ _ _) ht]
    field_simp
  rw [hh]
  exact div_nonneg (u.corner_nonneg v ht).1 (by positivity)

private theorem strip {P : ℝ[X]} {y f q h : ℝ}
    (hy : y < 1) (hp : 0 < P.coeff 4) (hf : 0 ≤ f)
    (hz : compactScalarEval 4 P y * f + y * (1 - y) * q * h = 0) :
    compactScalarEval 3 P y * f + y * q * h ≤ 0 := by
  rw [split_top] at hz
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hy)
  linarith only [hz,mul_nonneg (mul_nonneg hp.le (show 0 ≤ y^4 by positivity)) hf]

/-- A lost top is accompanied by equality of the next coefficient,
not just an automatic homogeneous zero at infinity. -/
theorem escape_eq (hy : Tendsto (fun n ↦ u.compact n 8) atTop (𝓝 1)) :
    u.top = 0 ∧ u.tailValue (u.sideH 8) = 0 := by
  have hp (k : ℕ) : Tendsto (fun n ↦ (evenAxis (u.s n).weak).coeff k)
      atTop (𝓝 (u.P.coeff k)) := by
    simp only [P,coeff_evenAxis]
    exact tendsto_const_nhds.mul (u.tend_coeff _)
  have hq (k : ℕ) : Tendsto (fun n ↦ (oddAxis (u.s n).weak).coeff k)
      atTop (𝓝 (u.Q.coeff k)) := by
    simp only [Q,coeff_oddAxis]
    exact tendsto_const_nhds.mul (u.tend_coeff _)
  have h := u.loss_of_escape hy
  refine ⟨h,le_antisymm ?_ (u.tail_nonneg h _)⟩
  have he := at_top hy 4 (u.tend_E_coeff (u.sideE 8))
  have ht := ((at_top hy 3 hp).mul he).add
    ((hy.mul (at_top hy 3 hq)).mul (at_top hy 3 (u.tend_H_coeff (u.sideH 8))))
  rw [show (u.E (u.sideE 8)).coeff 4 = 1 from even_top _ _ _ _,mul_one,one_mul] at ht
  apply le_of_tendsto ht
  have hh : 0 < (u.E (u.sideE 8)).coeff 4 := by rw [E,even_top]; exact one_pos
  filter_upwards [he.eventually (lt_mem_nhds hh)] with n hn
  exact strip (u.compact_mem n 8).2 (u.live_top n) (le_of_lt hn) (u.compact_contact n 8)

end
end SPR.N8.Shift.Run
