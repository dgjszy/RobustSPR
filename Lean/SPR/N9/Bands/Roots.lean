import SPR.General.Loss.Width
import SPR.General.RadiusBound.AxisRoots

/-!
# The two quartic root families of the nonic box

The even and odd choices are independent. Each ordered list of roots
is the same for both choices of the opposite axis, hence every pair
of lists strictly interlaces.
-/

namespace SPR.N9.Bands

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound

noncomputable section

variable {K : Box 9} (hs : K.Stable)

include hs in
theorem edge_degree (odd u : Bool) : (edge K odd u).natDegree = 4 := by
  have ha := corner_mem K u u
  cases odd
  · change (evenAxis (corner K u u)).natDegree = 4
    rw [evenAxis_degree ha.1 (hs _ ha),ha.2.1]
  · change (oddAxis (corner K u u)).natDegree = 4
    rw [oddAxis_degree ha.1 (hs _ ha) (by rw [ha.2.1]; decide),ha.2.1]

include hs in
theorem edge_lead (odd u : Bool) : 0 < (edge K odd u).leadingCoeff := by
  have ha := corner_mem K u u
  rw [leadingCoeff,edge_degree hs,edge,axial_coeff]
  have hp : 0 < (corner K u u).leadingCoeff := by rw [ha.1.leadingCoeff]; exact one_pos
  exact mul_pos (by norm_num) (Hurwitz.hurwitz_coeff_pos (hs _ ha) hp _
    (by rw [ha.2.1]; cases odd <;> decide))

include hs in
theorem edge_zero (odd u : Bool) : 0 < (edge K odd u).eval 0 := by
  have ha := corner_mem K u u
  rw [← coeff_zero_eq_eval_zero,edge,axial_coeff,pow_zero,one_mul]
  have hp : 0 < (corner K u u).leadingCoeff := by rw [ha.1.leadingCoeff]; exact one_pos
  exact Hurwitz.hurwitz_coeff_pos (hs _ ha) hp _ (by rw [ha.2.1]; cases odd <;> decide)

/-- Lists attached to the physical corner with choices `u,v`. -/
def roots (u v : Bool) : AxisRoots 9 (corner K u v) :=
  let ha := corner_mem K u v
  axisRoots (by decide) ha.1 ha.2.1 (hs _ ha)

/-- A list for each endpoint, selected independently of the opposite choice. -/
def root (odd u : Bool) : Fin 4 → ℝ :=
  if odd then (roots hs u u).odd else (roots hs u u).even

theorem root_pos (odd u : Bool) (i : Fin 4) : 0 < root hs odd u i := by
  cases odd
  · exact (roots hs u u).even_pos i
  · exact (roots hs u u).odd_pos i

theorem root_order (odd u : Bool) : StrictMono (root hs odd u) := by
  cases odd
  · exact (roots hs u u).even_order
  · exact (roots hs u u).odd_order

theorem root_factor (odd u : Bool) :
    edge K odd u = C (edge K odd u).leadingCoeff * ∏ i, (X - C (root hs odd u i)) := by
  cases odd
  · exact (roots hs u u).even_factor
  · exact (roots hs u u).odd_factor

theorem root_eval (odd u : Bool) (i : Fin 4) :
    (edge K odd u).eval (root hs odd u i) = 0 := by
  have he := congrArg (eval (root hs odd u i)) (root_factor hs odd u)
  simp only [eval_C_mul,eval_prod,eval_sub,eval_X,eval_C] at he
  rw [he,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _),mul_zero]

private theorem range_roots {p : ℝ[X]} {n : ℕ} {r : Fin n → ℝ} (hp : p ≠ 0)
    (hfac : p = C p.leadingCoeff * ∏ j, (X - C (r j))) :
    Set.range r = {x | p.eval x = 0} := by
  ext x
  have hlead := leadingCoeff_ne_zero.mpr hp
  change x ∈ Set.range r ↔ p.eval x = 0
  have hf := congrArg (eval x) hfac
  simp only [eval_C_mul, eval_prod, eval_sub, eval_X, eval_C] at hf
  rw [hf, mul_eq_zero, or_iff_right hlead, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_range, sub_eq_zero, eq_comm]

private theorem root_unique (odd u : Bool) {a : ℝ[X]} {r : Fin 4 → ℝ}
    (hr : StrictMono r) (he : a = edge K odd u)
    (hf : a = C a.leadingCoeff * ∏ i, (X - C (r i))) : r = root hs odd u := by
  subst a
  have hp := leadingCoeff_ne_zero.mp (edge_lead hs odd u).ne'
  apply (hr.range_inj (root_order hs odd u)).mp
  rw [range_roots hp hf,range_roots hp (root_factor hs odd u)]

theorem roots_even (u v : Bool) : (roots hs u v).even = root hs false u :=
  root_unique hs false u (roots hs u v).even_order (corner_even _ _ _) (roots hs u v).even_factor

theorem roots_odd (u v : Bool) : (roots hs u v).odd = root hs true v :=
  root_unique hs true v (roots hs u v).odd_order (corner_odd _ _ _) (roots hs u v).odd_factor

theorem before_odd (u v : Bool) {i j : Fin 4} (h : i ≤ j) :
    root hs false u i < root hs true v j := by
  rw [← roots_even hs u v,← roots_odd hs u v]
  exact (roots hs u v).even_before_odd i j h

theorem before_even (v u : Bool) {i j : Fin 4} (h : i < j) :
    root hs true v i < root hs false u j := by
  rw [← roots_even hs u v,← roots_odd hs u v]
  exact (roots hs u v).odd_before_even i j h

theorem separate (odd u v : Bool) {i j : Fin 4} (h : i < j) :
    root hs odd u i < root hs odd v j := by
  cases odd
  · exact (before_odd hs u false (le_refl i)).trans (before_even hs false v h)
  · exact (before_even hs u false h).trans (before_odd hs false v (le_refl j))

end
end SPR.N9.Bands

