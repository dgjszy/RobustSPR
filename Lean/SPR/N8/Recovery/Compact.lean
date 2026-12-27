import SPR.N8.Recovery.Rows

/-!
# Homogeneous readings along a translated sequence

These readings are continuous in both the moving parameters and
the compact coordinate. A contact escaping to infinity forces loss
of the eighth coefficient. No finite bound is assumed on the nodes.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- The two translated even sides in the limit. -/
def E (e : Bool) := even K u.α u.θ e

/-- Compactified squared frequency of the given row. -/
def compact (n : ℕ) (j : Fin 9) := u.point n j / (1 + u.point n j)

theorem compact_mem (n : ℕ) (j : Fin 9) : u.compact n j ∈ Set.Ico (0 : ℝ) 1 := by
  have h := u.point_pos n j
  unfold compact
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (lt_one_add _)⟩

theorem compact_contact (n : ℕ) (j : Fin 9) :
    let y := u.compact n j
    let s := u.s n
    compactScalarEval 4 (evenAxis s.weak) y *
      compactScalarEval 4 (evenEnd s.source (u.sideE j)) y +
    y * (1-y) * compactScalarEval 3 (oddAxis s.weak) y *
      compactScalarEval 3 (oddEnd s.source (u.sideH j)) y = 0 := by
  dsimp only [compact]
  have hx := u.point_pos n j
  have hd := natDegree_numeratorPoly_le (u.s n).witness.cert.weak
  rw [compactScalarEval_at_physical (evenAxis_degree_le hd) hx.le,
    compactScalarEval_at_physical (end_degree _ _).1 hx.le,
    compactScalarEval_at_physical (oddAxis_degree_le hd) hx.le,
    compactScalarEval_at_physical (end_degree _ _).2 hx.le]
  have hz := u.contact n j
  dsimp only at hz
  rw [show 1 - u.point n j / (1 + u.point n j) = 1 / (1 + u.point n j) by field_simp; ring]
  field_simp
  linear_combination (1 + u.point n j)^4 * hz

private theorem compact_limit {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t))
    {p : ℕ → ℝ[X]} {P : ℝ[X]} (d : ℕ)
    (hp : ∀ j, Tendsto (fun n ↦ (p n).coeff j) atTop (𝓝 (P.coeff j))) :
    Tendsto (fun n ↦ compactScalarEval d (p n) (x n)) atTop (𝓝 (compactScalarEval d P t)) := by
  unfold compactScalarEval
  exact tendsto_finsetSum _ fun j _ ↦
    ((hp j).mul (hx.pow _)).mul ((tendsto_const_nhds.sub hx).pow _)

theorem tend_E_coeff (e : Bool) (j : ℕ) :
    Tendsto (fun n ↦ (evenEnd (u.s n).source e).coeff j) atTop (𝓝 ((u.E e).coeff j)) := by
  have hh (p : ℝ[X]) : Tendsto (fun n ↦ (taylor (u.s n).c p).coeff j) atTop
      (𝓝 ((taylor u.α p).coeff j)) := by
    have hc : Continuous (fun c : ℝ ↦ (taylor c p).coeff j) := by
      simp only [taylor_coeff]
      fun_prop
    exact (hc.tendsto u.α).comp u.tend_c
  cases e
  · simp only [E,Layer.even_end,even_lower]
    exact hh _
  · simp only [E,Layer.even_end,even_upper,coeff_add,coeff_C_mul]
    exact (hh _).add (u.tend_r.mul (hh _))

theorem tend_H_coeff (v : Bool) (j : ℕ) :
    Tendsto (fun n ↦ (oddEnd (u.s n).source v).coeff j) atTop (𝓝 ((u.H v).coeff j)) := by
  have hc : Continuous (fun c : ℝ ↦ (odd K c v).coeff j) := by
    simp only [odd,taylor_coeff]
    fun_prop
  simp only [Layer.odd_end]
  exact hc.continuousAt.tendsto.comp u.tend_c

/-- The compactified equation is valid even when the two limiting
axis polynomials have smaller degree. -/
theorem compact_zero {j : Fin 9} {t : ℝ} (hx : Tendsto (fun n ↦ u.compact n j) atTop (𝓝 t)) :
    compactScalarEval 4 u.P t * compactScalarEval 4 (u.E (u.sideE j)) t +
    t * (1-t) * compactScalarEval 3 u.Q t * compactScalarEval 3 (u.H (u.sideH j)) t = 0 := by
  have hp (k : ℕ) : Tendsto (fun n ↦ (evenAxis (u.s n).weak).coeff k)
      atTop (𝓝 (u.P.coeff k)) := by
    simp only [P,coeff_evenAxis]
    exact tendsto_const_nhds.mul (u.tend_coeff _)
  have hq (k : ℕ) : Tendsto (fun n ↦ (oddAxis (u.s n).weak).coeff k)
      atTop (𝓝 (u.Q.coeff k)) := by
    simp only [Q,coeff_oddAxis]
    exact tendsto_const_nhds.mul (u.tend_coeff _)
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := ((compact_limit hx 4 hp).mul (compact_limit hx 4 (u.tend_E_coeff (u.sideE j)))).add
    (((hx.mul (h1.sub hx)).mul (compact_limit hx 3 hq)).mul
      (compact_limit hx 3 (u.tend_H_coeff (u.sideH j))))
  apply tendsto_nhds_unique h
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (u.compact_contact n j).symm)

theorem loss_of_escape {j : Fin 9} (hx : Tendsto (fun n ↦ u.compact n j) atTop (𝓝 1)) :
    u.top = 0 := by
  have h := u.compact_zero hx
  norm_num [E,even_top,P,coeff_evenAxis] at h
  exact h

end
end SPR.N8.Shift.Run
