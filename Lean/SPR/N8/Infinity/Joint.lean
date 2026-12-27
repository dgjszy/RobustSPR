import SPR.N8.Infinity.Sheets

/-!
# The two physical infinity words give the same eight selected zeros

The four spectra indexed by (j,i) have the following contact groups in
the common order a,b,c,d,e,f,s,z. The lower pair has a,f,s and b,c.
The upper pair has e and d,z. All four spectra are nonnegative even at
the new origin and the two widths retain their original coefficients.
-/

namespace SPR.N8.Infinity

open Polynomial Filter SPR.General View
open scoped Topology

noncomputable section

/-- Selector of the first axis in common physical order. -/
def first : Fin 8 → Bool := ![false,true,true,true,false,false,false,true]

/-- Selector of the second axis in common physical order. -/
def second : Fin 8 → Bool := ![false,false,false,true,true,false,false,true]

/-- Selection of orientation from the two allowed cuts. -/
def turnGrid (p : ℕ) : Bool := p == 1

theorem incidence (p q : ℕ) (h : (p, q) ∈ infinityCuts) (r : Fin 8) :
    let d := turnGrid p
    let u := PhaseChart.infinity.cell p q (idx d r)
    quadrantEvenNegative u = (if d then !second r else first r) ∧
    quadrantOddNegative u = (if d then !first r else second r) := by
  simp only [infinityCuts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> fin_cases r <;> decide

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ} (S : FiniteSystem K b .infinity p q)

/-- Actual ordered positions, with no implied convergence. -/
def point (r : Fin 8) : ℝ :=
  coord (turnGrid p) (S.rows.x (idx (m := 8) (turnGrid p) r))

theorem point_pos (r : Fin 8) : 0 < point S r := coord_pos _ (S.rows.pos _)

theorem ordered : StrictMono (point S) :=
  oriented_strict (m := 8) S.rows.x S.rows.pos S.rows.ordered _

include S

theorem seven : b.natDegree = 7 := by
  have h : b.natDegree + 1 = 8 := S.degree
  omega

theorem allowed : (p, q) ∈ infinityCuts := by
  rcases S.residual with ⟨h,_⟩ | ⟨_,_,h⟩ | ⟨h,_⟩
  · contradiction
  · exact h
  · contradiction

/-- All eight contacts retain at least double multiplicity. -/
theorem zero (r : Fin 8) :
    (sheet K b (turnGrid p) (first r) (second r)).eval (point S r) = 0 := by
  let d := turnGrid p
  let e := if d then !second r else first r
  let o := if d then !first r else second r
  have h := S.vanishes e o (i := idx d r)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,incidence p q (allowed S) r⟩)
  unfold point
  dsimp only [e,o,d] at h
  cases hd : turnGrid p
  · rw [direct]
    simp only [hd,Bool.false_eq_true,↓reduceIte] at h
    exact h
  · simp only [hd,↓reduceIte] at h
    change (sheet K b true _ _).eval (S.rows.x (idx true r))⁻¹ = 0
    rw [reversed K (seven S) _ _ (S.rows.pos _),h,mul_zero]

private theorem positive_ray (d j i : Bool) {x : ℝ} (hx : 0 < x) :
    0 ≤ (sheet K b d j i).eval x := by
  cases d
  · rw [direct]
    exact (S.spectra j i).nonneg _ hx.le
  · have h := reversed K (seven S) j i (inv_pos.mpr hx)
    rw [inv_inv] at h
    rw [h]
    exact mul_nonneg (pow_nonneg hx.le _) ((S.spectra _ _).nonneg _ (inv_pos.mpr hx).le)

/-- The whole closed ray is covered even if the coefficient of degree seven vanishes. -/
theorem nonneg (d j i : Bool) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (sheet K b d j i).eval x := by
  apply ge_of_tendsto
    ((sheet K b d j i).continuous.continuousWithinAt (s := Set.Ioi x) (x := x)).tendsto
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact positive_ray S d j i (hx.trans_lt hy)

theorem contact_square (r : Fin 8) :
    (X-C (point S r))^2 ∣ sheet K b (turnGrid p) (first r) (second r) :=
  sq_dvd_of_nonnegative_contact (point_pos S r) (nonneg S _ _ _) (zero S r)

end
end SPR.N8.Infinity
