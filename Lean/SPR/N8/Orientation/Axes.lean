import SPR.N8.Boundary.Layer
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The two orientations of one actual octic witness

In the reciprocal orientation even axes are reflected at degree four,
odd axes are reflected at degree three and negated. This exchanges the
odd endpoints. We keep every leading coefficient of the reversed even
endpoints, without converting the rows into a new monic box.
-/

namespace SPR.N8.View

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Read a physical squared frequency in one of the two directions. -/
def coord (d : Bool) (x : ℝ) : ℝ := if d then x⁻¹ else x

theorem coord_pos (d : Bool) {t : ℝ} (ht : 0 < t) : 0 < coord d t := by
  cases d <;> simp [coord,ht]

theorem coord_coord (d : Bool) (t : ℝ) : coord d (coord d t) = t := by
  cases d <;> simp [coord]

/-- The upper and lower odd ends exchange roles exactly once. -/
def swap (d o : Bool) : Bool := d != o

/-- Even reflection, always at the full ambient degree. -/
def ev (d : Bool) (P : ℝ[X]) : ℝ[X] := if d then P.reflect 4 else P

/-- Odd reflection includes the imaginary-axis sign. -/
def od (d : Bool) (P : ℝ[X]) : ℝ[X] := if d then -(P.reflect 3) else P

/-- Actual even denominator endpoint in this orientation. -/
def E (K : Box 8) (d e : Bool) := ev d (evenEnd K e)

/-- Actual odd denominator endpoint in this orientation. -/
def H (K : Box 8) (d o : Bool) := od d (oddEnd K (swap d o))

/-- Actual odd width, with no extra factor at the origin. -/
def D (K : Box 8) (d : Bool) : ℝ[X] :=
  if d then (oddWidth K).reflect 3 else oddWidth K

/-- Physical spectrum for one corner in one orientation. -/
def spectrum (K : Box 8) (b : ℝ[X]) (d e o : Bool) : ℝ[X] :=
  ev d (evenAxis b) * E K d e + X * od d (oddAxis b) * H K d o

theorem reflected {p : ℝ[X]} {k : ℕ} (hd : p.natDegree ≤ k)
    {x : ℝ} (hx : 0 < x) : (p.reflect k).eval x⁻¹ = x⁻¹ ^ k * p.eval x := by
  letI : Invertible x := invertibleOfNonzero hx.ne'
  have he : (p.reflect k).eval x⁻¹ * x ^ k = p.eval x := by
    simpa only [invOf_eq_inv, eval₂_id] using eval₂_reflect_mul_pow (RingHom.id ℝ) x k p hd
  rw [← he, ← mul_assoc, mul_comm _ ((p.reflect k).eval x⁻¹), mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hx.ne', one_pow, mul_one]

theorem ev_degree (d : Bool) {p : ℝ[X]} (hp : p.natDegree ≤ 4) : (ev d p).natDegree ≤ 4 := by
  cases d
  · exact hp
  · exact natDegree_reflect_le.trans (max_le le_rfl hp)

theorem od_degree (d : Bool) {p : ℝ[X]} (hp : p.natDegree ≤ 3) : (od d p).natDegree ≤ 3 := by
  cases d
  · exact hp
  · simp only [od, ↓reduceIte, natDegree_neg]
    exact natDegree_reflect_le.trans (max_le le_rfl hp)

theorem od_eval (d : Bool) {p : ℝ[X]} (hp : p.natDegree ≤ 3) {x : ℝ} (hx : 0 < x) :
    (od d p).eval (coord d x) = if d then -(x⁻¹^3 * p.eval x) else p.eval x := by
  cases d
  · rfl
  · simp [od,coord,reflected hp hx]

variable (K : Box 8) (d : Bool)

theorem H_degree (o : Bool) : (H K d o).natDegree ≤ 3 :=
  od_degree d (end_degree K _).2

theorem H_top (hs : K.Stable) (o : Bool) : (H K d o).coeff 3 < 0 := by
  cases d
  · exact oddEnd_top hs _
  · simp only [H,od,↓reduceIte,coeff_neg,coeff_reflect,show revAt 3 3 = 0 by rfl,
      coeff_zero_eq_eval_zero,neg_lt_zero]
    exact oddEnd_at_zero_pos hs _

theorem D_degree : (D K d).natDegree ≤ 3 := by
  cases d
  · exact oddWidth_degree K
  · exact natDegree_reflect_le.trans (max_le le_rfl (oddWidth_degree K))

theorem D_nonneg (j : ℕ) : 0 ≤ (D K d).coeff j := by
  cases d
  · exact (width_coeff_nonneg K _).2
  · simp only [D, ↓reduceIte, coeff_reflect]
    exact (width_coeff_nonneg K _).2

theorem gap : H K d true - H K d false = D K d := by
  cases d
  · exact oddEnd_gap K
  · change -((oddEnd K false).reflect 3) - -((oddEnd K true).reflect 3) =
      (oddWidth K).reflect 3
    rw [← oddEnd_gap, reflect_sub]
    ring

theorem eval_gap (t : ℝ) : (H K d true).eval t - (H K d false).eval t = (D K d).eval t :=
  (eval_sub ..).symm.trans (congrArg (Polynomial.eval t) (gap K d))

theorem spectrum_gap (b : ℝ[X]) (e : Bool) (t : ℝ) :
    (spectrum K b d e true).eval t = (spectrum K b d e false).eval t +
      t * (od d (oddAxis b)).eval t * (D K d).eval t := by
  simp only [spectrum,eval_add,eval_mul,eval_X, ← eval_gap]
  ring

end
end SPR.N8.View
