import SPR.N8.Chord44.Sheets

/-!
# One identity on the whole projective chord

Only D < 1 is needed to pull back a nonnegative test. Continuity
supplies D = 1, which is the point at infinity in the physical variable.
-/

namespace SPR.N8.Chord44.Expanded.Sheets

open Polynomial Set

noncomputable section

variable {P : Expanded} (D : P.Sheets)

/-- Normalized correction coming from the upper sheet. -/
def scale := (P.b-P.a)^4 / P.S.eval P.a

theorem identity (x y : ℝ) (h : x + y ≠ 0) :
    (x + P.T * y) ^ 2 * (x + P.X * y) ^ 2 * D.Q.atPoint x y - P.side x y =
      scale (P := P) * (x^2*y^2*D.O.atPoint x y) := by
  let t := (P.a*x+P.b*y)/(x+y)
  have he : (x+y)*t = P.a*x+P.b*y := mul_div_cancel₀ _ h
  have hh := congrArg ((x+y)^8 * ·) (P.identity t)
  dsimp only at hh
  rw [mul_add,D.lower_value he,D.upper_value he,P.width_value' h he] at hh
  apply mul_left_cancel₀ P.Sa.ne'
  rw [← mul_assoc,mul_sub,scale,mul_div_cancel₀ _ P.Sa.ne']
  simpa only [sub_eq_add_neg] using hh

/-- Signed variable D, with monic leading term. -/
def poly (z : ℝ) := D.Q.atPoint (-z) 1

theorem monic : D.Q.a = 1 := rfl

theorem poly_eq (z : ℝ) :
    D.poly z = z ^ 4 - D.Q.b * z ^ 3 + D.Q.c * z ^ 2 - D.Q.d * z + D.Q.e := by
  rw [poly,Form.atPoint,D.monic]
  ring

theorem pos_lt {z : ℝ} (hz : z < 1) : 0 ≤ D.poly z := by
  have hh : 0 < -z+1 := by linarith
  have hb : 0 < P.a*(-z)+P.b*1 := by linarith only [mul_lt_of_lt_one_right P.ap hz,P.ab]
  let t := (P.a*(-z)+P.b*1)/(-z+1)
  have he : (-z+1)*t = P.a*(-z)+P.b*1 := mul_div_cancel₀ _ hh.ne'
  have h := (Form.eval_lift D.lower.degree he).trans (Form.unit_eq D.Ja.ne' _ _)
  apply nonneg_of_mul_nonneg_right _ D.Ja
  exact h ▸ mul_nonneg (by positivity) (D.lower.ray.nonneg t (div_pos hb hh).le)

theorem pos {z : ℝ} (hz : z ≤ 1) : 0 ≤ D.poly z := by
  have hc : Continuous D.poly := by unfold poly Form.atPoint; fun_prop
  have h₁ : closure (Iio (1:ℝ)) ⊆ {x | 0 ≤ D.poly x} :=
    closure_minimal (fun _ hx ↦ D.pos_lt hx) (isClosed_le continuous_const hc)
  rw [closure_Iio] at h₁
  exact h₁ hz

theorem z_eq : (-P.Y + 1) * P.z = P.a * (-P.Y) + P.b * 1 := by
  have h := P.outside (.inr (P.bx.trans P.xz))
  unfold Layout.Y
  linarith only [h]

theorem same (hs : P.switched = false) : D.poly P.Y = 0 := by
  have h := D.lower_value (z_eq (P := P))
  have hz := P.at_z
  rw [hs] at hz
  change P.S.eval P.z = 0 at hz
  rw [hz,mul_zero] at h
  have hl := (mul_eq_zero.mp h.symm).resolve_left P.Sa.ne'
  have ht : -P.Y+P.T*1 ≠ 0 := by linarith only [P.Y1,P.oneA,P.AT]
  have hx : -P.Y+P.X*1 ≠ 0 := by linarith only [P.XK,P.KY]
  exact (mul_eq_zero.mp hl).resolve_left (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hx))

theorem switched (hs : P.switched = true) :
    (P.T - P.Y) ^ 2 * (P.Y - P.X) ^ 2 * D.poly P.Y =
      (P.B - P.Y) * (P.Y - P.toLayout.S) * (P.Y - P.H) * (P.L - P.Y) *
        ((P.A - P.Y) * P.bar (-P.Y) 1 + P.rem * P.Y^2) := by
  have h := D.upper_value (z_eq (P := P))
  have hz := P.at_z
  rw [hs] at hz
  change P.U.eval P.z = 0 at hz
  rw [hz,mul_zero] at h
  have h₁ := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 4 (sub_pos.mpr P.ab).ne')
  have he := D.identity (-P.Y) 1 (by linarith only [P.Y1])
  rw [h₁,mul_zero,sub_eq_zero] at he
  rw [show (P.T-P.Y)^2 = (-P.Y+P.T*1)^2 by ring,
    show (P.Y-P.X)^2 = (-P.Y+P.X*1)^2 by ring,poly,he,side]
  ring

end
end SPR.N8.Chord44.Expanded.Sheets
