import SPR.N8.Chord44.Forms

/-!
# The transformed double contacts

Take two squares from each spectrum. The ones at the endpoints a,b
become a factor x² y², so neither can affect the first-order terms
at the two ends of the chord.
-/

namespace SPR.N8.Chord44

open Polynomial

noncomputable section

namespace Expanded

variable (P : Expanded)

/-- Two specified squares removed from each physical spectrum. -/
structure Sheets (P : Expanded) where
  J : ℝ[X]
  V : ℝ[X]
  lower : Head.Split P.S J P.τ P.x
  upper : Head.Split P.U V P.a P.b

theorem sheets : Nonempty P.Sheets := by
  obtain ⟨J,h⟩ := Head.extract P.weak P.deg P.tp
    (P.head.trans (P.ra.trans (P.ab.trans P.bx))) P.at_τ P.at_x
  obtain ⟨V,g⟩ := Head.extract P.other P.deg' P.ap P.ab P.at_a P.at_b
  exact ⟨⟨J,V,h,g⟩⟩

namespace Sheets

variable {P} (D : P.Sheets)

theorem Ja : 0 < D.J.eval P.a := by
  have h := P.Sa
  rw [D.lower.factor] at h
  exact pos_of_mul_pos_left (pos_of_mul_pos_left h (sq_nonneg _)) (sq_nonneg _)

/-- The normalized lower residual. -/
def Q := (Form.lift D.J P.a P.b).unit

/-- The upper residual prior to normalization. -/
def O := Form.lift D.V P.a P.b

theorem lower_value {x y t : ℝ} (he : (x + y) * t = P.a * x + P.b * y) :
    (x + y) ^ 8 * P.S.eval t =
      P.S.eval P.a * ((x + P.T * y) ^ 2 * (x + P.X * y) ^ 2 * D.Q.atPoint x y) := by
  have lin (r : ℝ) (h : r < P.a ∨ P.b < r) :
      (x+y)*(r-t) = (r-P.a)*(x+P.dist r*y) := by
    linear_combination -he - y * (P.outside h)
  have h₁ := lin P.τ (.inl (P.head.trans P.ra))
  have h₂ := lin P.x (.inr P.bx)
  have h₃ : (x+y)^4 * D.J.eval t = D.J.eval P.a * D.Q.atPoint x y :=
    (Form.eval_lift D.lower.degree he).trans (Form.unit_eq D.Ja.ne' _ _)
  rw [D.lower.factor,D.lower.factor]
  calc
    _ = ((x+y)^4 * D.J.eval t)*((x+y)*(P.x-t))^2*((x+y)*(P.τ-t))^2 := by
      simp only [mul_pow,show (8:ℕ) = 4+2+2 by rfl,pow_add]
      simp only [mul_assoc,mul_comm,mul_left_comm]
    _ = _ := by
      rw [h₁,h₂,h₃]
      unfold Layout.T Layout.X
      simp only [mul_pow]
      ac_rfl

theorem upper_value {x y t : ℝ} (he : (x + y) * t = P.a * x + P.b * y) :
    (x + y) ^ 8 * P.U.eval t =
      (P.b - P.a) ^ 4 * (x ^ 2 * y ^ 2 * D.O.atPoint x y) := by
  have ha : (x+y)*(P.a-t) = -(P.b-P.a)*y := by linarith only [he]
  have hb : (x+y)*(P.b-t) = (P.b-P.a)*x := by linarith only [he]
  rw [D.upper.factor]
  calc
    _ = ((x+y)^4 * D.V.eval t)*((x+y)*(P.b-t))^2*((x+y)*(P.a-t))^2 := by
      simp only [mul_pow,show (8:ℕ) = 4+2+2 by rfl,pow_add]
      simp only [mul_assoc,mul_comm,mul_left_comm]
    _ = _ := by
      rw [ha,hb,Form.eval_lift D.upper.degree he]
      unfold O
      simp only [mul_pow,neg_sq,show (4:ℕ) = 2+2 by rfl,pow_add]
      ring

end Sheets

/-- The width side normalized at the first contact. -/
def side (x y : ℝ) :=
  (x + P.B * y) * (x + P.toLayout.S * y) * (x + P.H * y) * (x + P.L * y) * ((x + P.A * y) *
      P.bar x y + P.rem * x^2 * y^2)

theorem width_value' {x y t : ℝ} (h : x + y ≠ 0) (he : (x + y) * t = P.a * x + P.b * y) :
    (x + y) ^ 8 * (P.P.eval t * P.E.eval t) = -(P.S.eval P.a * P.side x y) := by
  have h₀ := P.identity P.a
  have hf : P.P.eval P.a * P.E.eval P.a = -P.S.eval P.a := by
    linarith only [h₀,P.at_a]
  rw [show (8:ℕ) = 4+4 by rfl,pow_add,mul_mul_mul_comm,P.read_P _ _ _ he,
    P.read_E _ _ _ h he,mul_mul_mul_comm,hf,neg_mul]
  rfl

end Expanded

end
end SPR.N8.Chord44
