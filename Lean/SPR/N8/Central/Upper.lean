import SPR.N8.Central.Earlier
import SPR.N8.Central.Price

/-!
# An upper bound forced by the two early contacts

Only one difference of the actual normalized values is needed. Eliminating
g(a) bounds g(b). The second secant ends at the reference odd root d.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

theorem upper_b :
    A.g A.b < A.lam * (1 - A.mass / (A.a * A.b)) := by
  have hab := sub_pos.mpr A.ab
  have ha := sub_pos.mpr A.au
  have hd := sub_pos.mpr (A.au.trans A.ud)
  have h₁ := A.earlier A.ap A.ab A.bd.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_pos ha hd).le
  rw [Layout.lam,div_mul_eq_mul_div,lt_div_iff₀ A.den_pos]
  apply lt_of_mul_lt_mul_left _ hab.le
  unfold Layout.denom
  generalize 1-A.mass/(A.a*A.b) = q at h₂ ⊢
  linarith only [A.value_rise,h₂]

theorem upper : A.d * A.g A.d + A.rate * A.mass < A.budget := by
  have h₁ := A.earlier A.bp A.bd le_rfl
  have h₂ := A.upper_b
  have ha := A.ap
  have hb := A.bp
  have hd := A.dp
  unfold Layout.rate Layout.budget
  field_simp at h₁ h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_lt_mul_of_pos_left h₂ hd]

end Data

end
end SPR.N8.Central
