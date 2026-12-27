import SPR.N8.Stack.Before
import SPR.N8.Stack.One
import SPR.N8.Stack.Interior

/-!
# A single pair of quadratic factors for the actual middle chord
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

/-- The denominator of the leading normalization is strictly positive. -/
structure Slice (A : Central.Data) where
  L : Pair
  R : Pair
  factor : ∀ t, A.p₄.eval t = A.p₄.coeff 4 * L.val t * R.val t

namespace Slice

variable {A : Central.Data} (P : Slice A)

def swap : Slice A := ⟨P.R,P.L,fun t => by rw [P.factor,mul_right_comm]⟩

theorem extract (A : Central.Data) : Nonempty (Slice A) := by
  obtain ⟨L,R,h⟩ := Twin.split A.fact.degree A.pos A.fact.ray
  exact ⟨⟨L,R,h⟩⟩

theorem sheet (t : ℝ) :
    A.S.eval t = A.p₄.coeff 4 * P.L.val t * P.R.val t * (A.v - t) ^ 2 * (A.u - t) ^ 2 := by
  rw [A.fact.factor,P.factor]

theorem both {t : ℝ} (ht : 0 < t) (hs : 0 < A.S.eval t) :
    0 < P.L.val t ∧ 0 < P.R.val t := by
  have h := A.res_pos hs
  rw [P.factor,mul_assoc] at h
  have he := pos_of_mul_pos_right h A.pos.le
  exact ⟨pos_of_mul_pos_left he (P.R.nn ht.le),pos_of_mul_pos_right he (P.L.nn ht.le)⟩

theorem pa : 0 < P.L.val A.a ∧ 0 < P.R.val A.a := P.both A.ap A.sa
theorem pb : 0 < P.L.val A.b ∧ 0 < P.R.val A.b := P.both A.bp A.sb
theorem px : 0 < P.L.val A.x ∧ 0 < P.R.val A.x := P.both A.xp A.px

theorem slope {t : ℝ} (ht : 0 < t) (hs : 0 < A.S.eval t) :
    Middle.slope A.p₄ t = P.L.rate t + P.R.rate t := by
  obtain ⟨hx,hy⟩ := P.both ht hs
  have h₁ := Early.normalized_deriv_mul (Twin.Data.constant (A.p₄.coeff 4) t)
    (Twin.Data.normalized P.L hx)
  have h₂ := Early.normalized_deriv_mul h₁ (Twin.Data.normalized P.R hy)
  have h₃ := A.p₄.hasDerivAt t
  simp_rw [P.factor] at h₃
  rw [Middle.slope,h₃.unique h₂,P.factor,zero_add,mul_div_cancel_left₀ _
    (mul_pos (mul_pos A.pos hx) hy).ne']
  rfl

end Slice

end
end SPR.N8.Stack
