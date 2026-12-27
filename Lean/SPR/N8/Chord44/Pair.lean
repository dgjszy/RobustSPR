import SPR.N8.Chord44.Coordinates

/-!
# Normalization on the direct chord

There is no compulsory linear factor in the width. We therefore
use the constant multiplier A = 1 in the homogeneous comparison.
-/

namespace SPR.N8.Chord44

noncomputable section

namespace Layout

variable (V : Layout)

/-- Ratio at the last upper bound for the odd coordinate. -/
def anchor := if V.switched then V.Y else V.L

/-- The product of the first two even ratios divided by the zero ratio. -/
def q := V.B*V.S/V.A

/-- The excess ratio of the first contact over the origin. -/
def p := V.T/V.A

/-- Inverse scale at the origin. -/
def invA := 1/V.A

theorem Ap_eq : V.A * V.p = V.T := mul_div_cancel₀ _ V.Ap.ne'
theorem Aq_eq : V.A * V.q = V.B * V.S := mul_div_cancel₀ _ V.Ap.ne'
theorem Ai_eq : V.A * V.invA = 1 := mul_div_cancel₀ _ V.Ap.ne'
theorem pp : 0 < V.p := div_pos V.Tp V.Ap
theorem p1 : 1 < V.p := (one_lt_div V.Ap).mpr V.AT
theorem qp : 0 < V.q := div_pos (mul_pos V.Bp V.Sp) V.Ap
theorem lp : 0 < V.invA := one_div_pos.mpr V.Ap
theorem l1 : V.invA ≤ 1 := (div_le_one V.Ap).mpr V.oneA
theorem q1 : V.q ≤ 1 := by
  rw [q,A_eq,div_one,B,S,V.near V.ra,V.far V.bs]
  have := sub_pos.mpr V.ra
  have := sub_pos.mpr (V.ab.trans V.bs)
  field_simp
  exact V.obstruction

end Layout

open Polynomial

/-- The unnormalized spectra satisfy all these identities simultaneously. -/
structure Physical extends Layout where
  P : ℝ[X]
  F : ℝ[X]
  E : ℝ[X]
  S : ℝ[X]
  U : ℝ[X]
  quartic : Middle.Four P r s h l
  low : Middle.Four F α i k n
  low_pos : 0 < F.eval 0
  width : Middle.Width E
  weak : Early.Ray S
  other : Early.Ray U
  deg : S.natDegree ≤ 8
  deg' : U.natDegree ≤ 8
  identity : ∀ v, S.eval v + P.eval v * E.eval v = U.eval v
  at_a : U.eval a = 0
  at_b : U.eval b = 0
  at_τ : S.eval τ = 0
  at_x : S.eval x = 0
  at_z : (if switched then U else S).eval z = 0
  sign_a : P.eval a < 0
  sign_b : P.eval b < 0
  f_a : 0 < F.eval a + E.eval a
  f_b : F.eval b + E.eval b < 0
  f_γ : F.eval γ + E.eval γ = 0
  f_z : switched = true → F.eval z + E.eval z < 0

end
end SPR.N8.Chord44
