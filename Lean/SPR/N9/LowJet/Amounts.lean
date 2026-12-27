import SPR.N9.LowJet.Scale

/-!
# Recombine both numerator coordinates after the common substitution
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

theorem denom : P.F = (P.p + P.η * P.T) * P.J := by
  rw [F,← P.eta_x]
  ring

theorem z_amount : P.lowZ * P.F = P.p * (P.E * P.T - P.J * P.L) := by
  rw [P.denom,lowZ,← mul_assoc,div_mul_cancel₀ _ (add_pos P.pp (mul_pos P.ηp P.Tp)).ne',
    ← P.eta_x]
  ring

theorem balance_Z : (P.lowZ + P.L) * P.F = P.E * P.T * (P.p + P.L) := by
  rw [add_mul,P.z_amount,F]
  ring

theorem c_amount : (P.lowC - P.p) * P.F * (P.p + P.x) = P.A * P.capΓ := by
  rw [lowC,add_sub_cancel_left,mul_assoc _ (P.lowZ + P.L),P.balance_Z,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff P.Tp.ne',A]
  linear_combination
    ((1 + P.p) * P.capΓ * P.E * P.T * (P.p + P.L)) * P.lam_x

theorem amount (r : ℝ) :
    (P.lowC + r) * P.F * (P.p + P.x) ^ 2 =
    (P.p + P.x) ^ 2 * (P.p + r) * P.F + (P.p + P.x) * P.A * P.capΓ := by
  linear_combination (P.p + P.x) * P.c_amount

theorem raw_eq (r : ℝ) :
    raw P.T P.L P.p P.x P.capΓ r =
    (5 * P.G * (P.limit (P.x ^ 3) + r) * (P.lowZ + r) * (P.T + P.p) -
      6 * (P.p + r) * (P.T - P.L) * (P.lowC + r)) * (P.H * (P.p + P.x) ^ 2 * P.F) := by
  norm_num only [raw,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one]
  change 5 * P.E * P.S r * (P.p * (P.E * P.T - P.J * P.L) + r * P.F) * (P.T + P.p) -
    6 * (P.p + r) * (P.T - P.L) * P.H *
      ((P.p + P.x) ^ 2 * (P.p + r) * P.F + (P.p + P.x) * P.A * P.capΓ) = _
  rw [← P.amount r,← P.z_amount,mul_assoc 5 P.E,← P.price_gain r]
  ring
end
end SPR.N9.Plane.Data
