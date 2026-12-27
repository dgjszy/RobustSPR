import SPR.N9.Jump.Scales
import SPR.N9.Plane.Secant

/-!
# Read the three checked signs before increasing the width
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

def gainNeed (e : ℝ) := (8 * P.p + 19) * (P.p - e)
def gainBase := (12 * P.p + 6) * (2 * P.p + P.b)
def bump (e : ℝ) := (40 * P.p - 9) * (P.p + (P.b + e))
def barrier (e : ℝ) := 30 * ((P.p + P.b) ^ 2 - P.p * e)

theorem barrier_pos (hp : 3 / 2 ≤ P.p) {e : ℝ} (he : e ≤ 1) : 0 < P.barrier e := by
  apply mul_pos (by norm_num)
  linarith only [mul_pos P.pp (show 0 < P.p - e by linarith),
    mul_pos P.pp P.bp,sq_nonneg P.b]

theorem price_id (r : ℝ) :
    formula false P.p P.b P.ell P.lam r =
    (P.G * (P.Z₁ + r) * (P.limit (P.x ^ 3) + r) * P.gainBase -
      (P.C₁ + r) * (P.p + r) * P.gainNeed P.ell) * (P.jF * P.jI * P.jD) := by
  norm_num only [formula,Jump.price,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,
    Bool.false_eq_true,↓reduceIte]
  change (P.jZ + P.jF * r) * (P.jN + P.jG * r * P.jD) * (12 * P.p + 6) * (2 * P.p + P.b) -
    (P.jC + r * P.jF) * (P.p + r) * P.jD * P.jI * (8 * P.p + 19) * (P.p - P.ell) = _
  rw [P.jN_eq,P.jZ_eq,P.jC_eq,P.jG_eq,gainBase,gainNeed]
  ring

theorem slope_id :
    formula true P.p P.b P.ell P.lam 0 =
    (P.bump P.ell * (2 * P.C₁ + 1) * (P.b + P.Z₁) -
      P.barrier P.ell * (2 * P.p + 1) * (P.C₁ - P.Z₁)) * P.jF ^ 2 := by
  norm_num only [formula,Jump.slope,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,↓reduceIte]
  change (40 * P.p - 9) * (P.p + (P.b + P.ell)) * (2 * P.jC + P.jF) * (P.b * P.jF + P.jZ) -
    30 * (2 * P.p + 1) * ((P.p + P.b) ^ 2 - P.p * P.ell) * (P.jC - P.jZ) * P.jF = _
  rw [P.jZ_eq,P.jC_eq,bump,barrier]
  ring

theorem estimate {a : Bool} {n : ℕ} (ht : Jump.check a n = true)
    (h : P.h ≤ 1 / 2) (hp : 3 / 2 ≤ P.p) :
    0 ≤ formula a P.p P.b P.ell P.lam (n * P.b / 2) :=
  certified ht hp P.bp (P.bh.le.trans h) P.ell0 P.L1.le ⟨P.lp.le,P.lam_one.le⟩
end
end SPR.N9.Plane.Data
