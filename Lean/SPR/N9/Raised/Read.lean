import SPR.N9.Raised.Scale

/-!
# Return to the two physical choices of r after the sign test
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Raised
variable (P : Data)

theorem high_min :
    (if P.highB then (1 : ℝ) else 2 * P.b) = 2 * P.smallB := by
  simp only [highB,smallB,decide_eq_true_eq]
  split
  · next h => rw [min_eq_left h]; norm_num
  · next h => rw [min_eq_right (le_of_not_ge h)]

theorem high_max :
    (if P.highB then 2 * P.b else (1 : ℝ)) = 2 * P.boundH := by
  simp only [highB,boundH,decide_eq_true_eq]
  split
  · next h => rw [max_eq_right h]
  · next h => rw [max_eq_left (le_of_not_ge h)]; norm_num

def cD := P.p ^ 2 + P.p * P.q + P.q ^ 2
def psi := (1 + P.q * P.uR) * (P.rNumer * (P.rFloor + (2 * P.b + 2 * P.boundH) *
  P.rF * P.widthQ) + P.b * (2 * P.boundH) * P.rF ^ 2 * P.widthQ) -
  P.qi * P.rF * (2 * P.rNumer * P.widthQ - P.rFloor)
def thetaR (r D B : ℝ) := P.qj * B * (P.rFloor + 2 * r * P.rF * P.widthQ) -
  2 * (1 + P.q * P.uR) * P.qi * D * (P.p + r) * (P.rNumer + r * P.rF) * P.widthQ

theorem readZ : entry P.highB false 0 P.p P.q P.b P.uR = P.rFloor := by
  norm_num only [entry,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,↓reduceIte,P.high_min]
  rfl

theorem readV (r : Bool) : entry P.highB r 1 P.p P.q P.b P.uR = P.psi := by
  norm_num only [entry,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,↓reduceIte,
    P.high_min,P.high_max]
  rfl

theorem readL : entry P.highB false 2 P.p P.q P.b P.uR =
    P.thetaR 0 P.cD (P.cD * P.q + P.p ^ 3) := by
  norm_num only [entry,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,Nat.cast_zero,
    ↓reduceIte,P.high_min]
  rfl

theorem readR : entry P.highB true 2 P.p P.q P.b P.uR = P.thetaR P.b 1 (P.q + P.b) := by
  norm_num only [entry,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,↓reduceIte,P.high_min]
  rfl
end
end SPR.N9.Plane.Data
