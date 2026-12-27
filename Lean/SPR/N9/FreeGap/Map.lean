import SPR.N9.FreeGap.Difference

/-!
# A common scale for the residual comparison
-/

noncomputable section
namespace SPR.N9.FreeGap

/-- Redundant coordinates identify all denominators before cancelling.
The price y is normalized so that j z C = E y. -/
structure Map where
  B : Data
  C : ℝ
  b : ℝ
  z : ℝ
  m : ℝ
  a : ℝ
  y : ℝ
  H : ℝ
  r : ℝ
  μ : ℝ
  κ : ℝ
  cp : 0 < C
  bp : 0 < b
  b1 : b < 1
  ap : 0 < a
  a1 : a < 1
  hp : 0 < H
  kp : 0 ≤ κ
  ep : 0 < B.E
  zp : 0 < z
  bz : z = C * b
  ed : B.E = z + m
  dd : B.D = C - z
  ld : a * (B.L + z) = C
  price : B.j * z * C = B.E * y
  root : B.g * H = z * r
  nu : B.ν * z = μ

namespace Map
variable (F : Map)

def L := 1 - F.b * F.a
def N := F.H - F.μ * F.r
def T := F.H - F.z * F.κ * F.r
def K := (1 - F.b) * F.H + F.b * F.r
def rate := F.b + F.z * F.κ * (1 - F.b)
def axis := F.C * F.κ + F.a * (1 - F.z * F.κ)
def mixed := (F.L + (1 - F.b) * F.axis) * F.H + F.b * F.a * F.r
def pay (R : ℝ) := R * F.r * F.a / (1 - F.a)

theorem sum : F.a * (F.B.E + F.B.L) = F.C + F.m * F.a := by
  rw [F.ed]; linarith only [F.ld]

theorem length : F.a * F.B.L = F.C * F.L := by
  unfold L
  linear_combination F.ld - F.a * F.bz

theorem span : F.a * (F.B.L - F.B.D) = F.C * (1 - F.a) := by
  rw [F.dd]
  linear_combination F.ld

theorem axis_eq : F.a * (1 + F.κ * F.B.L) = F.axis := by
  unfold axis
  linear_combination F.κ * F.ld

theorem mass : F.H * (1 - F.B.ν * F.B.g) = F.N := by
  unfold N
  linear_combination -F.B.ν * F.root - F.r * F.nu

theorem time : F.H * (1 - F.κ * F.B.g) = F.T := by
  unfold T
  linear_combination -F.κ * F.root

theorem distance : F.H * (F.B.D + F.B.g) = F.C * F.K := by
  unfold K
  rw [F.dd]
  linear_combination F.root + (F.r - F.H) * F.bz

theorem joint :
    F.a * F.H * (F.B.L + F.B.D + F.B.g + F.κ * F.B.L * F.B.D) = F.C * F.mixed := by
  have hd : F.B.D = F.C * (1 - F.b) := by rw [F.dd,F.bz]; ring
  have hr : F.B.g * F.H = F.C * F.b * F.r := by rw [F.root,F.bz]
  rw [hd]
  unfold mixed
  linear_combination F.H * F.length + F.C * (1 - F.b) * F.H * F.axis_eq + F.a * hr

end Map

end SPR.N9.FreeGap
end
