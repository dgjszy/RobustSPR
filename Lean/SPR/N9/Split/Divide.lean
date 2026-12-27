import SPR.N9.Split.Scale

/-!
# Two coefficients after dividing out the upper roots
-/

namespace SPR.N9.Split

noncomputable section

namespace Scale

variable (S : Scale)

def T := S.x + S.w - S.y - S.z
def D := 1 + S.x - S.y - S.z
def B := (S.x - S.y) * (S.x - S.z)
def P := (1 - S.y) * (1 - S.z)
def d := 1 + S.L.a * (1 - S.y - S.z)
def m := S.D * S.d - S.L.a * S.P
def R := S.D * S.T - S.B

def M := S.e₂ + (S.y + S.z) * S.e₁ + (S.y ^ 2 + S.y * S.z + S.z ^ 2) * S.e₀

def N := S.e₃ + (S.y + S.z) * S.e₂ + (S.y ^ 2 + S.y * S.z + S.z ^ 2) * S.e₁ +
  (S.y ^ 3 + S.y ^ 2 * S.z + S.y * S.z ^ 2 + S.z ^ 3) * S.e₀

theorem ratio : S.T = S.x * S.H.gap := by
  unfold T w y z Side.gap
  ring

theorem second : S.p - 1 - S.T = S.M + S.L.a * S.R := by
  unfold M R e₂ e₁ e₀ D T B
  ring

theorem third : S.N = S.d * S.R - S.L.a * S.P * S.T := by
  unfold N R d e₃ e₂ e₁ e₀ P D T B
  ring

theorem low : 1 - S.p * (S.L.r + S.L.s - S.L.a) =
    S.e₁ + (S.y + S.z) * S.e₀ + S.L.a * (S.p - 1 - S.T) := by
  unfold e₁ e₀ T
  ring

theorem expand_R : S.R = S.x * (S.H.gap * (1 - S.x * (S.H.r + S.H.s)) -
    S.x * (S.H.r * S.H.s - S.H.a)) := by
  rw [R,S.ratio]
  unfold D B y z Side.gap
  ring

theorem eliminate : S.m * (S.p - 1) =
    S.B * (S.d + S.L.a ^ 2 * S.P) + S.m * S.M + (1 + S.L.a * S.D) * S.N := by
  rw [S.third,show S.M = S.p - 1 - S.T - S.L.a * S.R from eq_sub_of_add_eq S.second.symm]
  unfold R m
  ring

end Scale
end
end SPR.N9.Split

