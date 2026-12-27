import Mathlib.Tactic

/-!
# Two dimensionless root triples, with exact exchange of orientations
-/

namespace SPR.N9.Split

noncomputable section

open Polynomial

/-- Lower endpoint ratio and the two small upper endpoint ratios.
The remote triple is read after genuine reversal. -/
structure Side where
  a : ℝ
  r : ℝ
  s : ℝ
  nonneg : 0 ≤ a
  ar : a < r
  rs : r < s
  lt : s < 1

namespace Side

variable (L : Side)

def gap := 1 + L.a - L.r - L.s

theorem rp : 0 < L.r := L.nonneg.trans_lt L.ar
theorem sp : 0 < L.s := L.rp.trans L.rs
theorem small : L.a < 1 := L.ar.trans (L.rs.trans L.lt)

end Side

/-- Four low coefficients of the width polynomial. The high term is the
opposite constant multiplied by x squared. -/
structure Scale where
  x : ℝ
  p : ℝ
  L : Side
  H : Side
  pos : 0 < x
  lt : x < 1
  gain : 0 < p

namespace Scale

variable (S : Scale)

def flip : Scale := ⟨S.x,S.p,S.H,S.L,S.pos,S.lt,S.gain⟩

def y := S.x * S.H.s
def z := S.x * S.H.r
def w := S.x * S.H.a

def e₀ := S.p * (S.L.r * S.L.s) - S.L.a

def e₁ := 1 + S.L.a + S.L.a * (S.x + S.w) -
  S.p * (S.L.r + S.L.s + S.L.r * S.L.s * (S.y + S.z))

def e₂ := S.p * (1 + (S.L.r + S.L.s) * (S.y + S.z) + S.L.r * S.L.s * S.y * S.z) -
  (1 + (1 + S.L.a) * (S.x + S.w) + S.L.a * S.x * S.w)

def e₃ := S.x + S.w + (1 + S.L.a) * S.x * S.w -
  S.p * (S.y + S.z + (S.L.r + S.L.s) * S.y * S.z)

def e₄ := S.p * S.y * S.z - S.x * S.w

theorem zz : 0 < S.z := mul_pos S.pos S.H.rp
theorem zy : S.z < S.y := mul_lt_mul_of_pos_left S.H.rs S.pos
theorem yx : S.y < S.x := mul_lt_of_lt_one_right S.pos S.H.lt
theorem yp : 0 < S.y := S.zz.trans S.zy

theorem flip₀ : S.x ^ 2 * S.flip.e₀ = S.e₄ := by
  unfold flip e₀ e₄ y z w
  dsimp only
  ring

theorem flip₁ : S.x * S.flip.e₁ = S.e₃ := by
  simp only [e₁,e₃,y,z,w,flip]
  ring

theorem flip₂ : S.flip.e₂ = S.e₂ := by
  simp only [e₂,y,z,w,flip]
  ring

/-- To use the strict form one needs positive linear and cubic
coefficients only. Both constant and quartic terms may vanish. -/
structure Positive : Prop where
  zero : 0 ≤ S.e₀
  linear : 0 < S.e₁
  square : 0 ≤ S.e₂
  cube : 0 < S.e₃
  fourth : 0 ≤ S.e₄

theorem Positive.reflect {S : Scale} (h : S.Positive) : S.flip.Positive := by
  have h₁ := S.flip.flip₁
  have h₀ := S.flip.flip₀
  exact ⟨nonneg_of_mul_nonneg_right (S.flip₀.symm ▸ h.fourth) (pow_pos S.pos 2),
    pos_of_mul_pos_right (S.flip₁.symm ▸ h.cube) S.pos.le,
    S.flip₂.symm ▸ h.square,h₁ ▸ mul_pos S.pos h.linear,h₀ ▸ mul_nonneg (sq_nonneg S.x) h.zero⟩

end Scale
end
end SPR.N9.Split

