import SPR.N9.Wide.Unit

/-!
# The same quadratic and both extra factors of a nonic sheet
-/
namespace SPR.N9.Wide
noncomputable section

namespace Shape

variable {G : Geometry} (Q : Shape G)

def Z (t : ℝ) :=
  ((1 - G.x * t) * (1 - G.y * t)) ^ 2 * ((1 + G.Δ * t) ^ 2 * Q.f t)

def slope := 1/G.s+1/G.c+1/G.i-G.d-G.j-G.K-G.N-2*G.Δ+2*G.x+2*G.y+2*Q.e
end Shape


namespace Shape

variable {G : Geometry} (Q : Shape G)

def ceiling :=
  1 / G.c + 1 / G.i + G.p - 1 - G.d + 2 * G.x - 2 + 2 * (1 + G.y) * Q.σ

theorem slope_lt : Q.slope < Q.ceiling := by
  unfold slope ceiling Geometry.p
  linarith only [G.yK,G.Np,G.Dp,Q.σ_eq]

theorem ceiling_eq :
    G.U * G.t * Q.ceiling = G.t + G.U * G.p * G.t +
      G.U * (2 * G.P Q.σ + G.t / G.i - (1 + 3 * G.t)) := by
  have hv : G.t*(1+G.y) = G.v := by rw [Geometry.v,Geometry.J,div_div_eq_mul_div,div_one]
  have hk : (1+G.d)*G.t = 1 := mul_div_cancel₀ _ (add_pos zero_lt_one G.dp).ne'
  have hu : G.U/G.c = 1+G.U := by
    have hc := G.cp
    have h := sub_pos.mpr G.c1
    unfold Geometry.U
    field_simp
    ring
  unfold ceiling Geometry.P Geometry.k
  linear_combination G.t*hu - G.U*hk + 2*Q.σ*G.U*hv

theorem small (G : Geometry) : (1 - G.z * G.q) * (G.U * G.p) ≤ G.z * G.q := by
  have hb := G.bp
  have hh : G.U*(1-G.b) ≤ G.b := by
    rw [Geometry.U,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr G.c1)]
    linarith only [G.cb]
  have he := G.pq
  calc
    _ = G.p*(1-G.z*G.q)*G.U := by ring
    _ = G.z*G.q*(G.U*(1-G.b))/G.b := by rw [he]; ring
    _ ≤ _ := (div_le_iff₀ hb).mpr (mul_le_mul_of_nonneg_left hh (mul_pos G.zp G.qp).le)

theorem charge :
    W G * Q.slope ≤ G.δ + G.m * G.F * G.ψ Q.σ := by
  have hu := G.up
  have hp := pq_pos G
  have hh := mul_le_mul_of_nonneg_right (small G) G.tpos.le
  have hg := mul_nonneg (mul_pos G.zp G.qp).le (mul_nonneg G.Up.le
    (show 0 ≤ G.ψ Q.σ from le_max_left _ _))
  have ht := mul_le_mul_of_nonneg_left (le_max_right 0
    (2*G.P Q.σ+G.t/G.i-(1+3*G.t))) (mul_pos hp G.Up).le
  change _ ≤ _*G.ψ Q.σ at ht
  refine (mul_lt_mul_of_pos_left Q.slope_lt (Wp G)).le.trans ?_
  have he : G.m*G.F = G.U/G.u := by
    rw [Geometry.m,Geometry.F]
    have hb := G.bp
    field_simp
  rw [he,Geometry.δ,W]
  field_simp
  linarith only [hg,ht,hh,congrArg (fun z => (1-G.z*G.q)*z) Q.ceiling_eq]

theorem debit : W G * Q.slope ≤ φ G * (G.δ + G.m * G.F * G.ψ Q.σ) :=
  Q.charge.trans (le_mul_of_one_le_left
    (add_nonneg G.δp.le (mul_nonneg (mul_pos G.mp G.Fp).le (le_max_left _ _)))
    (phi1 G).le)

end Shape

open Shape

/-- Reciprocal late positions in the same unit as the early readings. -/
structure Tail (G : Geometry) extends Shape G where
  ζ : ℝ
  o : ℝ
  μ : ℝ
  op : 0 < o
  zp : 0 < ζ
  zl : ζ < G.l
  mp : 0 < μ
  ms : μ < 1 / G.s

namespace Tail

variable {G : Geometry} (Q : Tail G)

theorem zj : Q.ζ < G.j := Q.zl.trans G.lj

theorem m1 : Q.μ < 1 := Q.ms.trans (G.Dp.trans G.D1)

def full (t : ℝ) := Q.f t * (1 + Q.μ * t)
def Z (t : ℝ) := ((1 - G.x * t) * (1 - G.y * t)) ^ 2 * ((1 + G.Δ * t) ^ 2 * Q.full t)
def tail (t : ℝ) := (1 - Q.ζ * t) * (1 - Q.o * t)
def slope := 1 / G.s + 1 / G.c + 1 / G.i - G.d - G.j - G.K - G.N - 2 * G.Δ + 2 * G.x + 2 * G.y+
  2 * Q.e - Q.μ - Q.ζ - Q.o
def weight := φ G * (1 + G.b * Q.o)

theorem phi1' : 1 < Q.weight :=
  (phi1 G).trans (lt_mul_of_one_lt_right (phi_pos G) (lt_add_of_pos_right _ (mul_pos G.bp Q.op)))

/-- Same two widths and the same lower spectrum throughout. -/
structure Readings where
  F : ℝ → ℝ
  E : ℝ → ℝ
  smooth : Differentiable ℝ (fun t => F t - E t)
  rise : E (-G.b) ≤ E 0
  base : ∀ t, Q.Z t = od G t * low G t * Q.tail t + ev G t * (F t - E t)
  touch : ev G (-G.b) * F (-G.b) + od G (-G.b) * low G (-G.b) * Q.tail (-G.b) = 0
  node : F 0 < (-F (-G.b)) * fee G / (1 + G.b * Q.ζ)
  window : ∀ t, 0 < t → G.d * t < 1 → G.θ * od G t * (1 - Q.ζ * t) < Q.Z t

end Tail

end
end SPR.N9.Wide
