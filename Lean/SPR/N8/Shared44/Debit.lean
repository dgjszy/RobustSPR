import SPR.N8.Shared44.Price

/-!
# Charging the derivative at the weak even root
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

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

end
end SPR.N8.Shared44
