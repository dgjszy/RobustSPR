import SPR.N9.Wide.Mass

/-!
# Two charges and the unaveraged price for a remote simple factor
-/
namespace SPR.N9.Wide
noncomputable section

open Shape
namespace Tail
variable {G : Geometry} (Q : Tail G)
variable [T : Q.toShape.Tight]
include T

theorem lower (A : Q.Readings) :
    multiplier G * (G.D * ((1 + G.b * G.K) * (1 + G.b * G.N)) * (1+G.b*Q.o)) < Q.Z (-G.b) := by
  have hm := Q.improve A
  have ho := add_pos zero_lt_one (mul_pos G.bp Q.op)
  have hb := sub_pos.mpr ((mul_lt_of_lt_one_left Q.mp G.b1).trans Q.m1)
  have hy := add_pos zero_lt_one G.yp
  have hx := add_pos zero_lt_one G.xp
  have ht := sub_pos.mpr G.D1
  have hz := add_pos zero_lt_one (cap_pos G.jp G.yp)
  have h₁ := add_pos zero_lt_one (mul_pos G.bp G.xp)
  have h₂ := add_pos zero_lt_one (mul_pos G.bp G.yp)
  have h₃ := sub_pos.mpr ((mul_lt_of_lt_one_right G.bp G.D1).trans G.b1)
  let M := ((1+G.b*G.x)*(1+G.b*G.y))^2*(1-G.b*G.Δ)^2
  have he : 0 < M := mul_pos (sq_pos_of_pos (mul_pos h₁ h₂)) (sq_pos_of_pos h₃)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (keep G) ho.le) (mult_pos G).le) ?_
  calc
    _ = (base G * (1+G.b*Q.o))*
        (ratioX G*G.l₀*shift G*ratioZ G)^2 := by
      unfold multiplier base
      ring
    _ ≤ Q.atRoot*(1-G.b*Q.μ)*(ratioX G*G.l₀*shift G*ratioZ G)^2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = M*(ratioZ G^2*Q.f (-1))*(1-G.b*Q.μ) := by
      rw [lp]
      unfold atRoot
      unfold M ratioX shift
      field_simp
    _ < M*Q.f (-G.b)*(1-G.b*Q.μ) := by
      apply mul_lt_mul_of_pos_right _ hb
      apply mul_lt_mul_of_pos_left _ he
      rw [ratioZ,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hz),mul_comm (Q.f _)]
      exact Q.toShape.compare_neg
    _ = _ := by unfold Z M full; ring

theorem first (A : Q.Readings) :
    G.g * G.D * (G.m + (1 - G.m) / G.k) ^ 2 < G.H * (G.δ + G.V + G.m * G.F * G.ψ Q.σ) := by
  have hl := Q.lower A
  rw [Q.even_eq A,ev_node,neg_neg] at hl
  have hu := Q.upper_E A
  have hp := mul_pos (zero_lt_one.trans Q.phi1') (block_pos G)
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = W G * G.H * (multiplier G * (G.D * ((1 + G.b * G.K) * (1 + G.b * G.N)) * (1 + G.b * Q.o))) := by
      rw [weight,mul_right_comm (φ G) (1 + G.b * Q.o),phi_block]
      have he := units G
      unfold correction at he
      linear_combination -(G.D * ((1 + G.b * G.K) * (1 + G.b * G.N)) * (1 + G.b * Q.o)) * he
    _ < W G * G.H * (block G * A.E (-G.b)) :=
      mul_lt_mul_of_pos_left hl (mul_pos (Wp G) G.Hp)
    _ < _ := by
      linarith only [mul_lt_mul_of_pos_right hu (mul_pos G.Hp (block_pos G))]

theorem second (A : Q.Readings) :
    27 / 4 * G.g * (1 - G.z * G.H) * G.t * G.J * G.δ <
      G.F * G.H * G.l₀ * (1 - G.b) * (G.P Q.σ) ^ 3 := by
  have hh := sub_lt_sub_left (mul_lt_mul_of_pos_left (qH G) G.zp) 1
  have h := mul_pos (mul_pos (mul_pos G.Fp G.Hp) G.lp') (sub_pos.mpr G.b1)
  have hp := G.pp
  have ht := G.tpos
  have hj := G.Jpos
  have hd := G.δp
  have hg := G.gp
  apply lt_of_mul_lt_mul_left _ hp.le
  refine lt_trans (b := G.p * (27 / 4 * G.g * (1 - G.z * G.q) * G.t * G.J * G.δ)) (by gcongr) ?_
  rw [combined, mul_left_comm G.p]
  apply mul_lt_mul_of_pos_left _ h
  have ha := mul_lt_mul_of_pos_left (Q.sigma_charge A)
    (show (0 : ℝ) < 27 / 4 by norm_num)
  unfold Geometry.P
  linarith only [ha, mul_le_mul_of_nonneg_left (three G.kp (mul_pos G.vp Q.toShape.σp)) hp.le]

theorem raw (A : Q.Readings) :
    G.g * (1 - G.z * G.H) * G.t * G.J * G.δ <
      G.F * G.H * G.l₀ * (1 - G.b) * (G.k^2 * (G.P Q.σ - G.k)) := by
  have he := mul_lt_mul_of_pos_left (sigma_charge Q A)
    (mul_pos (mul_pos (mul_pos G.Fp G.Hp) G.lp') (sub_pos.mpr G.b1))
  have hh := sub_lt_sub_left (mul_lt_mul_of_pos_left (qH G) G.zp) 1
  have hp := G.pp
  have ht := G.tpos
  have hj := G.Jpos
  have hd := G.δp
  have hg := G.gp
  refine lt_trans (b := G.g * (1 - G.z * G.q) * G.t * G.J * G.δ) (by gcongr) ?_
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold Geometry.P
  linarith only [he,combined G]

end Tail

end
end SPR.N9.Wide
