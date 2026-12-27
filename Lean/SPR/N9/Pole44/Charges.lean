import SPR.N9.Pole44.Input

/-!
# The two independent prices of the same gain
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 Polynomial
open SPR.N8.Shared44.Shape
variable {G : Geometry} (Q : Shape G)

variable (A : Input Q)

theorem touch_eq :
    (-A.F (-G.b)) * block G = -(od G (-G.b) * low G (-G.b)) := by
  have hh := A.touch
  rw [ev_node] at hh
  linarith only [hh]

theorem upper_fee : W G * A.F 0 < φ G * G.V := by
  have hu : A.F 0 < (-A.F (-G.b))*fee G := by
    unfold fee
    convert A.node using 1
    ring
  apply lt_of_mul_lt_mul_right _ (block_pos G).le
  calc
    _ < W G*((-A.F (-G.b))*block G)*fee G := by
      linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hu (Wp G)) (block_pos G)]
    _ = φ G*block G*rem G := by rw [touch_eq Q A,node_eq]
    _ ≤ _ := by
      rw [mul_right_comm (φ G) G.V]
      exact mul_le_mul_of_nonneg_left (rem_le G) (mul_pos (phi_pos G) (block_pos G)).le

theorem upper_E : W G * A.E (-G.b) < φ G * (G.δ + G.V + G.m * G.F * G.ψ Q.σ) := by
  have h := mul_le_mul_of_nonneg_left A.rise (Wp G).le
  rw [slope_identity Q A] at h
  linarith only [h,upper_fee Q A,Q.debit]

section Charges

variable [T : Q.Tight]
include T

theorem lower (A : Input Q) :
    multiplier G * (G.D * ((1 + G.b * G.K) * (1 + G.b * G.N))) < Q.Z (-G.b) := by
  have hm := mass Q A
  have hy := add_pos zero_lt_one G.yp
  have hx := add_pos zero_lt_one G.xp
  have ht := sub_pos.mpr G.D1
  have hz := add_pos zero_lt_one (cap_pos G.jp G.yp)
  have h₁ := add_pos zero_lt_one (mul_pos G.bp G.xp)
  have h₂ := add_pos zero_lt_one (mul_pos G.bp G.yp)
  have h₃ := sub_pos.mpr ((mul_lt_of_lt_one_right G.bp G.D1).trans G.b1)
  let M := ((1+G.b*G.x)*(1+G.b*G.y))^2*(1-G.b*G.Δ)^2
  have he : 0 < M := mul_pos (sq_pos_of_pos (mul_pos h₁ h₂)) (sq_pos_of_pos h₃)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (keep G) (mult_pos G).le) ?_
  calc
    _ = (G.p*ratio G*(1+G.d)*(1+G.j)*(1+G.K)*(1+G.N))*
        (ratioX G*G.l₀*shift G*ratioZ G)^2 := by
      unfold multiplier
      ring
    _ = M*(ratioZ G^2*Q.f (-1)) := by
      rw [← hm,lp]
      unfold M ratioX shift
      field_simp
    _ < M*Q.f (-G.b) := by
      apply mul_lt_mul_of_pos_left _ he
      rw [ratioZ,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hz),mul_comm (Q.f _)]
      exact Q.compare_neg
    _ = _ := by unfold Z M; ring

theorem first (A : Input Q) :
    G.g * G.D * (G.m + (1 - G.m) / G.k) ^ 2 < G.H * (G.δ + G.V + G.m * G.F * G.ψ Q.σ) := by
  have hl := lower Q A
  rw [even_eq Q A,ev_node,neg_neg] at hl
  have hu := upper_E Q A
  have hp := mul_pos (phi_pos G) (block_pos G)
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = W G*G.H*(multiplier G*(G.D*((1+G.b*G.K)*(1+G.b*G.N)))) := by
      rw [phi_block]
      have he := units G
      unfold correction at he
      linear_combination -(G.D*((1+G.b*G.K)*(1+G.b*G.N)))*he
    _ < W G*G.H*(block G*A.E (-G.b)) :=
      mul_lt_mul_of_pos_left hl (mul_pos (Wp G) G.Hp)
    _ < _ := by
      linarith only [mul_lt_mul_of_pos_right hu (mul_pos G.Hp (block_pos G))]

theorem second (A : Input Q) :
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
  have ha := mul_lt_mul_of_pos_left (sigma_charge Q A)
    (show (0 : ℝ) < 27 / 4 by norm_num)
  unfold Geometry.P
  linarith only [ha, mul_le_mul_of_nonneg_left (three G.kp (mul_pos G.vp Q.σp)) hp.le]

end Charges
end
end SPR.N9.Pole44
