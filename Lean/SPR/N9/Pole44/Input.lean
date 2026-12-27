import SPR.N8.Shared44.First
import SPR.N8.Shared44.Interior

/-!
# A pole-adjusted reading on the entire right window
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 Polynomial
open SPR.N8.Shared44.Shape
variable {G : Geometry} (Q : Shape G)

/-- The last inequality retains only the product tD(t), which increases. -/
structure Input where
  F : ℝ → ℝ
  E : ℝ → ℝ
  smooth : Differentiable ℝ (fun t => F t-E t)
  rise : E (-G.b) ≤ E 0
  base : ∀ t, Q.Z t = od G t * low G t + ev G t * (F t-E t)
  touch : ev G (-G.b)*F (-G.b) + od G (-G.b)*low G (-G.b) = 0
  node : F 0 < (-F (-G.b))*(G.i/(G.i-G.b))*(G.w/(G.b-G.w))/(1+G.b*G.j)
  window : ∀ t, 0 < t → G.d*t < 1 → (1-G.w)*G.θ*(1-G.d*t)*(1-G.j*t)*(1+t/G.c) < Q.Z t

open SPR.N8.Horizontal Filter Topology

private theorem jetF : SPR.N8.Horizontal.Jet Q.f 1 (-2 * Q.e) := by
  refine ⟨Q.at_zero,?_⟩
  have h := hasDerivAt_id' (0:ℝ)
  convert! ((h.const_mul (2*Q.e)).const_sub 1).add ((h.pow 2).const_mul Q.C) using 1
  norm_num

private theorem jetZ : SPR.N8.Horizontal.Jet Q.Z 1 (2 * (-G.x + -G.y) + (2 * G.Δ + -2 * Q.e)) := by
  simpa only [one_mul,one_pow] using! ((Jet.minus G.x).mul (Jet.minus G.y)).square.mul
    ((Jet.head G.Δ).square.mul (jetF Q))

private theorem jet_add (a : ℝ) : SPR.N8.Horizontal.Jet (fun x => 1 + x / a) 1 (1 / a) := by
  simpa only [div_eq_mul_inv,mul_comm,mul_one,one_mul] using Jet.head (1/a)

private theorem jetOdd (G : Geometry) :
    SPR.N8.Horizontal.Jet (fun t => od G t * low G t) 1
      (1 / G.s + -G.d + -G.j + 1 / G.c + (-G.K + -G.N + 1 / G.i)) := by
  simpa only [one_mul] using!
    ((((jet_add G.s).mul (Jet.minus G.d)).mul (Jet.minus G.j)).mul (jet_add G.c)).mul
      (((Jet.minus G.K).mul (Jet.minus G.N)).mul (jet_add G.i))

variable (A : Input Q)

theorem slope_identity : A.E 0 = A.F 0 + Q.slope := by
  let u := fun t => (1+t)*(1-G.h*t)*(1-G.l*t)*(A.F t-A.E t)
  have hd : DifferentiableAt ℝ u 0 := by
    have hi := A.smooth 0
    unfold u
    fun_prop
  have he := (jetZ Q).same (jetOdd G) hd (by
    filter_upwards with t
    rw [A.base]
    unfold u ev
    ring)
  simp only [u,mul_zero,add_zero,sub_zero,one_mul] at he
  unfold Shape.slope
  linarith only [he]

include A in
theorem root_eq : Q.Z (-1) = od G (-1) * low G (-1) := by
  simpa [ev] using A.base (-1)

theorem even_eq : Q.Z (-G.b) = -(ev G (-G.b)) * A.E (-G.b) := by
  rw [A.base]
  linarith only [A.touch]

include A

theorem mass :
    ((1 + G.x) * (1 + G.y)) ^ 2 * ((1 - G.Δ) ^ 2 * Q.f (-1)) =
      G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N) := by
  have h := root_eq Q A
  rw [root_read] at h
  simpa [Z,sub_eq_add_neg] using h

theorem positive : 0 < Q.f (-1) := by
  have u_0 := G.xp
  have u_1 := G.yp
  have u_2 := G.Kp
  have u_3 := G.Np
  have u_4 := G.jp
  have u_5 := G.dp
  have u_6 := G.pp
  have h := rp G
  have hp := (mass Q A).trans_gt (by positivity)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (sq_nonneg _)) (sq_nonneg _)

variable [T : Q.Tight]
include T

theorem sigma_raw :
    G.p * ratio G * (1 + G.d) < (1 - G.Δ) ^ 2 * (1 + G.x) ^ 2 * (1 + G.y) ^ 2 * Q.σ := by
  have hm := mass Q A
  have hd := mul_pos (mul_pos G.pp (rp G)) (add_pos zero_lt_one G.dp)
  have hj := add_pos zero_lt_one G.jp
  have hu := mul_pos hd hj
  have hx := add_pos zero_lt_one G.xp
  have hy := add_pos zero_lt_one G.yp
  have hh : 1+G.y < (1+G.K)*(1+G.N) :=
    (add_lt_add_right G.yK _).trans (lt_mul_of_one_lt_right
      (add_pos zero_lt_one G.Kp) (lt_add_of_pos_right _ G.Np))
  have hw := mul_pos (sq_pos_of_pos (mul_pos hx hy)) (sq_pos_of_pos (sub_pos.mpr G.D1))
  apply lt_of_mul_lt_mul_right _ (mul_pos hj (sq_pos_of_pos hy)).le
  have ht := mul_lt_mul_of_pos_left Q.root hw
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (1+G.y),
    mul_assoc (_^2) (_^2),hm] at ht
  linarith only [ht,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hh hu) hy]

theorem sigma_charge :
    G.B ^ 2 * ratio G * G.t ^ 2 * G.J < G.p * (G.k ^ 2 * (G.v * Q.σ)) := by
  have hs := sigma_raw Q A
  have hh : G.B^2*ratio G*(1+G.d) < G.p*((1+G.x)^2*(1+G.y)^2*Q.σ) := by
    have hv := mul_pos (mul_pos (sq_pos_of_pos (add_pos zero_lt_one G.xp))
      (sq_pos_of_pos (add_pos zero_lt_one G.yp))) Q.σp
    have he := pow_lt_pow_left₀ G.B_s
      (mul_pos G.Bp (sub_pos.mpr G.D1)).le (by decide : (2:ℕ) ≠ 0)
    apply lt_of_mul_lt_mul_left _ G.pp.le
    linarith only [mul_lt_mul_of_pos_left hs (sq_pos_of_pos G.Bp),
      mul_lt_mul_of_pos_right he hv]
  have hx := G.dp
  have hy := G.yp
  unfold Geometry.k Geometry.v Geometry.J Geometry.t
  field_simp
  linarith only [hh]
end
end SPR.N9.Pole44
