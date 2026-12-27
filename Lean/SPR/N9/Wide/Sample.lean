import SPR.N9.Wide.Charges

/-!
# A fourth power in the early window with two remote simple pins
-/
namespace SPR.N9.Wide
noncomputable section

open Shape

/-- The multiplier on the right of the cubic estimate. -/
def rhs (v p β : ℝ) := 1 + (2-β*v)*(1-β*p)

namespace Tail
variable {G : Geometry} (Q : Tail G)
variable [T : Q.toShape.Tight]
include T


theorem interior (A : Q.Readings) {t : ℝ} (ht : 0 < t) (hd : G.d * t < 1) :
    G.θ * (1 + t / G.c) * (1 - G.d * t) < (1 + t) ^ 2 * (1 - G.x * t) ^ 2 * Q.parabola t := by
  have hx := (mul_lt_mul_of_pos_right G.xd ht).trans hd
  have hy := (mul_lt_mul_of_pos_right G.yx ht).trans hx
  have hj := mul_lt_mul_of_pos_right (jp G) ht
  have hz := mul_lt_mul_of_pos_right (Q.zj.trans (jp G)) ht
  have he := mul_pos (add_pos zero_lt_one (div_pos ht G.sp))
    (mul_pos (sub_pos.mpr (hj.trans hy)) (sub_pos.mpr (hz.trans hy)))
  apply lt_of_mul_lt_mul_right _ he.le
  refine lt_of_eq_of_lt (b := G.θ * od G t * (1 - Q.ζ * t)) (by unfold od; ring) ?_
  apply (A.window t ht hd).trans_le
  have hp : 0 < Q.parabola t := by
    unfold Shape.parabola
    exact add_pos (mul_pos (sub_pos.mpr Q.toShape.σ1) (sq_pos_of_pos (add_pos zero_lt_one ht)))
      (mul_pos Q.toShape.σp (sq_pos_of_pos (sub_pos.mpr hy)))
  have hu := Q.toShape.upper (by linarith only [ht]) (sub_pos.mpr hy) ht.ne'
  have ha := pow_le_pow_left₀ (add_pos zero_lt_one (mul_pos G.Δp ht)).le
    (add_le_add_right (mul_lt_of_lt_one_left ht G.D1).le _) 2
  have hf : 1+Q.μ*t ≤ 1+t/G.s := by
    rw [← one_div_mul_eq_div]
    exact add_le_add_right (mul_le_mul_of_nonneg_right Q.ms.le ht.le) _
  have hg := mul_le_mul ha hf (add_pos zero_lt_one (mul_pos Q.mp ht)).le (sq_nonneg _)
  have hk := mul_le_mul (sub_le_sub_left hz.le 1) hg
    (mul_nonneg (sq_nonneg _) (add_pos zero_lt_one (mul_pos Q.mp ht)).le)
    (sub_pos.mpr (hz.trans hy)).le
  have hr := mul_le_mul hu.le hk
    (mul_nonneg (sub_pos.mpr hy).le
      (mul_nonneg (sq_nonneg _) (add_pos zero_lt_one (mul_pos Q.mp ht)).le))
    (mul_pos (sub_pos.mpr (hj.trans hy)) hp).le
  unfold Z full
  convert mul_le_mul_of_nonneg_left hr (sq_nonneg (1 - G.x * t)) using 1 <;> ring

theorem sample (A : Q.Readings) {β : ℝ} (hp : 0 < β) (hu : β < 1) :
    G.θ*(1+β*G.δ/(G.m*G.F))*(1-β)*(1-β*G.t)^4 <
      (1-β*G.k)^2*((1-Q.σ)+Q.σ*(1-β*G.v)^2) := by
  let r := 1-β*G.t
  let t := (β*G.t)/r
  have ht := G.tpos
  have hr : 0 < r := sub_pos.mpr ((mul_lt_of_lt_one_left ht hu).trans
    (G.tj.trans G.J1))
  have h : 0 < t := div_pos (mul_pos hp ht) hr
  have he : t * r = β*G.t := div_mul_cancel₀ _ hr.ne'
  have hb : (1+t)*r = 1 := by rw [add_mul,one_mul,he]; unfold r; ring
  have step (x : ℝ) : (1-x*t)*r = 1-β*((1+x)*G.t) := by
    rw [sub_mul,mul_assoc,he]
    unfold r
    ring
  have hd : (1-G.d*t)*r = 1-β := by
    rw [step,Geometry.t,mul_one_div,div_self (add_pos zero_lt_one G.dp).ne',mul_one]
  have hc : (1+t/G.c)*r = 1+β*G.δ/(G.m*G.F) := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,he]
    have he₁ := G.cp
    have he₂ := sub_pos.mpr G.c1
    have he₃ := G.up
    have he₄ := G.bp
    unfold r Geometry.δ Geometry.m Geometry.F Geometry.U
    field_simp
    ring
  have hy : (1-G.y*t)*r = 1-β*G.v := by
    rw [step,Geometry.v,Geometry.J,div_div_eq_mul_div,div_one,mul_comm G.t]
  have hx : (1-G.x*t)*r = 1-β*G.k := step _
  have hm : Q.parabola t*r^2 = (1-Q.σ)+Q.σ*(1-β*G.v)^2 := by
    rw [Shape.parabola,add_mul,mul_assoc,mul_assoc Q.σ,← mul_pow,← mul_pow,hb,hy,one_pow,mul_one]
  have hi := interior Q A h
    (sub_pos.mp (pos_of_mul_pos_left (hd.trans_gt (sub_pos.mpr hu)) hr.le))
  change _ * r^4 < _
  rw [← hc,← hd,← hx,← hm]
  convert mul_lt_mul_of_pos_right hi (pow_pos hr 6) using 1
  · ring
  · have ha : (1+t)^2*r^2 = 1 := by rw [← mul_pow,hb,one_pow]
    linear_combination -((1-G.x*t)^2*Q.parabola t*r^4)*ha

/-- A single slope pays for all the interior tests, with no pole sign assumption. -/
theorem test_all (A : Q.Readings) {β : ℝ} (hp : 0 < β) (hu : β < 1) :
    0 < rhs G.v (G.P Q.σ) β ∧
    27/4*(G.θ*(1+β*G.δ/(G.m*G.F))*(1-β)*(1-β*G.t)^4)*(2-β*G.v)^2 <
      (rhs G.v (G.P Q.σ) β)^3 := by
  have hk := sub_pos.mpr ((mul_lt_of_lt_one_left G.kp hu).trans G.kl)
  have hj := sub_pos.mpr ((mul_lt_of_lt_one_left G.vp hu).trans (G.vk.trans G.kl))
  have hu₁ : 0 < 2-β*G.v := by linarith only [hj]
  have hm := add_pos (sub_pos.mpr Q.toShape.σ1) (mul_pos Q.toShape.σp (sq_pos_of_pos hj))
  have he : rhs G.v (G.P Q.σ) β =
      (2-β*G.v)*(1-β*G.k)+((1-Q.σ)+Q.σ*(1-β*G.v)^2) := by
    unfold rhs Geometry.P
    ring
  rw [he]
  refine ⟨add_pos (mul_pos hu₁ hk) hm, ?_⟩
  have ht := mul_lt_mul_of_pos_right (sample Q A hp hu) (sq_pos_of_pos hu₁)
  linarith only [ht,three (mul_pos hu₁ hk) hm]

end Tail

end
end SPR.N9.Wide
