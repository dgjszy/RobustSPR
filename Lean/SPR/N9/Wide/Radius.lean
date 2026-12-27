import SPR.N9.Wide.Stage

/-!
# Transforming a harmonic bound on the residual pair
-/
namespace SPR.N9.Wide
noncomputable section

theorem cap_mono {j h y : ℝ} (hj : 0 < j) (hh : 0 < h) (hy : h < y) :
    cap h j < cap y j := by
  have hp := hh.trans hy
  unfold cap
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hy) (sq_pos_of_pos (add_pos zero_lt_one hj))]

theorem cap_distance (G : Geometry) :
    (G.h + G.j + 2 * G.s * G.h * G.j) < (2 + G.s * (G.h + G.j)) * cap G.y G.j := by
  have hp := G.hp
  have hj := G.jp
  have hs := G.sp
  rw [← div_lt_iff₀' (by positivity)]
  apply lt_trans _ (cap_mono hj hp G.hy)
  rw [cap,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr G.s1) (sq_pos_of_pos (sub_pos.mpr G.jh))]

/-- Product identities avoid unfolding the actual placements. -/
theorem distances {R S H J : ℝ} (G : Geometry) (hs : R * G.s = S)
    (hh : G.h * (H - S) = R) (hj : G.j * (J - S) = R) :
    G.h * G.j * (H + J) = R * (G.h + G.j + 2 * G.s * G.h * G.j) ∧
    G.h * G.j * (H * (J - S) + J * (H - S)) = R ^ 2 * (2 + G.s * (G.h + G.j)) := by
  have he : G.h*H = R+R*G.s*G.h := by rw [hs]; linarith only [hh]
  have hf : G.j*J = R+R*G.s*G.j := by rw [hs]; linarith only [hj]
  constructor
  · linear_combination G.j*he + G.h*hf
  · linear_combination G.h*H*hj + G.j*J*hh + R*he + R*hf

variable (U : Distances)

theorem target :
    (U.P.s + U.R / cap U.G.y U.G.j) * (U.P.h + U.P.j) < 2 * U.P.h * U.P.j := by
  let G := U.G
  have hp := cap_pos G.jp G.yp
  have ⟨he,hf⟩ := distances G U.s U.h U.j
  change (U.P.s+U.R/cap G.y G.j)*_ < _
  rw [add_mul,div_mul_eq_mul_div,← lt_sub_iff_add_lt',div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_left _ (mul_pos G.hp G.jp).le
  linear_combination (mul_lt_mul_of_pos_left (cap_distance G) (sq_pos_of_pos U.rp)) +
    U.R*he - (cap G.y G.j)*hf

theorem sharper {m q : ℝ} (hq : 0 < q) (h : 2 * m * U.P.h * U.P.j < q * (U.P.h + U.P.j)) :
    m * (U.P.s + U.R / cap U.G.y U.G.j) < q := by
  have hs := U.P.wp.trans U.P.ws
  have hh := U.P.wp.trans U.P.wh
  have hj := U.P.wp.trans U.P.wj
  rcases le_or_gt m 0 with hm | hm
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hm
      (add_pos hs (div_pos U.rp (cap_pos U.G.jp U.G.yp))).le) hq
  apply lt_of_mul_lt_mul_right _ (add_pos hh hj).le
  linarith only [h,mul_lt_mul_of_pos_left (target U) hm]

private theorem scalar (L : SPR.N8.Twin.Pair) {R s z : ℝ} (hr : 0 < R) (hm : R < s)
    (hz : 0 < z) (h : L.m * (s + R / z) < L.p) :
    let e := R*(L.m-s)/L.val s
    0 < L.val s ∧ -1 < e ∧ e < z ∧ R ^ 2 / L.val s < z + (z - 1) * e := by
  have hs := hr.trans hm
  have hd := div_pos hr hz
  have h₁ : L.m*s < L.p := by
    rcases le_or_gt L.m 0 with he | he
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg he hs.le) L.pp
    exact (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hd) he).trans h
  have h₂ : (R/z)*(L.m-s) < L.val s := by
    unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
    rcases le_or_gt L.m (s+R/z) with he | he
    · linarith only [h,mul_le_mul_of_nonneg_left he hs.le]
    have hh : 0 < L.m-s := by linarith only [he,hd]
    linarith only [L.bound (hs.trans (lt_add_of_pos_right _ hd) |>.trans he).le,
      mul_pos hh (sub_pos.mpr he)]
  have hv : 0 < L.val s := by
    rcases le_or_gt L.m s with he | he
    · unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
      linarith only [h₁,mul_le_mul_of_nonneg_right he hs.le]
    exact (mul_pos hd (sub_pos.mpr he)).trans h₂
  let e := R*(L.m-s)/L.val s
  have he : -R/s < e := by
    unfold e
    rw [div_lt_div_iff₀ hs hv]
    unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
    linarith only [mul_pos hr (sub_pos.mpr h₁)]
  have hy : e < z := by
    rwa [div_mul_eq_mul_div,div_lt_iff₀ hz,mul_comm (L.val s),← div_lt_iff₀ hv] at h₂
  refine ⟨hv,lt_trans (by rw [lt_div_iff₀ hs]; linarith only [hm]) he,hy,?_⟩
  have hu := (div_lt_one hs).mpr hm
  have hx : R^2/L.val s < R/s*z+(z-R/s)*e := by
    unfold e
    rw [mul_add,← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ hz] at h
    field_simp
    unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
    linarith only [h]
  exact hx.trans (by linarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hy)])

namespace Stage
variable (B : Stage)

theorem normalized :
    let e := B.R*(B.J.m-B.P.s)/B.J.val B.P.s
    let z := cap B.G.y B.G.j
    0 < B.J.val B.P.s ∧ -1 < e ∧ e < z ∧ B.R ^ 2 / B.J.val B.P.s < z + (z - 1) * e :=
  scalar B.J B.rp (sub_lt_self _ B.P.rp) (cap_pos B.G.jp B.G.yp)
    (sharper B.toDistances B.J.pp B.radius)

theorem pos : 0 < B.J.val B.P.s := B.normalized.1
def main : Shape B.G :=
  ⟨B.R * (B.J.m - B.P.s) / B.J.val B.P.s, _, div_pos (sq_pos_of_pos B.rp) B.pos⟩

theorem tight :
    B.main.Tight := by
  obtain ⟨_, h₁, h₂, h₃⟩ := B.normalized
  exact ⟨h₁, h₂, h₃⟩

theorem scaled (t : ℝ) :
    B.J.val (B.P.s + B.R * t) = B.J.val B.P.s * B.main.f t := by
  have hp := B.pos
  unfold main Shape.f
  dsimp only
  field_simp
  unfold SPR.N8.Twin.Pair.val SPR.N8.Twin.quad
  ring

end Stage

end
end SPR.N9.Wide
