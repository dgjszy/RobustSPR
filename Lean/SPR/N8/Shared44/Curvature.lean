import SPR.N8.Shared44.Harmonic

/-!
# The physical radius gives the strict slope and curvature bounds
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44

private theorem scalar (L : Twin.Pair) {R s z : ℝ} (hr : 0 < R) (hm : R < s)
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
    unfold Twin.Pair.val Twin.quad
    rcases le_or_gt L.m (s+R/z) with he | he
    · linarith only [h,mul_le_mul_of_nonneg_left he hs.le]
    have hh : 0 < L.m-s := by linarith only [he,hd]
    linarith only [L.bound (hs.trans (lt_add_of_pos_right _ hd) |>.trans he).le,
      mul_pos hh (sub_pos.mpr he)]
  have hv : 0 < L.val s := by
    rcases le_or_gt L.m s with he | he
    · unfold Twin.Pair.val Twin.quad
      linarith only [h₁,mul_le_mul_of_nonneg_right he hs.le]
    exact (mul_pos hd (sub_pos.mpr he)).trans h₂
  let e := R*(L.m-s)/L.val s
  have he : -R/s < e := by
    unfold e
    rw [div_lt_div_iff₀ hs hv]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_pos hr (sub_pos.mpr h₁)]
  have hy : e < z := by
    rwa [div_mul_eq_mul_div,div_lt_iff₀ hz,mul_comm (L.val s),← div_lt_iff₀ hv] at h₂
  refine ⟨hv,lt_trans (by rw [lt_div_iff₀ hs]; linarith only [hm]) he,hy,?_⟩
  have hu := (div_lt_one hs).mpr hm
  have hx : R^2/L.val s < R/s*z+(z-R/s)*e := by
    unfold e
    rw [mul_add,← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ hz] at h
    field_simp
    unfold Twin.Pair.val Twin.quad
    linarith only [h]
  exact hx.trans (by linarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hy)])

structure Basis extends Units where
  L : Twin.Pair
  pos : 0 < L.val P.s

namespace Basis

variable (B : Basis)

theorem normalized (hs : 2 * B.L.m * B.P.h * B.P.j < B.L.p * (B.P.h + B.P.j)) :
    let e := B.R*(B.L.m-B.P.s)/B.L.val B.P.s
    let z := cap B.G.y B.G.j
    0 < B.L.val B.P.s ∧ -1 < e ∧ e < z ∧ B.R ^ 2 / B.L.val B.P.s < z + (z - 1) * e :=
  scalar B.L B.rp (sub_lt_self _ B.P.rp) (cap_pos B.G.jp B.G.yp)
    (sharper B.toUnits B.L.pp hs)

def Q : Shape B.G :=
  ⟨B.R * (B.L.m - B.P.s) / B.L.val B.P.s, _, div_pos (sq_pos_of_pos B.rp) B.pos⟩

theorem tight (hs : 2 * B.L.m * B.P.h * B.P.j < B.L.p * (B.P.h + B.P.j)) :
    B.Q.Tight := by
  obtain ⟨_, h₁, h₂, h₃⟩ := B.normalized hs
  exact ⟨h₁, h₂, h₃⟩

theorem scaled (t : ℝ) :
    B.L.val (B.P.s + B.R * t) = B.L.val B.P.s * B.Q.f t := by
  have hp := B.pos
  unfold Q Shape.f
  dsimp only
  field_simp
  unfold Twin.Pair.val Twin.quad
  ring

end Basis

end
end SPR.N8.Shared44
