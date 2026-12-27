import SPR.N8.Limits445.Origin

/-!
# Bounding the contribution of the common slope to the first price
-/

namespace SPR.N8.Limits445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (A : Physical.Valid B) (L : End B)

theorem pitch (P : Profile) :
    P.G.P P.Q.σ ≤ 2 + P.G.t * P.Q.e := by
  have he : P.G.v * P.Q.σ =
      P.G.t * ((2 + P.G.y - P.G.j) / 2 + P.Q.e) := by
    have hy := P.G.yp
    rw [Geometry.v, Geometry.J, Shape.σ]
    field_simp
    ring
  have ht : P.G.t * (1 + P.G.y) < 1 := by
    have h := P.G.tj
    rw [Geometry.J, lt_div_iff₀ (add_pos zero_lt_one P.G.yp)] at h
    exact h
  rw [Geometry.P, he]
  linarith only [P.G.kl, ht, mul_pos P.G.tpos P.G.yp, mul_pos P.G.tpos P.G.jp]

theorem m1 (G : Geometry) : G.m ≤ 1 := by
  rw [← G.m_eq]
  exact sub_le_self _ (mul_pos (sub_pos.mpr G.b1) G.δp).le

theorem mψ (P : Profile) (he : P.G.b * P.Q.e ≤ 4) :
    P.G.m * P.G.ψ P.Q.σ ≤ 13 := by
  have hh : P.G.m * P.G.t = P.G.b * P.G.δ := by rw [mul_comm, ← P.G.m_eq, P.G.te]
  have hj : P.G.m * (P.G.t / P.G.i) ≤ 1 := by
    rw [← mul_div_assoc, hh, div_le_one P.G.ip]
    exact ((mul_lt_of_lt_one_right P.G.bp P.G.δ1).trans P.G.bi).le
  have hk : P.G.m * (P.G.t * P.Q.e) ≤ 4 := by
    rw [← mul_assoc, hh, mul_right_comm]
    linarith only [mul_le_mul_of_nonneg_right he P.G.δp.le, P.G.δ1]
  rw [Geometry.ψ, mul_max_of_nonneg _ _ P.G.mp.le, mul_zero, max_le_iff]
  exact ⟨by norm_num, by linarith only [hk, hj, m1 P.G, P.G.mp, mul_pos P.G.mp P.G.tpos,
    mul_le_mul_of_nonneg_left (pitch P) P.G.mp.le]⟩

include H A

theorem small_pitch (ha : 1 / 2 ≤ B.G.a) : B.G.b * B.Q.e ≤ 4 := by
  have hp := mul_pos B.G.ap B.G.Δp
  have hl := mul_le_mul ha (show 1 / 2 ≤ B.G.Δ by linarith only [delta H])
    (by norm_num) B.G.ap.le
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl, Physical.slope_bound B A]

end
end SPR.N8.Limits445
