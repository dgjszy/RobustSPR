import SPR.N8.Limits445.Origin

/-!
# Bounding both signs of the quadratic before imposing a lower threshold
-/

namespace SPR.N8.Limits445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (A : Physical.Valid B) (L : End B)

theorem F2 (P : Profile) : P.G.F ≤ 2 := by
  have hd : 1 ≤ P.G.i / P.G.b := (one_le_div P.G.bp).mpr P.G.bi.le
  have h : P.G.alpha ≤ 1 := sub_le_self _ (div_pos
    (mul_pos (sub_pos.mpr P.G.wi) P.G.yp) (add_pos zero_lt_one (mul_pos P.G.wp P.G.yp))).le
  have hh := (div_le_one (zero_lt_one.trans_le hd)).mpr (h.trans hd)
  exact P.early.slope.le.trans (by
    linarith only [mul_le_mul_of_nonneg_left hh P.early.μp.le, P.G.mu1])

theorem U2 (P : Profile) : P.G.U ≤ 2 := by
  have hh := mul_le_mul_of_nonneg_right (F2 P) P.G.bp.le
  rw [Geometry.F, div_mul_cancel₀ _ P.G.bp.ne'] at hh
  linarith only [hh, P.G.b1]

theorem lateCap {P : Profile} (h : P.Z₁ ≤ 6) : P.late ≤ 6 := by
  have hh : P.adjust ≤ 1 := (mix_lt P.G.i1 P.M1).le
  have he := (mul_le_of_le_one_right P.Z₁_nn hh).trans h
  rw [Profile.late, div_le_iff₀ P.den_pos]
  linarith only [he, mul_pos P.rpos P.dist_pos]

include H L

theorem boundV : B.profile.V ≤ 25 := by
  let P := B.profile
  have hh : P.Z₁ ≤ 6 := by
    linarith only [L.trace.fallback, P.G.tpos]
  have hs : P.lam₀ ≤ 4 / 3 := by linarith only [multiplier H]
  have hm : P.M + P.G.U ≤ 3 := by linarith only [P.M1, U2 P]
  have ht := mul_le_mul (mul_le_mul hs (lateCap hh) P.late_nn (by norm_num)) hm
    (add_pos P.Mp P.G.Up).le (by norm_num)
  have hu := P.terminal.trans ht
  have hg : P.U < P.M := P.Un.trans P.nM
  unfold Profile.residual at hu
  change P.V ≤ 25
  linarith only [hu, mul_lt_mul_of_pos_left hg P.Mp,
    mul_lt_of_lt_one_right P.Mp P.M1, P.M1]

theorem signed : -5 ≤ B.profile.U := by
  nlinarith only [boundV H L, B.profile.variance]

end
end SPR.N8.Limits445
