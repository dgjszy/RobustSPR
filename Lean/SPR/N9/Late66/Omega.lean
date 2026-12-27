import SPR.N9.Late66.Unit

/-!
# Ordering the two true poles above the height threshold
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open Twin66.Gaps Short66
variable {G : Gaps} (S : Source G)

include S

theorem two_w : 2*G.w < 1 := (wfree S).trans (free_lt S)

theorem iql : G.i+G.q < G.ℓ := by
  linarith only [S.price,G.gp,div_pos G.sp G.vp,G.iw]

theorem a_bound : 1/G.ω+(G.q-G.i) < 1/G.Y := by
  have hh : G.a + G.R*(G.q-G.i) < 1 := by
    linarith only [gain S.toCoeffs,mul_nonneg G.vp.le G.Bp]
  apply lt_trans _ (one_div_lt_one_div_of_lt G.yp (yR S.toCoeffs))
  rw [lt_div_iff₀ G.Rp]
  have he : 1/G.ω*G.R = G.a := by
    rw [Gaps.R]
    have := G.op₀
    field_simp
  linarith only [he,hh]

theorem q_omega (ht : 5 ≤ 7*G.H) : G.q < G.ω := by
  have hy := (clip_lower S .seven (by norm_num [threshold,rank]; linarith only [ht])).trans
    (clip_Y _)
  norm_num [rank] at hy
  rw [div_le_iff₀ (by linarith only [G.l1] : 0 < 14-5*G.ℓ)] at hy
  have he : 1/G.Y ≤ 14/5-G.ℓ := (div_le_iff₀ G.yp).mpr (by linarith only [hy])
  have hh : 1/G.ω < 14/5-2*G.q := by
    linarith only [he,a_bound S,iql S]
  have hz : G.q*(1/G.ω) < 1 := by
    linarith only [mul_lt_mul_of_pos_left hh G.qp,sq_nonneg (10*G.q-7)]
  rwa [mul_one_div,div_lt_one G.op₀] at hz

end
end SPR.N9.Late66
