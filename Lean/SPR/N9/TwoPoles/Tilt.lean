import SPR.N9.TwoPoles.Exact

/-!
# Strict growth after translating to the first weak root
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

theorem initial_pos {L : Twin.Pair} (h : C.Fact L) : 0 < L.val C.r := by
  have he := C.actual h C.r
  have hx : C.fiveLayout.X C.r = 0 := by
    change (C.r-C.r)*(C.s-C.r)*(C.h-C.r)*(C.l-C.r) = 0
    simp
  rw [hx,zero_mul,zero_add] at he
  have hr : 0 < C.fiveLayout.T C.r := mul_pos C.rp
    (mul_pos (mul_pos (sub_pos.mpr C.rc) (sub_pos.mpr (C.rc.trans C.cd))) (sub_pos.mpr C.rj))
  have hn := C.ry.trans (C.yh.trans C.hν)
  have hb := (C.rc.trans C.cd).trans (C.dx.trans C.xβ)
  have hg := mul_pos (mul_pos (sub_pos.mpr (C.ra.trans (C.aρ.trans C.ρη)))
    (sub_pos.mpr hb)) (sub_pos.mpr hn)
  have hp : 0 < C.fiveLayout.S L C.r := he.symm ▸ mul_pos hr (mul_pos (C.gp _) hg)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (sq_nonneg _)) (sq_nonneg _)

def tiltPrice (L : Twin.Pair) (t : ℝ) := L.val t / (t-C.r)^2

theorem rise_from_y {L : Twin.Pair} (h : C.Fact L)
    {a b : ℝ} (ha : C.y < a) (hb : C.j ≤ b) (hab : a < b) :
    C.tiltPrice L a < C.tiltPrice L b := by
  have h₁ := sub_pos.mpr (C.ry.trans ha)
  have h₂ := sub_pos.mpr (C.rj.trans_le hb)
  have he := add_lt_add_of_lt_of_le
    (one_div_lt_one_div_of_lt (sub_pos.mpr C.ry) (sub_lt_sub_right ha C.r))
    (one_div_le_one_div_of_le (sub_pos.mpr C.rj) (sub_le_sub_right hb C.r))
  have hg := (mul_lt_mul_of_pos_left he (C.initial_pos h)).trans_le (C.strong_harmonic h)
  rw [tiltPrice,tiltPrice,div_lt_div_iff₀ (by positivity) (by positivity)]
  field_simp at hg
  unfold Twin.Pair.val Twin.quad at *
  linear_combination (b-a)*hg

theorem over_mean {L : Twin.Pair} (h : C.Fact L) :
    L.val C.r < (L.m-C.r)*(C.j-C.r) := by
  have ht := one_div_lt_one_div_of_lt (sub_pos.mpr C.ry)
    (sub_lt_sub_right (C.yh.trans C.hj) C.r)
  have h₀ : L.val C.r * (2/(C.j-C.r)) < 2*(L.m-C.r) := by
    apply lt_of_lt_of_le _ (C.strong_harmonic h)
    apply mul_lt_mul_of_pos_left _ (C.initial_pos h)
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    exact add_lt_add_left ht _
  rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr C.rj)] at h₀
  linarith only [h₀]

end
end SPR.N9.Pole44.Chart
