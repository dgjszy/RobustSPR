import SPR.N9.Summit.Envelope

/-!
# Remove the clamp before charging the fourth row
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin
namespace Scene
variable (U : Scene)

theorem near {p u c q z G M : ℝ} (hp : 0 < p) (hu : p < u) (hc : u < c)
    (hq : c < q) (hz : 0 ≤ z) (hl : z < p) (hg : 0 < G)
    (h : (u - z) * (q - u) * G < u * (c - u) * M) :
    G * (q - p) * (1 - z / p) < (c - p) * M := by
  have hp' := hp.trans hu
  have he := sub_pos.mpr (hu.trans hc)
  have ht : (p - z) / p ≤ (u - z) / u := by
    rw [div_le_div_iff₀ hp hp']
    linarith only [mul_nonneg hz (sub_pos.mpr hu).le]
  have hv : (q - p) / (c - p) < (q - u) / (c - u) := by
    rw [div_lt_div_iff₀ he (sub_pos.mpr hc)]
    linarith only [mul_pos (sub_pos.mpr hq) (sub_pos.mpr hu)]
  have hb := mul_lt_mul_of_pos_right
    ((mul_lt_mul_of_pos_left hv (div_pos (sub_pos.mpr hl) hp)).trans_le
      (mul_le_mul_of_nonneg_right ht (div_pos (sub_pos.mpr (hc.trans hq)) (sub_pos.mpr hc)).le)) hg
  have hk : (u - z) / u * ((q - u) / (c - u)) * G < M := by
    rw [div_mul_div_comm,div_mul_eq_mul_div,
      div_lt_iff₀ (mul_pos hp' (sub_pos.mpr hc)),mul_comm M]
    exact h
  have hh := hb.trans hk
  rw [← one_sub_div hp.ne',← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ he] at hh
  linarith only [hh]

variable (hh : 1 / 2 < 1 - U.P.H)

theorem tests : (U.pre hh).Tests := by
  have hx := U.P.xu.trans U.P.uc
  have hq := U.P.cb.trans U.P.be
  have hz := U.bound.trans_lt (sub_lt_sub_right U.P.sx 1)
  refine ⟨sub_lt_sub_right hx _,hz.trans (sub_lt_sub_right hx _),?_,?_⟩
  · refine ⟨U.P.U - 1,sub_lt_sub_right U.P.xu _,sub_lt_sub_right (U.P.uc.trans hq) _,?_⟩
    apply near (sub_pos.mpr U.P.x1) (sub_lt_sub_right U.P.xu 1)
      (sub_lt_sub_right U.P.uc 1) (sub_lt_sub_right hq 1) U.nonneg hz (U.pre hh).Gp
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact U.early hh
  refine ⟨U.P.b - 1,sub_lt_sub_right U.P.cb _,sub_lt_sub_right U.P.be _,?_⟩
  change (U.P.b - 1 - U.z) * (U.P.b - 1 - (U.P.X - 1)) <
    (U.P.b - 1 - (U.P.C - 1)) * (U.P.b - 1 + (1 - U.P.B)) * _
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sum]
  exact U.late hh

include hh in
theorem shift_one : 1 < U.w := by
  have hp : 0 < max 0 (U.w - 1) := (U.tests hh).positive
  exact sub_pos.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))

include hh in
theorem shift_eq : U.z = U.w - 1 := max_eq_right (sub_pos.mpr (U.shift_one hh)).le

end Scene
end
end SPR.N9.Summit
