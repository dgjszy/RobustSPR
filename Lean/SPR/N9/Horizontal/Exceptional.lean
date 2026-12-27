import SPR.N9.Horizontal.Size

/-!
# The terminal rate and the central reading control the late quadratic
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)

open Tilt

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


theorem bad_lifts (S : Tilt.Split p) (hf : phi S.B L.y L.a < 0) :
    S.g L.c < (2 * (L.c - L.a) + (L.u - L.c)) * S.rate L.c ∧
      1 / L.y + 8 / (3 * (L.y - L.a)) < p.derivative.eval L.y / p.eval L.y := by
  have hu := L.ab.trans L.bu
  have hy := L.uv.trans (L.vx₅.trans L.xy₅)
  have ha : 0 < L.a := L.low.pos
  have hs := S.bad_rates ha hu hy L.yj (h.pos (L.one_pos L.low)) hf h.initial_rate
  exact ⟨S.bad_growth ha L.ac hu hs.1,S.bad_end ha L.ay₅ (h.pos L.y_pos) hf hs.2⟩

theorem distance (S : Tilt.Split p) (hf : phi S.B L.y L.a < 0) :
    (L.y - L.c) * (2 * (L.y - L.c) + 6 * L.c) <
      (L.d - L.c) * (5 * (L.y - L.c) + 9 * L.c) := by
  have ha : 0 < L.a := L.low.pos
  apply terminal (L.rp.trans L.rc) (sub_pos.mpr L.cd) (sub_lt_sub_right L.dy₅ _)
    (sub_pos.mpr L.cu) (sub_lt_sub_right L.uv _) (sub_lt_sub_right L.vd _)
    (sub_pos.mpr L.ac) (sub_lt_self _ ha)
  simp only [sub_add_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_right]
  linarith only [(h.bad_lifts S hf).2,h.right_rate]

theorem big_radius (S : Tilt.Split p) (hf : phi S.B L.y L.a < 0) :
    (L.y - L.c) ^ 2 ≤ S.B.val L.c := by
  have ha : 0 < L.a := L.low.pos
  have hy := (between ha L.ay₅ hf).2
  have hc := L.rp.trans L.rc
  have h₁ := sub_pos.mpr L.ac
  have h₂ := sub_pos.mpr L.cu
  have h₃ := sub_pos.mpr L.cy₅
  have h₄ : 0 < 2*(L.c-L.a)+(L.u-L.c) := by positivity
  have he := (h.bad_lifts S hf).1.trans (mul_lt_mul_of_pos_left (h.rate_cap S hy) h₄)
  have h₅ := L.A_pos
  have hg := (S.above hc (h.pos (L.pos_c true))).1
  have hs : S.g L.c < (2*L.c+(L.y-L.c))*L.A := by
    refine he.trans (mul_lt_mul_of_pos_right ?_ h₅)
    linarith only [ha,L.uv,L.vx₅,L.xy₅]
  by_contra! hb
  apply barrier hc h₃ (sub_pos.mpr L.cd) (sub_lt_sub_right (L.dh.trans L.hx) _)
    (h.big_j S hy) (h.distance S hf)
  apply (mul_lt_mul_iff_right₀ h₅).mp
  have hp := h.center_cost
  rw [S.at_point hc] at hp
  have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hb hg) hc
  have hn := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hs (sq_pos_of_pos h₃)) hc
  rw [mul_assoc L.c] at hp
  exact (hp.trans (hm.trans hn)).trans_eq (by ring)

end Residual


end
end SPR.N9.Crown.Layout


