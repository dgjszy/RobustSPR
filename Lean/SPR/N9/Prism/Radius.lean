import SPR.N9.Prism.Centers
import SPR.N9.Tilt.Against
import SPR.N9.Tilt.Late

/-!
# Two signs for the second quadratic, obtained from the physical endpoint jets
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio Prism

noncomputable section

variable (L : Layout 5)

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

open Tilt

theorem rate_limit (S : Prism.Split p) : S.rate L.c < L.A := by
  have hh : p.coeff 4 ≤ L.intercept := by rw [h.top]; exact sub_le_self _ (L.charge_nn 4)
  refine lt_trans ?_ (hh.trans_lt L.intercept_lt)
  unfold Prism.Split.rate
  exact mul_lt_of_lt_one_right S.qp (sub_lt_self _ (div_pos S.A.pp (sq_pos_of_pos L.cp)))

theorem bad_lifts (S : Prism.Split p) (hf : phi S.B L.y L.a < 0) :
    S.g L.c < (2 * (L.c - L.a) + (L.u - L.c)) * S.rate L.c ∧
      1 / L.y + 8 / (3 * (L.y - L.a)) < p.derivative.eval L.y / p.eval L.y := by
  have hu := L.ab.trans L.bu
  have hy := L.uv.trans (L.vx₅.trans L.xy₅)
  have ha : 0 < L.a := L.low.pos
  have hs := S.bad_rates ha hu hy L.yj (h.pos (L.one_pos L.low)) hf h.initial_rate
  exact ⟨S.bad_growth ha L.ac hu hs.1,S.bad_end ha L.ay₅ (h.pos L.y_pos) hf hs.2⟩

theorem distance (S : Prism.Split p) (hf : phi S.B L.y L.a < 0) :
    (L.y - L.c) * (2 * (L.y - L.c) + 6 * L.c) <
      (L.d - L.c) * (5 * (L.y - L.c) + 9 * L.c) := by
  have ha : 0 < L.a := L.low.pos
  apply terminal (L.cp) (sub_pos.mpr L.cd) (sub_lt_sub_right L.dy₅ _)
    (sub_pos.mpr L.cu) (sub_lt_sub_right L.uv _) (sub_lt_sub_right L.vd _)
    (sub_pos.mpr L.ac) (sub_lt_self _ ha)
  simp only [sub_add_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_right]
  linarith only [(h.bad_lifts S hf).2,h.right_rate]

theorem big_radius (S : Prism.Split p) (hf : phi S.B L.y L.a < 0) :
    (L.y - L.c) ^ 2 ≤ S.B.val L.c := by
  have ha : 0 < L.a := L.low.pos
  have hy := (between ha L.ay₅ hf).2
  have hc := L.cp
  have h₁ := sub_pos.mpr L.ac
  have h₂ := sub_pos.mpr L.cu
  have h₃ := sub_pos.mpr L.cy₅
  have h₄ : 0 < 2*(L.c-L.a)+(L.u-L.c) := by positivity
  have he := (h.bad_lifts S hf).1.trans (mul_lt_mul_of_pos_left (h.rate_limit S) h₄)
  have h₅ := L.A_pos
  have hg := (S.above hc (h.pos (L.pos_c true))).1
  have hs : S.g L.c < (2*L.c+(L.y-L.c))*L.A := by
    refine he.trans (mul_lt_mul_of_pos_right ?_ h₅)
    linarith only [ha,L.uv,L.vx₅,L.xy₅]
  by_contra! hb
  apply barrier hc h₃ (sub_pos.mpr L.cd) (sub_lt_sub_right (L.dh.trans L.hx) _)
    (h.far_end S hy) (h.distance S hf)
  apply (mul_lt_mul_iff_right₀ h₅).mp
  have hp := h.center_cost
  rw [S.at_point hc] at hp
  have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hb hg) hc
  have hn := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hs (sq_pos_of_pos h₃)) hc
  rw [mul_assoc L.c] at hp
  exact (hp.trans (hm.trans hn)).trans_eq (by ring)

theorem second (S : Prism.Split p) :
    (L.y - L.d) ^ 2 * S.B.val L.c < (L.y - L.c) ^ 2 * S.B.val L.d ∧
    0 ≤ (S.B.m - L.b) * (S.B.m - L.d) + S.B.p - S.B.m ^ 2 := by
  have ha : 0 < L.a := L.low.pos
  have hh : L.c-L.b < L.y-L.c := by linarith only [L.ordered_sum,L.xy₅,L.cu,L.uv]
  refine ⟨?_,disk_bound ha L.ab L.bc L.cd L.dy₅ hh (h.big_radius S)⟩
  have he : Tilt.late S.B L.y L.c < Tilt.late S.B L.y L.d := by
    rcases le_or_gt 0 (phi S.B L.y L.a) with hf|hf
    · exact late_strict ha L.ac L.cd L.dy₅ hf
        (S.above L.last.pos (h.pos L.y_pos)).2
    exact late_center ha L.ac L.cd L.dy₅ hf (h.big_radius S hf)
  rw [Tilt.late,Tilt.late,div_lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr L.cy₅))
    (sq_pos_of_pos (sub_pos.mpr L.dy₅))] at he
  linarith only [he]


end Residual

end
end SPR.N9.Short.Layout

