import SPR.N9.Horizontal.Exceptional
import SPR.N9.Tilt.Lift

/-!
# The same six readings in both genuine orientations
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)

open Tilt

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h


open SPR.N8.Head

theorem first_rise : N p L.y L.a / L.a * (L.u - L.a) <
    N p L.y L.b / L.b * (L.u - L.b) := by
  have he := h.rising_five
  have ha : 0 < L.a := L.low.pos
  have hb : 0 < L.b := L.high.pos
  have hl := L.bc.trans L.cl
  have hf := L.bc.trans L.cζ
  have hr := L.ra.trans L.ab
  have h₁ := sub_pos.mpr L.ay₅
  have h₂ := sub_pos.mpr L.by₅
  have h₃ := sub_pos.mpr L.ra
  have h₄ := sub_pos.mpr hr
  have hy := L.yj.trans L.jl
  have hy' := L.yj.trans L.jζ
  let f := fun x ↦ (x-L.r)/x * ((L.l-x)/(L.y-x)) * ((L.ζ-x)/(L.y-x))
  have eq (x : ℝ) (hx : 0 < x) (h₅ : L.r < x) (h₆ : x < L.y) :
      N p L.y x / x * (L.u-x) = value p L.r L.l L.ζ x * (L.u-x) * f x := by
    have := sub_pos.mpr (h₆.trans hy)
    have := sub_pos.mpr (h₆.trans hy')
    have := sub_pos.mpr h₆
    have := sub_pos.mpr h₅
    unfold N value f
    field_simp
  have hm : 0 < f L.a := by
    have := sub_pos.mpr (L.ab.trans hl)
    have := sub_pos.mpr (L.ab.trans hf)
    unfold f
    positivity
  have hp : f L.a ≤ f L.b := by
    have h₅ := sub_pos.mpr (L.ab.trans hl)
    have h₆ := sub_pos.mpr (L.ab.trans hf)
    have h₇ := sub_pos.mpr hl
    have h₈ := sub_pos.mpr hf
    have hh {z : ℝ} (ht : L.y < z) : (z-L.a)/(L.y-L.a) ≤ (z-L.b)/(L.y-L.b) := by
      rw [div_le_div_iff₀ h₁ h₂]
      linarith only [mul_pos (sub_pos.mpr L.ab) (sub_pos.mpr ht)]
    have hi : (L.a-L.r)/L.a ≤ (L.b-L.r)/L.b := by
      rw [div_le_div_iff₀ ha hb]
      linarith only [mul_pos L.rp (sub_pos.mpr L.ab)]
    unfold f
    exact mul_le_mul (mul_le_mul hi (hh hy) (by positivity) (by positivity))
      (hh hy') (by positivity) (by positivity)
  rw [eq L.a ha L.ra L.ay₅,eq L.b hb hr L.by₅]
  exact (mul_lt_mul_of_pos_right he hm).trans_le (mul_le_mul_of_nonneg_left hp
    (mul_pos (h.positive_five hr hl hf (L.one_pos L.high)) (sub_pos.mpr L.bu)).le)

theorem lift (S : Tilt.Split p) : ∃ M, Lift p L.y L.c L.d M ∧ M + (L.d - L.c) < L.delta := by
  have ha : 0 < L.a := L.low.pos
  have hp := h.pos (L.one_pos L.low)
  have hc := L.rp.trans L.rc
  have hl := S.first_center ha hp h.start_rate
  rcases le_or_gt 0 (phi S.B L.y L.a) with hf|hf
  · refine ⟨_,from_chord ha L.ab L.bc L.cu L.cd L.dy₅ (S.rise ha L.ay₅ hl hf)
      (div_pos hp (sq_pos_of_pos (sub_pos.mpr L.ay₅))) h.first_rise, L.delta_normal⟩
  have ht := h.big_j S (between ha L.ay₅ hf).2
  have hu := sub_pos.mpr L.cu
  have hh := sub_pos.mpr L.ac
  refine ⟨_,S.from_rate hc L.cd (add_pos (mul_pos (by norm_num) hh) hu)
    (h.pos (L.pos_c true)) (h.bad_lifts S hf).1
    (late_center ha L.ac L.cd L.dy₅ hf (h.big_radius S hf)),?_⟩
  linarith only [ht,L.delta_lift,L.uv,L.bc,L.xy₅,ha,L.ac]

theorem second (S : Tilt.Split p) :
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
end SPR.N9.Crown.Layout


