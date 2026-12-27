import SPR.N9.Prism.Transform
import SPR.N8.Horizontal.Intervals
import SPR.N8.Horizontal.Cancel

/-!
# The physical cost at the second and third even roots
-/

namespace SPR.N9.Prism

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal

open Chord Middle

namespace Model

variable {S Q : ℝ[X]} (P : Model S Q)

theorem even_pos {t : ℝ} (hs : P.s < t) (hh : t < P.h) : 0 < even P.toLayout t := by
  have hr := ((P.ra.trans P.ac).trans (P.cv.trans P.vs)).trans hs
  have hl := hh.trans (P.hw.trans (P.wy.trans (P.yj.trans P.jl)))
  exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hr)
    (sub_neg.mpr hs)) (sub_pos.mpr hh)) (sub_pos.mpr hl)

theorem from_s {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.f * upper P.toLayout P.s < P.E.eval P.s) :
    P.p * P.f * even P.toLayout t * upper P.toLayout P.s < S.eval t := by
  have hp := P.vp.trans P.vs
  have hi := h.trans_le (P.ew.mono hp.le hs.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos P.pp (P.even_pos hs hh))
  apply lt_of_lt_of_le _ (P.lower₁ _ (hp.trans hs))
  convert hx using 1
  ac_rfl

theorem from_h {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.f * upper P.toLayout P.h < P.E.eval P.h) :
    P.p * P.f * even P.toLayout t * upper P.toLayout P.h * t ^ 4 < Q.eval t * P.h ^ 4 := by
  have hp := (P.vp.trans P.vs).trans hs
  have hi := (mul_lt_mul_of_pos_right h (pow_pos hp 4)).trans_le
    (Infinity.growth P.ew.degree P.ew.coeff hp.le hh.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos P.pp (P.even_pos hs hh))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (P.lower₀ _ hp)
    (pow_nonneg (hp.trans hh).le 4))
  convert hx using 1 <;> ac_rfl

end Model

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem pair_price {z t m n r v : ℝ} (hz : -1 ≤ z) (ht : -1 ≤ t)
    (hv : den F z ^ 8 * r = Q.eval P.d * v)
    (he : P.p * P.f * even P.toLayout (arg P.toLayout F z) *
      upper P.toLayout (arg P.toLayout F t) * m < r * n) :
    F.left z * F.right t * (den F z ^ 4 * m) < v * (den F t ^ 4 * n) := by
  have h₁ := row (F := F) hz
  have h₂ := row (F := F) ht
  have hx : den F z^4*even P.toLayout (arg P.toLayout F z) =
      even P.toLayout P.d*F.left z := by
    simpa only [Form,weak,Frame.left,den,arg,one_mul] using
      p.toProjection.weak_form (show 1+F.s*z ≠ 0 from h₁.ne')
  have hy : den F t^4*upper P.toLayout (arg P.toLayout F t) =
      upper P.toLayout P.d*F.right t :=
    p.toProjection.actual_form (show 1+F.s*t ≠ 0 from h₂.ne')
  exact scale_window h₁ h₂ P.pos_d hx hy P.at_d hv he

theorem window₁ (he : P.f * upper P.toLayout P.s < P.E.eval P.s)
    (z : ℝ) (hz : 0 ≤ z) (ht : F.k * z < 1) :
    F.left z * F.right (1 / F.k) * (1 + F.s * z) ^ 4 <
      F.ceiling 1 z * (1 + F.s * (1 / F.k)) ^ 4 := by
  have h₁ := neg_one_lt_zero.trans_le hz
  have h₂ := neg_one_lt_zero.trans (one_div_pos.mpr F.kp)
  have hp := (row (F := F) h₁.le).ne'
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ ht
  have hx := P.from_s hu hv he
  rw [← p.toProjection.near_root] at hx
  have hq := p.pair_price (m := 1) (n := 1) h₁.le h₂.le (p.s_form (show 1+F.s*z ≠ 0 from hp))
    (by simpa only [mul_one] using! hx)
  simp only [mul_one,den] at hq
  exact hq.trans_le (mul_le_mul_of_nonneg_right (C.ceiling zero_le_one hz) (by positivity))

theorem window₀ (he : P.f * upper P.toLayout P.h < P.E.eval P.h)
    (μ : ℝ) (hm : 0 ≤ μ) (ht : μ < 1) :
    F.left (-μ) * F.right (-1) * (1 - F.s * F.O * μ) ^ 4 <
      F.square 1 (-μ) * (1 - F.s * F.O) ^ 4 := by
  have h₁ := neg_lt_neg ht
  have h₂ := (row (F := F) h₁.le).ne'
  have h₃ : F.k*(-μ) < 1 := (mul_nonpos_of_nonneg_of_nonpos F.kp.le
    (neg_nonpos.mpr hm)).trans_lt zero_lt_one
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ h₃
  have hx := P.from_h hu hv he
  rw [← p.toProjection.far_root] at hx
  have hq := p.pair_price h₁.le le_rfl (p.q_form (show 1+F.s*(-μ) ≠ 0 from h₂)) hx
  rw [← mul_pow,← mul_pow,mul_comm (den F (-μ)),mul_comm (den F (-1)),
    p.toProjection.scaled h₁.le,p.toProjection.scaled le_rfl,mul_neg,mul_neg,mul_one,
    ← sub_eq_add_neg,← sub_eq_add_neg,mul_pow,mul_pow] at hq
  apply lt_of_mul_lt_mul_left _ (pow_pos P.dp 4).le
  convert hq using 1 <;> simp only [mul_assoc,mul_comm]

end View

end
end SPR.N9.Prism

