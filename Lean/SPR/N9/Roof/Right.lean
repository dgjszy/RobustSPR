import SPR.N9.Roof.Windows

/-!
# Right window with affine ratio included in the fourth weak root
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

omit p in
theorem step_price {μ : ℝ} (hm : 0 ≤ μ) :
    (1+F.s*P.G*(-μ)) * (1+F.s*(F.L/P.G)*(-μ)) ≤
      (1+F.s*(-μ))*(1+F.s*F.L*(-μ)) := by
  have hs := F.sp
  have hg := P.gp
  have hl := P.gt.trans F.ltL
  field_simp
  linarith only [mul_nonneg (mul_nonneg hs.le hm)
    (mul_nonneg (sub_nonneg.mpr P.gt.le) (sub_nonneg.mpr hl.le))]

omit p in
theorem positive {μ : ℝ} (hm : 0 ≤ μ) (ht : μ < 1) :
    0 < (1+F.s*F.I*(-μ))*(1-F.k*(-μ))*(1+(-μ)) * F.right (-1) := by
  have hs := F.sp
  have hk := F.kp
  have ha := F.ap
  have h₁ := (mul_lt_of_lt_one_right hs F.it).trans F.st
  have h₂ := (mul_lt_of_lt_one_right hs F.Pt).trans F.st
  have h₃ := F.sr.trans F.ht
  have h₄ := F.rt
  simp only [Frame.right,mul_neg,mul_one,← sub_eq_add_neg,sub_neg_eq_add]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr
    ((mul_le_of_le_one_right (mul_pos hs F.IP).le ht.le).trans_lt h₁)) (by positivity))
    (sub_pos.mpr ht)) (mul_pos (mul_pos (mul_pos (sub_pos.mpr h₂) (by positivity))
    (sub_pos.mpr h₄)) (sub_pos.mpr h₃))

theorem window₀ (he : P.f * upper P.toLayout P.h < P.E.eval P.h)
    (μ : ℝ) (hm : 0 ≤ μ) (ht : μ < 1) :
    (1+F.s*F.I*(-μ))*(1-F.k*(-μ))*(1+(-μ))*(1+F.s*(F.L/P.G)*(-μ)) *
      F.right (-1) * (1 - F.s * F.O * μ) ^ 4 <
      F.square 1 (-μ) * (1 - F.s * F.O) ^ 4 := by
  have h₁ := neg_lt_neg ht
  have h₂ := (row (F := F) h₁.le).ne'
  have h₃ : F.k*(-μ) < 1 := (mul_nonpos_of_nonneg_of_nonpos F.kp.le
    (neg_nonpos.mpr hm)).trans_lt zero_lt_one
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ h₃
  have hx := P.from_h hu hv he
  rw [← p.toProjection.far_root] at hx
  have hq := p.pair_price h₁.le le_rfl (p.q_form (show 1+F.s*(-μ) ≠ 0 from h₂)) hx
  have hz := p.toProjection.scaled h₁.le
  have hw := p.toProjection.scaled (le_refl (-1))
  rw [mul_neg,← sub_eq_add_neg] at hz
  rw [mul_neg,mul_one,← sub_eq_add_neg] at hw
  rw [← mul_pow,← mul_pow,mul_comm (den F (-μ)) (arg _ _ _),mul_comm (den F (-1)),hz,hw,
    mul_pow,mul_pow] at hq
  have hs := F.sp
  have hg : 0 < 1 + F.s*P.G*(-μ) := by
    rw [mul_neg,← sub_eq_add_neg]
    exact sub_pos.mpr ((mul_le_of_le_one_right (mul_pos hs P.gp).le ht.le).trans_lt
      ((mul_lt_of_lt_one_right hs P.gt).trans F.st))
  have hb := mul_le_mul_of_nonneg_right (step_price (F := F) (P := P) hm) (mul_nonneg
    (positive (F := F) hm ht).le (show 0 ≤ (1-F.s*F.O*μ)^4 by positivity))
  apply lt_of_mul_lt_mul_left _ hg.le
  refine lt_of_le_of_lt (le_trans (le_of_eq (by ac_rfl)) hb) ?_
  apply lt_of_mul_lt_mul_left _ (pow_pos P.dp 4).le
  unfold Frame.left den at hq
  convert hq using 1 <;> ring
end View
end
end SPR.N9.Roof

