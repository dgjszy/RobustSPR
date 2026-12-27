import SPR.N5.Proper.Normalize

/-!
# Strict inclusion at every nonzero frequency

Subtract (u / v) times the value at the constructed contact v.
The quadratic has the same constant and top coefficients after
this subtraction, and its new roots have the old product.
-/

namespace SPR.N5.Proper.Cuts

open Polynomial General General.WideBoxes General.RadiusBound

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (fixed : K.lower 0 = K.upper 0)

/-- The even axis in units of the lower quartic coefficient. -/
theorem even_inside {a : ℝ[X]} (ha : K.Contains a) {u : ℝ} (hu : 0 < u) :
    let t := u / S.l
    let F := S.frame fixed
    let e := (evenAxis a).eval u / (K.lower 4 * S.l^2)
    (t - F.p) * (t - F.z) < e ∧ e < F.A * ((t - 1) * (t - F.x)) := by
  have h₁ := S.hl
  have h₂ := S.hr
  have h₃ := K.positive 4
  have h₄ := upper_pos K 4
  have hm := mul_pos h₃ (sq_pos_of_pos h₁)
  have hl : (u / S.l - (S.frame fixed).p) * (u / S.l - (S.frame fixed).z) *
      (K.lower 4 * S.l^2) = el K u - u / S.r * el K S.r := by
    simp only [frame, el, edge]
    field_simp
    ring
  have hh : (S.frame fixed).A * ((u / S.l - 1) * (u / S.l - (S.frame fixed).x)) *
      (K.lower 4 * S.l^2) = eu K u - u / S.l * eu K S.l := by
    simp only [frame, eu, edge]
    field_simp
    ring
  dsimp only
  rw [lt_div_iff₀ hm, div_lt_iff₀ hm, hl, hh]
  exact ⟨(sub_lt_self _ (mul_pos (div_pos hu h₂) S.el_pos)).trans_le
    (even_range ha hu.le).1, (even_range ha hu.le).2.trans_lt
      (by linarith only [mul_neg_of_pos_of_neg (div_pos hu h₁) S.eu_neg])⟩

/-- The odd axis in units of the lower quintic coefficient. -/
theorem odd_inside {a : ℝ[X]} (ha : K.Contains a) {u : ℝ} (hu : 0 < u) :
    let t := u / S.l
    let F := S.frame fixed
    let j := (oddAxis a).eval u / (K.lower 5 * S.l^2)
    (t - 1) * (t - F.q) < j ∧ j < F.B * ((t - F.c) * (t - F.z)) := by
  have h₁ := S.hl
  have h₂ := S.hr
  have h₃ := K.positive 5
  have h₄ := upper_pos K 5
  have hm := mul_pos h₃ (sq_pos_of_pos h₁)
  have hl : (u / S.l - 1) * (u / S.l - (S.frame fixed).q) *
      (K.lower 5 * S.l^2) = jl K u - u / S.l * jl K S.l := by
    simp only [frame, jl, edge]
    field_simp
    ring
  have hh : (S.frame fixed).B * ((u / S.l - (S.frame fixed).c) * (u / S.l - (S.frame fixed).z)) *
      (K.lower 5 * S.l^2) = ju K u - u / S.r * ju K S.r := by
    simp only [frame, ju, edge]
    field_simp
    ring
  dsimp only
  rw [lt_div_iff₀ hm, div_lt_iff₀ hm, hl, hh]
  exact ⟨(sub_lt_self _ (mul_pos (div_pos hu h₁) S.jl_pos)).trans_le
    (odd_range ha hu.le).1, (odd_range ha hu.le).2.trans_lt
      (by linarith only [mul_neg_of_pos_of_neg (div_pos hu h₂) S.ju_neg])⟩

end
end SPR.N5.Proper.Cuts
