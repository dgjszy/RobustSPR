import SPR.N9.SingleTangent.Even

/-!
# The tangent contribution survives both ordinary volume comparisons
-/
noncomputable section
namespace SPR.N9.SingleTangent
open SingleScale SPR.N8
variable (C : Pole44.Chart)

private theorem left {u t : ℝ} (ht : C.π < t) (hg : t < C.γ)
    (hp : 0 < u) (he : u * (C.F true).eval C.τ < (C.F true).eval t) :
    u * ((C.a - C.τ) * (C.w - C.τ) * (C.γ - C.τ) * (C.δ - C.τ)) <
      (t - C.a) * (t - C.w) * (C.γ - t) * (C.δ - t) := by
  rw [C.far C.τ,C.evalF1 t,← neg_sub C.γ t,← neg_sub C.δ t,mul_left_comm u] at he
  simp only [neg_mul,mul_neg,neg_neg] at he
  replace he := (mul_lt_mul_iff_right₀ (C.lp _ _)).mp he
  have hv := C.τw.trans (C.wπ.trans ht)
  have ha := sub_pos.mpr C.τa
  have hr := sub_pos.mpr (C.τa.trans C.aρ)
  have hw := sub_pos.mpr C.τw
  have hh := sub_pos.mpr (C.wπ.trans ht)
  have hd := sub_pos.mpr ((hv.trans hg).trans C.γδ)
  have hk := sub_pos.mpr (hv.trans hg)
  have hf := mul_lt_mul (sub_lt_sub_right C.aρ C.τ)
    (sub_le_sub_right C.wπ.le C.τ) hw hr.le
  have hu := mul_lt_mul (sub_lt_sub_left C.aρ t)
    (sub_le_sub_left C.wπ.le t) (sub_pos.mpr ht)
    (sub_pos.mpr (C.aρ.trans (C.ρc.trans (C.cw.trans (C.wπ.trans ht))))).le
  exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hf hk) hd) hp).trans
    (he.trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hu (sub_pos.mpr hg))
      (sub_pos.mpr (hg.trans C.γδ))))

theorem volume {t g : ℝ} (ht : C.π < t) (hg : t < C.γ) (hh : C.γ < g)
    (he : (1 + (t - C.τ) * slope C) * (C.F true).eval C.τ < (C.F true).eval t) :
    (C.a - C.τ + fee C * (t - C.τ)) * (C.w - C.τ) * (g - C.τ) * (C.δ - C.τ) <
      (t - C.a) * (t - C.w) * (g - t) * (C.δ - t) := by
  have hu := C.τw.trans (C.wπ.trans ht)
  have ha := C.aρ.trans (C.ρc.trans (C.cw.trans (C.wπ.trans ht)))
  have hp := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_pos.mpr hu).le (slope_nonneg C))
  have hv := mul_lt_mul_of_pos_right (left C ht hg hp he) (sub_pos.mpr ((hu.trans hg).trans hh))
  have hm := mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr (C.wπ.trans ht)))
    (sub_pos.mpr (hg.trans C.γδ))
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr (hu.trans hg))).mp
  unfold fee
  linarith only [hv,mul_pos hm (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hh))]

theorem translated {t g : ℝ} (ht : C.π < t) (hg : t < C.γ) (hh : C.γ < g)
    (he : (1 + (t - C.τ) * slope C) * (C.F true).eval C.τ < (C.F true).eval t) :
    rel C C.a + fee C * rel C t < (rel C t - rel C C.a) * (rel C t - 1)*
      ((rel C g - rel C t) / rel C g) * ((rel C C.δ - rel C t) / rel C C.δ) := by
  have hx := (C.τw.trans (C.wπ.trans ht)).trans hg
  have h₁ := sub_pos.mpr C.τw
  have h₂ := sub_pos.mpr (hx.trans hh)
  have h₃ := sub_pos.mpr (hx.trans C.γδ)
  rw [pair_eq,pair_eq,← fourth C,diff,diff,rel,rel]
  field_simp
  linarith only [volume C ht hg hh he]

end SPR.N9.SingleTangent
end
