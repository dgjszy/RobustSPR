import SPR.N9.SingleScale.Pressure
import SPR.N9.TwelveSingle.Separation

/-!
# Two readings of the same even width after the fourth contact
-/
noncomputable section
namespace SPR.N9.SingleScale
variable (C : Pole44.Chart)

theorem gain_x : (C.F true).eval C.τ < (C.F true).eval C.x := by
  have hx := C.iu.trans (C.uv.trans (C.vd.trans C.dx))
  have hk := C.xβ.trans C.βk
  have hn := hk.trans (C.kγ.trans (C.γδ.trans C.δn))
  have ha := C.ατ.trans (C.τi.trans hx)
  have hf : 0 < (C.F false).eval C.x := by
    rw [C.evalF0]
    exact mul_pos (C.lp _ _) (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx))
        (sub_neg.mpr hk)) (sub_neg.mpr hn))
  have hw : C.E.eval C.τ ≤ C.E.eval C.x :=
    (C.width true).mono C.τp.le (C.τi.trans hx).le
  rw [C.evalE C.x] at hw
  exact C.first_spend.trans_le (hw.trans (sub_le_self _ hf.le))

theorem volume {t g : ℝ} (ht : C.π < t) (hg : t < C.γ) (hh : C.γ < g)
    (hp : (C.F true).eval C.τ < (C.F true).eval t) :
    (C.a - C.τ) * (C.w - C.τ) * (g - C.τ) * (C.δ - C.τ) <
      (t - C.a) * (t - C.w) * (g - t) * (C.δ - t) := by
  rw [C.far C.τ, C.evalF1 t,← neg_sub C.γ t,← neg_sub C.δ t] at hp
  simp only [neg_mul,mul_neg,neg_neg] at hp
  replace hp := (mul_lt_mul_iff_right₀ (C.lp _ _)).mp hp
  have h₀ := C.τw.trans (C.wπ.trans ht)
  have h₁ := sub_pos.mpr (h₀.trans hg)
  have h₂ := sub_pos.mpr (hg.trans C.γδ)
  have h₃ := sub_pos.mpr C.τa
  have h₄ := sub_pos.mpr C.τw
  have h₅ := sub_pos.mpr (C.ρc.trans (C.cw.trans (C.wπ.trans ht)))
  have h₆ := sub_pos.mpr ht
  have h₇ := sub_pos.mpr hg
  have h₈ := sub_pos.mpr ((h₀.trans hg).trans C.γδ)
  have he := mul_lt_mul (sub_lt_sub_right C.aρ C.τ)
    (sub_le_sub_right C.wπ.le C.τ) h₄ (h₃.trans (sub_lt_sub_right C.aρ C.τ)).le
  have hv := mul_lt_mul (sub_lt_sub_left C.aρ t)
    (sub_le_sub_left C.wπ.le t) h₆ (h₅.trans (sub_lt_sub_left C.aρ t)).le
  have ha := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he h₁) h₈
  have hb := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hv h₇) h₂
  have hs := mul_lt_mul_of_pos_right (ha.trans (hp.trans hb))
    (sub_pos.mpr ((h₀.trans hg).trans hh))
  apply (mul_lt_mul_iff_left₀ h₁).mp
  linarith only [hs, mul_pos (mul_pos (mul_pos (sub_pos.mpr (C.aρ.trans
    (C.ρc.trans (C.cw.trans (C.wπ.trans ht))))) (sub_pos.mpr (C.wπ.trans ht))) h₂)
    (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr hh))]

theorem relative_volume {t g : ℝ} (ht : C.π < t) (hg : t < C.γ) (hh : C.γ < g)
    (hp : (C.F true).eval C.τ < (C.F true).eval t) :
    rel C C.a < (rel C t - rel C C.a) * (rel C t - 1)*
      ((rel C g - rel C t) / rel C g) * ((rel C C.δ - rel C t) / rel C C.δ) := by
  have hx := (C.τw.trans (C.wπ.trans ht)).trans hg
  have h₁ := sub_pos.mpr C.τw
  have h₂ := sub_pos.mpr (hx.trans hh)
  have h₃ := sub_pos.mpr (hx.trans C.γδ)
  rw [pair_eq,pair_eq,← fourth C,diff,diff,rel]
  field_simp
  linarith only [volume C ht hg hh hp]

end SPR.N9.SingleScale
end
