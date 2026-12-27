import SPR.N8.Envelope.High
import SPR.N8.Envelope.Low

/-!
# Combine both regions, including the transition at eight ninths
-/

namespace SPR.N8.Envelope

noncomputable section

namespace Scene.Valid

variable {S : Scene} (h : S.Valid)

include h

/-- Test both odd-gain endpoints at a proposed lower bound t for H. -/
def Pair (S : Scene) (t : ℝ) :=
  3 * S.z * S.m * (1 + S.D / S.n) ≤ t * (4 - t) * S.c ^ 2 ∧
  3 * S.z * S.m * (1 + S.D * (S.z + t)) ≤ t * (4 - t) * S.c ^ 2

theorem propagate {t : ℝ} (ht : 0 < t) (hu : t ≤ S.H) (hd : S.D < 1)
    (he : Pair S t) : Pair S S.H := by
  have h₁ : 0 < 4 - S.H - t := by linarith only [h.ht, hu]
  have h₂ : S.D * S.H * t < 1 :=
    (mul_lt_of_lt_one_right (mul_pos h.dp h.hp) (hu.trans_lt h.ht)).trans
      ((mul_lt_of_lt_one_right h.dp h.ht).trans hd)
  have h₃ : 0 < (4 - S.H - t) * (1 + S.D * S.z) - S.D * S.H * t := by
    linarith only [h₂, h.ht, hu, mul_pos h₁ (mul_pos h.dp h.zp)]
  have h₄ := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg S.c)
  constructor
  · linarith only [he.1, mul_nonneg h₄ h₁.le]
  · apply le_of_mul_le_mul_left _ (add_pos zero_lt_one (mul_pos h.dp (add_pos h.zp ht)))
    have hb := add_pos zero_lt_one (mul_pos h.dp (add_pos h.zp h.hp))
    linarith only [mul_le_mul_of_nonneg_right he.2 hb.le, mul_nonneg h₄ h₃.le]

theorem pair (hd : (S.n + 1) * S.D < 1) (hc : S.c < 1) : Pair S S.H := by
  have hz := h.zp
  have hp := h.dp
  have hm := h.mp
  have hn := h.np
  have hu := h.boundM hd
  rcases lt_or_ge (S.z + 2 * S.D) (8 / 9) with hh|hh
  · have hl := h.floorPos hh
    apply h.propagate hl (h.earlyFloor hc) (h.ds hd)
    constructor
    · refine le_trans ?_ (h.lowFirst hd hh)
      gcongr
    · refine le_trans ?_ (h.lowSecond hd hh)
      gcongr
  · apply h.propagate hm h.mh.le (h.ds hd)
    have hb := mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hu.le)) (sq_nonneg S.c)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (h.highFirst hd hh) hm.le, hb]
    · have hr := mul_nonneg (mul_nonneg (mul_nonneg hz.le hm.le) hp.le) (sub_nonneg.mpr hu.le)
      linarith only [mul_le_mul_of_nonneg_left (h.highSecond hd hh) hm.le, hb, hr]

theorem gainPrice {b : ℝ} (hb : 0 < b) (he : S.δ * b ≤ S.n * S.bx)
    (hd : 3 * S.z * S.m ≤ S.H * (4 - S.H) * S.c ^ 2 * b) (hc : S.c < 1) :
    1 + S.m * (1 / S.c) < S.Xprice / S.V := by
  have hp := h.cp
  have hz := h.zp
  have ha : (4 - S.H) * S.c ≤ 3 * (S.c + S.Ω) * (1 + S.ε) := by
    have he' := h.surplus hc
    unfold i at he'
    have hh := pow_le_pow_left₀ hp.le hc.le 2
    linarith only [mul_le_mul_of_nonneg_right he'.le hp.le,
      mul_le_mul_of_nonneg_right hh h.omegaP.le, mul_pos h.omegaP h.ep]
  apply h.scaledExtra hb he (one_div_pos.mpr hp) _ le_rfl
  field_simp
  linarith only [hd, mul_le_mul_of_nonneg_left ha (mul_pos (mul_pos h.hp hb) hp).le]

theorem smallSlope (hd : (S.n + 1) * S.D < 1) (hc : S.c < 1) :
    1 + S.m * (1 / S.c) < S.Xprice / S.V := by
  have he := h.pair hd hc
  have hn := h.np
  have hp := h.δp
  have hs := h.dp
  have hz := h.zp
  have hh := h.hp
  rcases h.ratioCases with hx|hx
  · apply h.gainPrice (div_pos hn hp) ((mul_div_cancel₀ _ hp.ne').trans_le hx.le) _ hc
    have ht := he.1
    rw [show 1 + S.D / S.n = S.δ / S.n by rw [δ]; field_simp] at ht
    field_simp at ht ⊢
    linarith only [ht]
  · have ht := add_pos zero_lt_one (mul_pos hs (add_pos hz hh))
    apply h.gainPrice (one_div_pos.mpr ht) _ _ hc
    · rw [mul_one_div]; exact hx.le
    · rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
      exact he.2

end Scene.Valid

end
end SPR.N8.Envelope
