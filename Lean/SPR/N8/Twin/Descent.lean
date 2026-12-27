import SPR.N8.Twin.Contact

/-!
# The descending chord with three distances

Read a single interior derivative of the ratio to all three anchors.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

open Set Early

def denom (t : ℝ) := (P.j-t)*(P.g-t)*(P.n-t)
def fraction (t : ℝ) := P.B.val t/P.denom t

theorem den {t : ℝ} (h : t ≤ P.y) : 0 < P.denom t :=
  mul_pos (mul_pos (sub_pos.mpr (h.trans_lt P.yj)) (sub_pos.mpr (h.trans_lt P.yg)))
    (sub_pos.mpr (h.trans_lt P.yn))

theorem chord : P.fraction P.y < P.fraction P.x := by
  have hr := P.tail_ratio
  have h₁ := sub_pos.mpr P.yg
  have h₂ := sub_pos.mpr (P.xy.trans P.yg)
  have h₃ := sub_pos.mpr P.yj
  have h₄ := sub_pos.mpr (P.xy.trans P.yj)
  have h₅ := sub_pos.mpr P.yn
  have h₆ := sub_pos.mpr (P.xy.trans P.yn)
  dsimp only [Chord.dist] at hr
  rw [abs_sub_comm P.y P.j,abs_sub_comm P.x P.j,abs_sub_comm P.y P.g,
    abs_sub_comm P.x P.g,abs_sub_comm P.y P.n,abs_sub_comm P.x P.n,
    abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,abs_of_pos h₄,abs_of_pos h₅,abs_of_pos h₆,
    ← mul_div_mul_comm,← mul_div_mul_comm] at hr
  have ht : P.B.val P.y/P.B.val P.x < P.denom P.y/P.denom P.x := hr
  rw [div_lt_div_iff₀ (P.both P.xp P.sx').2 (P.den P.xy.le)] at ht
  rw [fraction,fraction,div_lt_div_iff₀ (P.den le_rfl) (P.den P.xy.le),mul_comm _ (P.denom P.y)]
  exact ht

def rate (t : ℝ) :=
  2 * (t - P.B.m) / P.B.val t - (-1 / (P.j - t)+ -1 / (P.g - t)+ -1 / (P.n - t))

theorem valpos (hm : P.y < P.B.m) {t : ℝ} (ht : t ≤ P.y) : 0 < P.B.val t :=
  lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr (ht.trans_lt hm).ne))
    (P.B.lower (P.yp.trans hm).le _)

theorem deriv_frac (hm : P.y < P.B.m) {t : ℝ} (ht : t ≤ P.y) :
    HasDerivAt P.fraction (P.fraction t * P.rate t) t := by
  have h₁ := normalized_deriv_gap t P.j (sub_pos.mpr (ht.trans_lt P.yj)).ne'
  have h₂ := normalized_deriv_gap t P.g (sub_pos.mpr (ht.trans_lt P.yg)).ne'
  have h₃ := normalized_deriv_gap t P.n (sub_pos.mpr (ht.trans_lt P.yn)).ne'
  exact normalized_deriv_div (normalized P.B (P.valpos hm ht))
    (normalized_deriv_mul (normalized_deriv_mul h₁ h₂) h₃) (P.den ht).ne'

theorem interior (hm : P.y < P.B.m) :
    ∃ t ∈ Ioo P.x P.y, 1 / (P.g - t) + 1 / (P.j - t) + 1 / (P.n - t) <
      2 * (P.B.m - t) / P.B.val t := by
  have hc : ContinuousOn P.fraction (Icc P.x P.y) :=
    fun t ht => (P.deriv_frac hm ht.2).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope P.fraction (fun s => P.fraction s*P.rate s)
    P.xy hc (fun s hs => P.deriv_frac hm hs.2.le)
  have hp := div_pos (P.valpos hm ht.2.le) (P.den ht.2.le)
  have hn := he.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr P.chord) (sub_pos.mpr P.xy))
  have hh := neg_of_mul_neg_right hn hp.le
  refine ⟨t,ht,?_⟩
  unfold rate at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

end Data

end
end SPR.N8.Twin
