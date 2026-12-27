import SPR.N9.Quartet.Net

/-!
# Paying for the derivative of the added odd-width term
-/
namespace SPR.N9.Quartet
noncomputable section

open Polynomial Bands Ratio Normal

/-- In the middleRange range the coefficient k(k−1) is at most two. -/
private theorem middleRange {m p h k : ℝ} (hm : 0 < m) (he : p = m + 1) (hh : h < m)
    (hb : 0 < m + k) (hk : -1 ≤ k) (hu : k ≤ 2)
    (hf : 4 * (m - h) < h)
    (hc : (m - h) * (p * (1 + 2 * (m + k))) < h * m * (m + k) ∨ 2 < m) :
    (m - h) * (k * (k - 1)) ≤ (h - (m - h)) * (m + k) := by
  have h₀ : k * (k - 1) ≤ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hu)]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sub_pos.mpr hh).le
  rcases hc with hc|hc
  · have h₂ : 2 * m + m * (m + k) ≤ p * (1 + 2 * (m + k)) := by
      rw [he]
      rcases le_or_gt m 1 with h|h
      · linarith only [h,hb,mul_pos hm hb]
      linarith only [h,hb,hk,mul_pos hm hb]
    apply le_of_mul_le_mul_left _ hm
    linarith only [hc,mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr hh).le,
      mul_le_mul_of_nonneg_left h₁ hm.le]
  linarith only [h₁,mul_lt_mul_of_pos_right hf hb,
    mul_pos (sub_pos.mpr hh) (show 0 < m + k - 1 by linarith only [hc,hk]),hh]

/-- At high mean degree the strict outgoing rate pays the missing part. -/
private theorem upper {m p h k : ℝ} (hm : 0 < m) (he : p = m + 1) (hh : h < m)
    (hb : 0 < m + k) (hk : k < -1)
    (hr : (2 - k) / p < 1 / (p - h) + 1 / p) :
    (m - h) * (k * (k - 1)) ≤ (h - (m - h)) * (m + k) := by
  have hp : 0 < p := by linarith only [he,hm]
  have hp' : 0 < p - h := by linarith only [he,hh]
  field_simp at hr
  have hl : (1 - k) * (m - h) < m + k := by
    rw [he] at hr
    linarith only [hr]
  linarith only [mul_lt_mul_of_pos_left hl hm,
    mul_nonpos_of_nonpos_of_nonneg (show k + 1 ≤ 0 by linarith only [hk])
      (mul_pos (sub_pos.mpr hh) hb).le]

namespace Shape

variable {L : Frame} [L.Active] {I : Plot L} {P : Bridge I} {K : Remainder P} (F : Shape K)

include F in
theorem boost_paid (ha : Allowed L.m L.p L.l L.K)
    (hr : 0 < L.rate L.p - L.degreeMean / L.p) (hj : L.j < L.m) :
    0 ≤ L.c₀ * L.boost - L.d₀ / L.m := by
  have hb := ha.positive L.pp L.step L.pl L.balance.1
  have hh := L.hm
  have hm := L.mpos
  have he : (L.m - L.h) * (L.K * (L.K - 1)) ≤
      (L.h - (L.m - L.h)) * (L.m + L.K) := by
    rcases le_or_gt (-1) L.K with hk|hk
    · apply middleRange hm L.step hh hb hk L.balance.2 F.large_root
      rcases ha with h|h
      · left
        have h₁ := Allowed.root L.pp L.step L.pl h
        have h₂ : L.p * (1 + 2 * (L.m + L.K)) < 2 * L.l * (L.m + L.K) := by
          linarith only [h₁]
        linarith only [mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hh),
          mul_lt_mul_of_pos_right F.short_root hb]
      exact Or.inr h
    apply upper hm L.step hh hb hk
    rw [show 2 - L.K = L.degreeMean by unfold Frame.K; ring]
    have ht := div_le_div_of_nonneg_right
      (show SPR.N8.Tail56.mean L.E L.p - 3 ≤ 1 by
        linarith only [(Laurent.range L.even L.pp).2]) L.pp.le
    unfold Frame.rate Frame.height at hr
    linarith only [ht,hr]
  have h₀ : 0 ≤ L.c₀ * (L.height L.m - L.K / L.m) - L.d₀ / L.m := by
    rw [Frame.c₀,Frame.d₀,Frame.height,show L.degreeMean = 2 - L.K by unfold Frame.K; ring]
    have hd := sub_pos.mpr hh
    field_simp
    linarith only [he]
  exact h₀.trans (sub_le_sub (mul_le_mul_of_nonneg_left
    (L.boost_low hj).le (cp ha).le) le_rfl)

end Shape

end
end SPR.N9.Quartet
