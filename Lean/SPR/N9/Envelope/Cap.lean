import SPR.N9.Envelope.Majorant
import SPR.N9.Envelope.Price

/-!
# A dimension-free scale for the first weak pole

The proof keeps the physical unit c - a and the actual quartic lead.
There is no normalization of a box member.
-/

namespace SPR.N9.Envelope

open Polynomial

variable {p : ℝ[X]} {a b c x y g j B D Z T G m w s : ℝ}

private theorem factor {R A L f : ℝ} (hR : 0 < R)
    (hB : B < 1)
    (hpaid : ((1 + s) * (1 + f) - m * (1 + w)) * R < m * L * ((1 - B) * A) ^ 2)
    (hprice : (1 - B) * (1 - B + w) < 4 * ((1 + s) * (1 + f) - m * (1 + w))) :
    (1-B+w)*R < (1-B)*(4*m*L*A^2) := by
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hB)).mp
  linarith only [hpaid,mul_lt_mul_of_pos_right hprice hR]

/-- The two chord tests and the same initial tangent bound the
normalized value at c with the smaller constant 1 + 4 m. -/
theorem cap (hd : p.natDegree ≤ 4) (htop : 0 ≤ p.coeff 4) (hg : 0 ≤ p.eval g)
    (hab : a < b) (hbc : b < c) (hcx : c ≤ x)
    (hxy : x < y) (hy : y < g) (hj : g ≤ j)
    (hl : value p g j y < value p g j x) (ha : 0 < value p g j a)
    (hB : B < 1) (hunit : b - a = (1 - B) * (c - a))
    (hd₀ : 0 < D) (hd₁ : D < 1) (hz₀ : 0 < Z) (hz₁ : Z < 1) (ht : T < Z)
    (hg₀ : 0 < G) (hgt : G < T) (hm : m = (1 - D) * (1 - Z))
    (hprice : m * (1 - G) < B * (1 - T))
    (hs : 0 ≤ s) (hw : w = s + 2 * D + 2 * Z + G - (1 - B) - T)
    (htan : (b - a) * slope p g j a = w * value p g j a)
    (hsec : (1 + s) * (B * (1 - T)) * value p g j a ≤ m * (m * (1 - G)) * value p g j b) :
    value p g j c < (1+4*m)*p.coeff 4*(c-a)^2 := by
  have h₁ := sub_pos.mpr hd₁
  have h₂ := sub_pos.mpr hz₁
  have h₃ := sub_pos.mpr (hgt.trans (ht.trans hz₁))
  have hp : 0 < m := hm.symm ▸ mul_pos h₁ h₂
  have hmt : m ≤ 1-T := by
    rw [hm]
    exact (mul_lt_of_lt_one_left h₂ (by linarith : 1-D < 1)).le.trans
      (sub_le_sub_left ht.le _)
  obtain ⟨hb,r,hr,he,hadj⟩ := adjustment hp (ht.trans hz₁) hgt hB hmt hprice
  obtain ⟨hw₀,hgap⟩ := price hd₀ hd₁ hz₀ hz₁ hm hb hB hr hs ht hg₀ hadj hw
  have hs' := nonneg_of_mul_nonneg_right (htan.symm ▸ (mul_pos hw₀ ha).le :
    0 ≤ (b-a)*slope p g j a) (sub_pos.mpr hab)
  have hb' := majorant hd htop hg hs' hab (hbc.le.trans hcx) hxy hy hj hl
  have hc' := majorant hd htop hg hs' (hab.trans hbc) hcx hxy hy hj hl
  have hch : (1+s)*(1+r)*value p g j a ≤ m*value p g j b := by
    apply (mul_le_mul_iff_right₀ (mul_pos hp h₃)).mp
    rw [he] at hsec
    linarith only [hsec]
  have hgap' := factor ha hB (A := c-a) (L := p.coeff 4)
    (by rw [← hunit]; linarith only [hch,mul_lt_mul_of_pos_left hb' hp,
      congrArg (m * ·) htan]) hgap
  rw [hunit] at htan
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr hB)).mp
  linarith only [hgap',htan,mul_lt_mul_of_pos_left hc' (sub_pos.mpr hB)]

end SPR.N9.Envelope

