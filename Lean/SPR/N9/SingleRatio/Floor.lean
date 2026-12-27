import SPR.N9.SingleRatio.Endpoint

/-!
# One interval comparison for both the early and late factors
-/

noncomputable section
namespace SPR.N9.SingleRatio
open Dyadic

variable {s r c e t : ℝ} {x X G R C E : ℕ}

theorem lower (hs : 0 < s) (hr : r ≤ s) (hc : c ≤ s) (he : e ≤ s)
    (hG : s ≤ val G) (hR : r ≤ val R) (hC : val C ≤ c) (hE : val E ≤ e)
    (hx : val x ≤ t) (hX : t ≤ val X) (ht : s * t < 1) :
    val (lo (SingleCalc.residue x G R C E) (SingleCalc.residue X G R C E)) ≤
      (1 - r * t) * (1 - s * t) / ((1 - c * t) * (1 - e * t)) := by
  have hp {d : ℝ} (hd : d ≤ s) : 0 < 1 - d * t :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_right hd ((nn _).trans hx)).trans_lt ht)
  have hh := mul_pos (hp hc) (hp he)
  rcases (nn (lo (SingleCalc.residue x G R C E)
    (SingleCalc.residue X G R C E))).eq_or_lt with hm|hm
  · rw [← hm]
    exact (div_pos (mul_pos (hp hr) (sub_pos.mpr ht)) hh).le
  rw [le_div_iff₀ hh,mul_comm (1 - r * t)]
  rw [small] at hm ⊢
  have h₁ := endpoint hG hR hC hE hr hc he hm (min_le_left _ _)
  have h₂ := endpoint hG hR hC hE hr hc he hm (min_le_right _ _)
  exact sub_nonneg.mp (inside hs hc he hm.le hx hX (before hG hm (min_le_right _ _)) h₁ h₂)

end SPR.N9.SingleRatio
end
