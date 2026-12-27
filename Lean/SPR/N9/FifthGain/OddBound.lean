import SPR.N9.FifthGain.Rising

/-!
# The odd width also puts an upper bound on the first-root separation

At every point below η the difference of the two reduced triples pays
for the whole first-root separation, with a strict excess. At the origin
the width gives a second bound using only the two middle roots.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face) {t : ℝ}

theorem odd_charge (h₀ : 0 ≤ t) (ht : t < η M) :
    (p M - t + (e M - η M)) * ((g M - t) * (d M - t)) < lower M t := by
  have hw := ordinary M h₀ ht
  rw [eval_width,eval_width,sub_self,zero_mul,sub_zero] at hw
  have hp := (ηe M).trans (H M).rs
  have hg := hp.trans ((H M).si.trans ((H M).ik.trans (H M).kg))
  have hd := hg.trans (H M).gd
  have h₁ := chain (show 0 < g M - η M ∧ g M - η M < g M - t from
      ⟨sub_pos.mpr hg,sub_lt_sub_left ht _⟩)
    (show 0 < d M - η M ∧ d M - η M < d M - t from
      ⟨sub_pos.mpr hd,sub_lt_sub_left ht _⟩)
  have he := mul_lt_mul_of_pos_left h₁.2 (mul_pos (sub_pos.mpr (ηe M)) (sub_pos.mpr hp))
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ht).le
  unfold upper at hw
  linarith only [hw,he]

theorem odd_cap : e M - η M < I M - p M := by
  have ht := (H M).valid.first.1
  change 0 < 1 + η M / I M - e M / I M - p M / I M at ht
  have hi : 0 < I M := (H M).ip
  field_simp at ht
  linarith only [ht]

theorem span (ht : lifted M) :
    lowResidue M * (v M - a M) <
      (I M - p M) * (c M - a M) * (v M - c M) := by
  have h₁ := sub_pos.mpr ((ab M).trans (bc M))
  have h₂ := sub_pos.mpr (cv M)
  exact (odd_gap M ht).trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (odd_cap M) h₁) h₂)

/-- First contact with both odd gaps charged. -/
theorem double_price (ht : lifted M) :
    ((c M - a M) * (η M - a M)) * (p M - a M + (e M - η M)) <
      (r M - a M) * (s M - a M) * (z M - a M) := by
  have ha := (ab M).trans ((bR M).trans (Rη M))
  have hg := ha.trans ((ηe M).trans ((H M).rs.trans
    ((H M).si.trans ((H M).ik.trans (H M).kg))))
  have hs := mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans (H M).gd))
  have hc := mul_pos (sub_pos.mpr ((ab M).trans (bc M))) (sub_pos.mpr ha)
  have hf := (lifted_iff M).mp ht
  have hq : ψ M (a M) < signal M (f M) :=
    hf.trans_lt (lt_mul_of_one_lt_left (ψ_pos M (fl M)) (rising M (implies_rise M ht)).1)
  have hz := (ab M).trans (bz M)
  have hp := hq.trans ((after M).trans
    (common_decreasing M (hz.trans ((ig M).trans (gf M))) le_rfl).2)
  have hh := odd_charge M M.init ha
  have hl := ((up_step M ha).1.trans ((up_step M ha).2.trans (triple M M.init ha)))
  have h₁ := mul_lt_mul_of_pos_right hp (mul_pos hc hl)
  have h₂ := mul_lt_mul_of_pos_left hh (mul_pos (ψ_pos M (al M)) hc)
  have h₃ := first_value M
  unfold discountAt at h₃
  apply lt_of_mul_lt_mul_left _ (mul_pos (ψ_pos M (al M)) hs).le
  linarith only [h₁,h₂,h₃]

end SPR.N9.FifthGain
end
