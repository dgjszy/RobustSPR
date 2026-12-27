import SPR.N9.Chord9.EarlyRows

/-!
# Strict prices at the two free rows below the first upper even root
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split
variable (M : Face) {t : ℝ}

theorem core_pos (ht : t ≤ b M) : 0 < core M t := by
  have hz := ht.trans_lt (bz M)
  have h₁ := sub_pos.mpr (ht.trans_lt (bc M))
  have h₂ := sub_pos.mpr (hz.trans (zl M))
  have h₃ := sub_pos.mpr (ht.trans_lt ((bR M).trans (Rη M)))
  have h₄ := sub_pos.mpr (hz.trans (zI M))
  exact mul_pos (mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄) (sub_pos.mpr (small M hz))

private theorem use_row {X Y : ℝ} (h₀ : 0 ≤ t) (ht : t < z M)
    (hy : 0 < Y) (he : pe M * X * (w M 7 - t) = po M * Y * numerator M t) :
    fee M t * Y * (E M).μ * (δ M - t) < X := by
  have hc := mul_lt_mul_of_pos_right (low_charge M h₀ ht) hy
  have hp := mul_pos (show 0 < pe M from M.lead false) (sub_pos.mpr (lt₇ M ht))
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [denominator] at hc
  linarith only [he,hc]

/-- Includes the boundary a = 0. -/
theorem pay_a : fee M (a M) * core M (a M) * (E M).μ * (δ M - a M) < atA M (a M) :=
  use_row M M.init ((ab M).trans (bz M)) (core_pos M (ab M).le) (first_eq M)

/-- The second row has a positive factor b which must be retained. -/
theorem pay_b : fee M (b M) * (b M * core M (b M)) < atB M (b M) := by
  have h := use_row M (tp M 1 (by decide)).le (bz M)
    (mul_pos (tp M 1 (by decide)) (core_pos M le_rfl)) (second_eq M)
  exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right h (sub_pos.mpr (ltδ M (bz M))).le)
    (E M).μp.le

/-- Both early full charges exceed the same fixed-side price. -/
theorem fee_gt (h₀ : 0 ≤ t) (ht : t < z M) : inverseMax M < fee M t := by
  let S := (H M).scale.flip
  have hk : t / k M < 1 := (div_lt_one (H M).kp).mpr (small M ht)
  have hs : 0 < 1 - t / k M := sub_pos.mpr hk
  have h₁ := (H M).valid.reflect
  have hp : 0 < 1 + (S.p - 1) / (1 - t / k M) :=
    add_pos zero_lt_one (div_pos (sub_pos.mpr h₁.p1) hs)
  have hl : S.χ < 1 + (S.p - 1) / (1 - t / k M) :=
    S.χu.trans (lt_add_of_pos_right _ (div_pos (sub_pos.mpr h₁.p1) hs))
  have he : 0 < extra M t :=
    (div_pos (sub_pos.mpr ((div_lt_one hp).mpr hl)) (by norm_num : (0 : ℝ) < 2)).trans
      (h₁.bonus_bound hk)
  rw [fee]
  exact lt_mul_of_one_lt_right (inv_pos M)
    ((one_lt_div (price_pos M h₀ ht)).mpr (lt_add_of_pos_right _ he))

end SPR.N9.Chord9.Free
end
