import SPR.N9.SingleBill.Price

/-!
# The crossing of the two fifth - contact estimates

The exact crossing is used only for the affine comparison. The second
evaluation uses a rounded lower endpoint and the constant first price.
-/

noncomputable section
namespace SPR.N9.SingleBill
open Dyadic SingleCalc WindowProof

theorem inc_le {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (hp : (1 - x) * val b ≤ val a) :
    val (inc a b) ≤ x := by
  have ht := guarded (sub_le_self _ hx) hp
  unfold inc
  apply clip hx
  rw [unit]
  linarith only [ht]

variable {z A B L w Z G : ℝ}

/-- The comparison on the piece where the second line is active only
uses the sign of its slope. -/
theorem envelope (hzZ : z ≤ Z) (hA : A ≤ G)
    (hB : B * (1 - Z) ≤ G) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hpos : 0 ≤ A) (hAB : A < B) :
    min (max A (B * (1 - z)) * L + w * z) (A * L + w * max z (1 - A / B)) ≤ G * L + w * Z := by
  have hb := hpos.trans_lt hAB
  by_cases hc : 1 - A / B ≤ Z
  · exact min_le_of_right_le (add_le_add (mul_le_mul_of_nonneg_right hA hL)
      (mul_le_mul_of_nonneg_left (max_le hzZ hc) hw))
  have ht : A < B * (1 - Z) := by
    rw [mul_comm,← div_lt_iff₀ hb]
    linarith only [hc]
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hzZ 1) hb.le
  have hu := mul_le_mul_of_nonneg_right hB hL
  rcases le_total (B * L) w with h|h
  · apply min_le_of_left_le
    rw [max_eq_right (ht.le.trans hm)]
    linarith only [hu,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hzZ)]
  apply min_le_of_right_le
  rw [max_eq_right (hzZ.trans (le_of_not_ge hc))]
  have he : B * (1 - (1 - A / B))=A := by
    rw [sub_sub_cancel,mul_div_cancel₀ _ hb.ne']
  linarith only [hu,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_ge hc)),
    congrArg (fun a => a * L) he]

end SPR.N9.SingleBill
end
