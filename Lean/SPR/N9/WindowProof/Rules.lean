import SPR.N9.WindowCalc.Checks

/-!
# Order rules used by several phases of the iteration

Natural subtraction is always interpreted as a positive part.
A capped quotient uses the unit bound if its denominator is zero.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic

variable {a b : ℕ} {x y z : ℝ}

theorem lower_hi (ha : val a ≤ x) (hb : val b ≤ x) : val (hi a b) ≤ x := by
  rw [large]
  exact max_le ha hb

theorem upper_lo (ha : x ≤ val a) (hb : x ≤ val b) : x ≤ val (lo a b) := by
  rw [small]
  exact le_min ha hb

theorem addL (ha : val a ≤ x) (hb : val b ≤ y) : val (a + b) ≤ x + y := by
  rw [sum]
  exact add_le_add ha hb

theorem addU (ha : x ≤ val a) (hb : y ≤ val b) : x + y ≤ val (a + b) := by
  rw [sum]
  exact add_le_add ha hb

theorem times (n : ℕ) (a : ℕ) : val (n * a) = (n : ℝ) * val a := by
  rw [val,val,Nat.cast_mul,mul_div_assoc]

theorem cut_down (n : ℕ) (a : ℕ) : val (a / n) ≤ val a / n := by
  unfold val
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right Nat.cast_div_le pos.le

theorem twice (a : ℕ) : val (2 * a) = 2 * val a := by norm_num [times]

theorem down {a b : ℕ} (hx : 0 ≤ x) (h : val a ≤ x * val b) : val (divD a b) ≤ x := by
  refine (div_lower _ _).trans ?_
  rcases (nn b).eq_or_lt with hb|hb
  · simpa only [← hb, div_zero] using hx
  exact (div_le_iff₀ hb).mpr h

theorem guarded (hx : x ≤ 1) (h : x * val b ≤ val a) : x ≤ val (cap a b) := by
  unfold cap
  split
  · rw [unit]
    exact hx
  rename_i hb
  have hp : 0 < val b := positive.mpr (Nat.pos_of_ne_zero (by simpa using hb))
  rw [small,unit]
  exact le_min hx (((le_div_iff₀ hp).mpr h).trans (div_upper a hp))

theorem capped (hx : x / y ≤ 1) (ha : x ≤ val a) (hb : val b ≤ y)
    (hp : 0 < y) (hn : 0 ≤ x) : x / y ≤ val (cap a b) := by
  apply guarded hx
  refine (mul_le_mul_of_nonneg_left hb (div_nonneg hn hp.le)).trans ?_
  rwa [div_mul_cancel₀ _ hp.ne']

theorem minus_le (hz : 0 ≤ z) (ha : val a ≤ x)
    (hb : val b ≤ y) (h : (x - z) * y ≤ 1) :
    val (minus a b) ≤ z := by
  apply down hz
  rw [sub,unit]
  apply max_le (mul_nonneg hz (nn _))
  have hd : (x - z) * val b ≤ 1 := by
    rcases le_total 0 (x - z) with hp|hp
    · exact (mul_le_mul_of_nonneg_left hb hp).trans h
    exact (mul_nonpos_of_nonpos_of_nonneg hp (nn _)).trans zero_le_one
  linarith only [hd, prod_lower ha (le_refl (val b))]

theorem clip (hx : 0 ≤ x) (h : val a - val b ≤ x) : val (a - b) ≤ x := by
  rw [sub]
  exact max_le hx h

theorem fit (ha : val a ≤ x) (hb : x ≤ val b) : Nat.ble a b = true := by
  rw [Nat.ble_eq]
  exact Dyadic.le.mp (ha.trans hb)

end SPR.N9.WindowProof
end
