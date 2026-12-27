import SPR.N8.Dyadic.Base

/-!
# Directed rounding for products and quotients
-/

namespace SPR.N8.Dyadic

noncomputable section

variable {a b : ℕ} {x y : ℝ}

theorem floor_prod (a b : ℕ) : val (down a b) ≤ val a * val b := by
  have h : (↑(a * b / unit) : ℝ) * unit ≤ (a : ℝ) * b := by
    exact_mod_cast Nat.div_mul_le_self (a*b) unit
  rw [val, val, val, div_mul_div_comm, div_le_div_iff₀ up (mul_pos up up),
    ← mul_assoc, mul_le_mul_iff_left₀ up]
  exact h

theorem ceil_prod (a b : ℕ) : val a * val b ≤ val (high a b) := by
  have h : (a : ℝ) * b ≤ ↑(a*b/unit + 1) * (unit : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (a*b) (by decide : 0 < unit)).le.trans_eq
      (Nat.mul_comm _ _)
  rw [val, val, val, div_mul_div_comm, div_le_div_iff₀ (mul_pos up up) up,
    ← mul_assoc, mul_le_mul_iff_left₀ up]
  exact h

theorem floor_div (a b : ℕ) : val (quot a b) * val b ≤ val a := by
  have h : (↑(a * unit / b) : ℝ) * b ≤ (a : ℝ) * unit := by
    exact_mod_cast Nat.div_mul_le_self (a*unit) b
  rw [val, val, val, div_mul_div_comm, div_le_div_iff₀ (mul_pos up up) up,
    ← mul_assoc, mul_le_mul_iff_left₀ up]
  exact h

theorem ceil_div (a : ℕ) {b : ℕ} (hb : 0 < b) : val a ≤ val (quoHi a b) * val b := by
  have h : (a : ℝ) * unit ≤ ↑(a*unit/b + 1) * (b : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (a*unit) hb).le.trans_eq (Nat.mul_comm _ _)
  rw [val, val, val, div_mul_div_comm, div_le_div_iff₀ up (mul_pos up up),
    ← mul_assoc, mul_le_mul_iff_left₀ up]
  exact h

theorem Lo.mul (h : Lo a x) (k : Lo b y) : Lo (down a b) (x * y) :=
  (floor_prod a b).trans (mul_le_mul h.le k.le (Dyadic.nn b) h.nn)

theorem Hi.mul (h : Hi a x) (k : Hi b y) : Hi (high a b) (x * y) :=
  ⟨mul_nonneg h.nn k.nn, (mul_le_mul h.le k.le k.nn (Dyadic.nn _)).trans (ceil_prod _ _)⟩

theorem Lo.div (h : Lo a x) (k : Hi b y) (hp : 0 < y) : Lo (quot a b) (x / y) :=
  (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left k.le (Dyadic.nn _)).trans
    ((floor_div a b).trans h.le))

theorem Hi.div (h : Hi a x) (k : Lo b y) (hb : 0 < b) : Hi (quoHi a b) (x / y) := by
  have hp := (vzero.symm.trans_lt (vlt.mpr hb)).trans_le k.le
  exact ⟨div_nonneg h.nn k.nn, (div_le_iff₀ hp).mpr (h.le.trans
    ((ceil_div a hb).trans (mul_le_mul_of_nonneg_left k.le (Dyadic.nn _))))⟩

theorem Hi.cap (h : Hi a x) (k : Lo b y) (hm : x / y ≤ 1) : Hi (Dyadic.cap a b) (x / y) := by
  unfold Dyadic.cap
  split
  · exact Hi.one.to (div_nonneg h.nn k.nn) hm
  · rename_i hh
    exact h.div k (Nat.pos_of_ne_zero fun e => hh (beq_iff_eq.mpr e))

end
end SPR.N8.Dyadic
