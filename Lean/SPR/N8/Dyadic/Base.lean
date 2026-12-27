import SPR.N8.Dyadic.Arithmetic
import Mathlib.Tactic

/-!
# Fixed point comparisons on a common dyadic scale
-/

namespace SPR.N8.Dyadic

noncomputable section

/-- Interpretation in the reals. Only the integer operations are evaluated
when checking a finite subdivision. -/
def val (a : ℕ) : ℝ := (a : ℝ) / (unit : ℝ)

theorem up : (0 : ℝ) < (unit : ℝ) := by norm_num [unit]

@[simp] theorem vzero : val 0 = 0 := by simp [val]
@[simp] theorem vone : val unit = 1 := div_self up.ne'

variable {a b : ℕ} {x y : ℝ}

theorem nn (a : ℕ) : 0 ≤ val a := div_nonneg (by positivity) up.le

theorem vle : val a ≤ val b ↔ a ≤ b := by
  rw [val, val, div_le_div_iff_of_pos_right up, Nat.cast_le]

theorem vlt : val a < val b ↔ a < b := by
  rw [← not_le, vle, not_le]

theorem vadd (a b : ℕ) : val (a + b) = val a + val b := by
  rw [val, Nat.cast_add, add_div]
  rfl

theorem vsub (h : b ≤ a) : val (a - b) = val a - val b := by
  rw [val, Nat.cast_sub h, sub_div]
  rfl

theorem vsub_ge (a b : ℕ) : val a - val b ≤ val (a - b) := by
  rcases le_total b a with h | h
  · exact (vsub h).ge
  · exact (sub_nonpos.mpr (vle.mpr h)).trans (nn _)

/-- Lower and upper estimates are maintained separately, always for
nonnegative expressions. -/
def Lo (a : ℕ) (x : ℝ) := val a ≤ x

structure Hi (a : ℕ) (x : ℝ) : Prop where
  nn : 0 ≤ x
  le : x ≤ val a

theorem Lo.le (h : Lo a x) : val a ≤ x := h
theorem Lo.nn (h : Lo a x) : 0 ≤ x := (Dyadic.nn _).trans h
theorem Lo.zero (h : 0 ≤ x) : Lo 0 x := vzero.le.trans h
theorem Lo.one : Lo unit 1 := vone.le
theorem Hi.one : Hi unit 1 := ⟨zero_le_one, vone.ge⟩
theorem Lo.self (a : ℕ) : Lo a (val a) := le_rfl
theorem Hi.self (a : ℕ) : Hi a (val a) := ⟨Dyadic.nn a, le_rfl⟩

theorem Lo.to (h : Lo a x) (ht : x ≤ y) : Lo a y := h.le.trans ht
theorem Hi.to (h : Hi a x) (hp : 0 ≤ y) (ht : y ≤ x) : Hi a y := ⟨hp, ht.trans h.le⟩
theorem Hi.pos (h : Hi a x) (hp : 0 < x) : 0 < a :=
  vlt.mp (vzero.trans_lt (hp.trans_le h.le))

theorem Lo.add (h : Lo a x) (k : Lo b y) : Lo (a + b) (x + y) :=
  (vadd a b).le.trans (add_le_add h.le k.le)

theorem Hi.add (h : Hi a x) (k : Hi b y) : Hi (a + b) (x + y) :=
  ⟨add_nonneg h.nn k.nn, (add_le_add h.le k.le).trans_eq (vadd _ _).symm⟩

theorem Lo.sub (h : Lo a x) (k : Hi b y) (he : y ≤ x) : Lo (a - b) (x - y) := by
  rcases le_total b a with hv | hv
  · exact (vsub hv).le.trans (sub_le_sub h.le k.le)
  · rw [Nat.sub_eq_zero_of_le hv]
    exact Lo.zero (sub_nonneg.mpr he)

theorem Hi.sub (h : Hi a x) (k : Lo b y) (he : y ≤ x) : Hi (a - b) (x - y) :=
  ⟨sub_nonneg.mpr he, (sub_le_sub h.le k.le).trans (vsub_ge _ _)⟩

theorem Lo.best (h : Lo a x) (k : Lo b x) : Lo (max a b) x := by
  rcases le_total a b with e | e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem Hi.best (h : Hi a x) (k : Hi b x) : Hi (min a b) x := by
  rcases le_total a b with e | e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

end
end SPR.N8.Dyadic
