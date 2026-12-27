import Mathlib.Tactic
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Directed arithmetic on nonnegative dyadic bounds

One unit in the applications is 2^40 natural units. All values are
unbounded naturals. The estimate for upward division is available
only after proving strict positivity of its denominator.
-/

namespace SPR.N9.Dyadic

/-- Fixed denominator for the scalar enclosures. -/
def scale : ℕ := 2 ^ 40

def lo (a b : ℕ) := a - (a - b)
def hi (a b : ℕ) := a + (b - a)
def mulD (a b : ℕ) := a * b / scale
def mulU (a b : ℕ) := mulD a b + 1
def divD (a b : ℕ) := a * scale / b
def divU (a b : ℕ) := divD a b + 1

/-- Real semantics of the stored bound. -/
noncomputable def val (a : ℕ) : ℝ := (a : ℝ) / scale

variable {a b : ℕ}

theorem pos : 0 < (scale : ℝ) := by norm_num [scale]

@[simp] theorem unit : val scale = 1 := div_self pos.ne'
@[simp] theorem zero : val 0 = 0 := by simp [val]
theorem nn (a : ℕ) : 0 ≤ val a := div_nonneg (Nat.cast_nonneg a) pos.le

@[simp] theorem lt : val a < val b ↔ a < b := by
  simp [val,div_lt_div_iff_of_pos_right pos]

@[simp] theorem le : val a ≤ val b ↔ a ≤ b := by
  simp [val,div_le_div_iff_of_pos_right pos]

@[simp] theorem positive : 0 < val a ↔ 0 < a := by simpa only [zero] using lt (a := 0) (b := a)

@[simp] theorem sum (a b : ℕ) : val (a + b) = val a + val b := by
  simp [val,add_div]

theorem sub (a b : ℕ) : val (a - b) = max 0 (val a - val b) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero,max_eq_left (sub_nonpos.mpr (le.mpr h))]
  rw [max_eq_right (sub_nonneg.mpr (le.mpr h)),val,val,val,Nat.cast_sub h,sub_div]

theorem small (a b : ℕ) : val (lo a b) = min (val a) (val b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left (le.mpr h),show lo a b = a by unfold lo; omega]
  rw [min_eq_right (le.mpr h),show lo a b = b by unfold lo; omega]

theorem large (a b : ℕ) : val (hi a b) = max (val a) (val b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (le.mpr h),show hi a b = b by unfold hi; omega]
  rw [max_eq_left (le.mpr h),show hi a b = a by unfold hi; omega]

theorem ceil (a : ℕ) (hb : 0 < (b : ℝ)) :
    (a : ℝ) / b ≤ (↑(a / b) : ℝ) + 1 := by
  rw [div_le_iff₀ hb]
  have hp : 0 < b := by exact_mod_cast hb
  have h : a < (a / b + 1) * b := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a / b)]
    have := Nat.mod_add_div a b
    have := Nat.mod_lt a hp
    omega
  exact_mod_cast h.le

theorem mul_lower (a b : ℕ) : val (mulD a b) ≤ val a * val b := by
  have hd := pos
  rw [mulD,val,val,val]
  refine (div_le_div_of_nonneg_right Nat.cast_div_le hd.le).trans_eq ?_
  rw [Nat.cast_mul]
  field_simp

theorem mul_upper (a b : ℕ) : val a * val b ≤ val (mulU a b) := by
  have hd := pos
  rw [mulU,mulD,val,val,val,Nat.cast_add,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (ceil (a*b) hd) hd.le)
  rw [Nat.cast_mul]
  field_simp

theorem div_lower (a b : ℕ) : val (divD a b) ≤ val a / val b := by
  have hd := pos
  rw [divD,val,val,val]
  refine (div_le_div_of_nonneg_right Nat.cast_div_le hd.le).trans_eq ?_
  rw [Nat.cast_mul,div_div_div_cancel_right₀ hd.ne',mul_div_right_comm,
    mul_div_cancel_right₀ _ hd.ne']

theorem div_upper (a : ℕ) (hb : 0 < val b) : val a / val b ≤ val (divU a b) := by
  have hd := pos
  have hp : 0 < (b : ℝ) := by exact_mod_cast positive.mp hb
  rw [divU,divD,val,val,val,Nat.cast_add,Nat.cast_one]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (ceil (a*scale) hp) hd.le)
  rw [Nat.cast_mul]
  field_simp

end SPR.N9.Dyadic
