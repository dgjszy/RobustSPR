import SPR.N9.Dyadic.Squares

/-!
# One division per dyadic square estimate

The numerators and denominators are evaluated exactly as naturals.
The two roundings are in opposite directions.
-/

noncomputable section
namespace SPR.N9.Dyadic
open PeakReserve

def pairD (a b : ℕ) := a + b + 4 * a * b / (a + b)

def costU (a b : ℕ) :=
  (a - b) ^ 2 * (a + b) / ((a + b) ^ 2 + 4 * a * b) + 1

variable {a b : ℕ} {u v : ℝ}

theorem pair_lower (a b : ℕ) :
    val (pairD a b) ≤ (Real.sqrt (val a) + Real.sqrt (val b)) ^ 2 := by
  apply le_trans _ (lower (nn a) (nn b))
  rw [pairD,sum,sum]
  apply add_le_add le_rfl
  have hd := pos
  rw [val,val,val]
  refine (div_le_div_of_nonneg_right Nat.cast_div_le hd.le).trans_eq ?_
  push_cast
  rw [← add_div]
  by_cases hh : (a : ℝ) + b = 0
  · rw [hh,zero_div,div_zero,div_zero,zero_div]
  field_simp

theorem lower_at (ha : val a ≤ u) (hb : val b ≤ v) :
    val (pairD a b) ≤ (Real.sqrt u + Real.sqrt v)^2 :=
  (pair_lower a b).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)) _)

theorem cost_upper (a b : ℕ) : cost (val a) (val b) ≤ val (costU a b) := by
  rcases eq_or_lt_of_le (Nat.zero_le (a+b)) with he|hp
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    rw [ha,hb,zero,cost,sub_self,max_self,zero_pow (by decide : 2 ≠ 0)]
    exact nn _
  have hd := pos
  have hh : 0 < (↑((a + b)^2 + 4 * a * b : ℕ) : ℝ) := by
    exact_mod_cast (by positivity : 0 < (a+b)^2 + 4*a*b)
  have hc := div_le_div_of_nonneg_right (ceil ((a-b)^2*(a+b)) hh) hd.le
  conv_rhs => rw [costU,val,Nat.cast_add,Nat.cast_one]
  apply le_trans _ hc
  apply le_trans (penalty (nn a) (nn b))
  rw [← sub,← sum]
  unfold val
  apply le_of_eq
  push_cast
  push_cast at hh
  field_simp

theorem cost_at (ha : u ≤ val a) (hb : val b ≤ v) : cost u v ≤ val (costU a b) :=
  (mono ha hb).trans (cost_upper a b)

end SPR.N9.Dyadic
end
