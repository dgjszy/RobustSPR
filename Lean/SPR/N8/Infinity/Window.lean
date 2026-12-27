import SPR.N8.Infinity.Layout

/-!
# Two inequalities on the whole middle interval

At either end of the interval the upper quartic is strictly positive.
Ordinary coefficient signs transport the purchase at the first end
without loss, and the purchase at the second end with fourth-power loss.
The lower spectra are divided by one common positive scale.
-/

namespace SPR.N8.Infinity

open Polynomial Set SPR.General

noncomputable section

/-- A nonnegative-coefficient polynomial is nondecreasing on the positive ray. -/
theorem increasing {W : ℝ[X]} (hw : ∀ j, 0 ≤ W.coeff j) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : W.eval x ≤ W.eval y := by
  simp only [eval_eq_sum_range]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy j) (hw j)

/-- The upper growth bound uses the actual degree budget. -/
theorem growth {W : ℝ[X]} {n : ℕ} (hd : W.natDegree ≤ n) (hw : ∀ j, 0 ≤ W.coeff j)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    W.eval y * x ^ n ≤ W.eval x * y ^ n := by
  simp only [eval_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjn := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hd
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  conv_lhs => rw [← Nat.add_sub_of_le hjn,pow_add,← mul_assoc]
  conv_rhs => rw [← Nat.add_sub_of_le hjn,pow_add,← mul_assoc,mul_comm (x^j)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _)
    (mul_nonneg (pow_nonneg (hx.trans hxy) _) (pow_nonneg hx _))

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ} {S : FiniteSystem K b .infinity p q}
  {L : Layout}

namespace Realized

variable (H : Realized S L)

/-- Scale common to all four spectra. -/
def mass (K : Box 8) (b : ℝ[X]) (d : Bool) :=
  (-(B b d).leadingCoeff) * (-(T K d false).leadingCoeff)

include H

theorem mass_pos : 0 < mass K b (turnGrid p) :=
  mul_pos H.second.lead (neg_pos.mpr (ends S.bands.stable _ false).leading)

theorem low_eval (x : ℝ) :
    (T K (turnGrid p) false).eval x = -(T K (turnGrid p) false).leadingCoeff * L.t x := by
  have he := ends S.bands.stable (turnGrid p) false
  have hn : T K (turnGrid p) false ≠ 0 := by
    intro hh
    have ht := he.top
    simp [hh] at ht
  rw [H.low.factor hn,Layout.t]
  ring

theorem middle_eval (x : ℝ) :
    (B b (turnGrid p)).eval x = -(B b (turnGrid p)).leadingCoeff * L.h x := by
  rw [H.second.factor,Layout.h]
  ring

theorem equal_at (j : Bool) {x : ℝ} (hx : L.g x = 0) :
    (sheet K b (turnGrid p) j false).eval x =
      mass K b (turnGrid p) * (L.h x * L.t x) := by
  have hz : (G b (turnGrid p)).eval x = 0 := by
    rw [H.first.factor, mul_assoc, mul_assoc]
    simp only [Layout.g,mul_assoc] at hx
    rw [hx,mul_zero]
  rw [sheet,eval_add,eval_mul,eval_mul,hz,zero_mul,zero_add,H.low_eval,H.middle_eval,mass]
  ring

/-- Keep both physical endpoints in the same inequality before using a growth bound. -/
theorem purchase (j : Bool) {x y w z : ℝ} (hx : x ∈ Ioo L.p L.q)
    (hy : 0 < (T K (turnGrid p) true).eval y) (hw : 0 < w) (hz : 0 < z)
    (hE : (secondWidth K (turnGrid p)).eval y * w ≤
      (secondWidth K (turnGrid p)).eval x * z) :
    mass K b (turnGrid p) * (L.h x * L.t y) * w <
      (sheet K b (turnGrid p) j false).eval x * z := by
  let d := turnGrid p
  have hb : (B b d).eval x < 0 := by
    rw [H.middle_eval]
    exact mul_neg_of_pos_of_neg H.second.lead (L.h_neg hx)
  have h₁ := nonneg S d j true x (L.p_pos.trans hx.1).le
  have h₂ : (T K d false).eval y * w > -((secondWidth K d).eval x * z) := by
    have he := congrArg (eval y) (gaps K d).2
    rw [eval_sub] at he
    apply lt_of_le_of_lt (neg_le_neg hE)
    rw [← neg_mul]
    exact mul_lt_mul_of_pos_right (by linarith only [he,hy]) hw
  have h₃ := mul_lt_mul_of_neg_left h₂ hb
  have he := congrArg (eval x) (gaps K d).2
  rw [eval_sub] at he
  rw [sheet,eval_add,eval_mul,eval_mul] at h₁
  rw [sheet,eval_add,eval_mul,eval_mul]
  have heq : mass K b d * (L.h x * L.t y) =
      (B b d).eval x * (T K d false).eval y := by
    rw [H.middle_eval,H.low_eval,mass]
    ring
  rw [heq]
  rw [← he] at h₃
  linear_combination h₃ + z * h₁

theorem left_price (j : Bool) {x : ℝ} (hx : x ∈ Ioo L.p L.q) :
    mass K b (turnGrid p) * (L.h x * L.t L.p) < (sheet K b (turnGrid p) j false).eval x := by
  simpa only [mul_one] using H.purchase j hx H.left zero_lt_one zero_lt_one
    (by
      simpa only [mul_one] using increasing
        (fun i ↦ ((widths K (turnGrid p)).2.2 i).2) L.p_pos.le hx.1.le)

theorem right_price (j : Bool) {x : ℝ} (hx : x ∈ Ioo L.p L.q) :
    mass K b (turnGrid p) * (L.h x * L.t L.q) * x ^ 4 <
      (sheet K b (turnGrid p) j false).eval x * L.q ^ 4 :=
  H.purchase j hx H.right (pow_pos (L.p_pos.trans hx.1) _) (pow_pos L.q_pos _)
    (growth (widths K (turnGrid p)).2.1 (fun i ↦ ((widths K (turnGrid p)).2.2 i).2)
      (L.p_pos.trans hx.1).le hx.2.le)

end Realized

end
end SPR.N8.Infinity
