import SPR.N9.Tangent.Reading

/-!
# Tangent subtraction for a quintic with one repeated terminal pole

After fixing the value and derivative at a and the leading coefficient,
the difference has a quadratic quotient by the square at a.
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section

def poles (y : ℝ) : ℝ[X] := X * (X - C y)^2

def value (p : ℝ[X]) (y t : ℝ) := p.eval t / (poles y).eval t

def slope (p : ℝ[X]) (y a : ℝ) :=
  (p.derivative.eval a - value p y a * (poles y).derivative.eval a) / (poles y).eval a

def model (p : ℝ[X]) (y a : ℝ) : ℝ[X] :=
  C (value p y a) + C (slope p y a) * (X - C a) + C (p.coeff 5) * (X - C a)^2

variable {p : ℝ[X]} {a y : ℝ}

theorem eval_poles (y t : ℝ) : (poles y).eval t = t*(y-t)^2 := by
  rw [poles,eval_mul,eval_X,eval_pow,eval_sub,eval_X,eval_C,sub_sq_comm]

theorem poles_pos (ha : 0 < a) (hy : a < y) : 0 < (poles y).eval a := by
  rw [eval_poles]
  exact mul_pos ha (sq_pos_of_pos (sub_pos.mpr hy))

theorem eval_model (p : ℝ[X]) (y a t : ℝ) :
    (model p y a).eval t = value p y a + slope p y a*(t-a) + p.coeff 5*(t-a)^2 := by
  simp [model]

private theorem lower_degree (hd : p.natDegree ≤ 5) (y a : ℝ) :
    (p - model p y a * poles y).natDegree ≤ 4 := by
  have h₁ : (model p y a).natDegree ≤ 2 := by unfold model; compute_degree
  have h₂ : (poles y).natDegree ≤ 3 := by unfold poles; compute_degree
  have h₃ : (model p y a).coeff 2 = p.coeff 5 := by
    simp [model,pow_two,sub_mul,mul_sub]
  have h₄ : (poles y).coeff 3 = 1 := by simp [poles,pow_two,sub_mul,mul_sub]
  have h₅ := (natDegree_sub_le p (model p y a * poles y)).trans
    (max_le hd (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show i = 5 ∨ 5 < i by omega) with rfl | h
  · rw [coeff_sub,show 5 = 2 + 3 by rfl,coeff_mul_add_eq_of_natDegree_le h₁ h₂,h₃,h₄]
    simp
  exact coeff_eq_zero_of_natDegree_lt (h₅.trans_lt h)

/-- Value, slope and leading coefficient leave a quadratic quotient. -/
theorem divide (hd : p.natDegree ≤ 5) (ha : 0 < a) (hy : a < y) :
    ∃ s : ℝ[X], s.natDegree ≤ 2 ∧ p - model p y a * poles y = (X - C a)^2 * s := by
  let r := p - model p y a * poles y
  have hp := (poles_pos ha hy).ne'
  have h₁ : r.eval a = 0 := by
    rw [show r = _ from rfl,eval_sub,eval_mul,eval_model]
    simp only [sub_self,mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      value,div_mul_cancel₀ _ hp]
  have h₂ : r.derivative.eval a = 0 := by
    have hm : (model p y a).derivative.eval a = slope p y a := by
      simp [model,derivative_mul,derivative_X_sub_C_sq]
    unfold r
    rw [map_sub,derivative_mul,eval_sub,eval_add,eval_mul,eval_mul,hm,eval_model]
    simp [slope,div_mul_cancel₀ _ hp]
  obtain ⟨z,hz⟩ := dvd_iff_isRoot.mpr h₁
  obtain ⟨s,hs⟩ := dvd_iff_isRoot.mpr (show z.eval a = 0 by simpa [hz,derivative_mul] using h₂)
  have hr : r = (X - C a)^2 * s := by rw [hz,hs,sq,mul_assoc]
  refine ⟨s,?_,hr⟩
  by_cases hn : s = 0
  · simp [hn]
  have hd' : r.natDegree ≤ 4 := lower_degree hd y a
  rw [hr,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hn,natDegree_pow,
    natDegree_X_sub_C] at hd'
  omega

end
end SPR.N9.Pole


