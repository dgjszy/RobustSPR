import SPR.N9.Tangent.Reading

/-!
# Tangent subtraction for a quartic and two right-hand factors

After fixing the value and derivative at a and the leading coefficient,
the difference has an affine quotient by the square at a.
-/

namespace SPR.N9.Envelope

open Polynomial

noncomputable section

def poles (g j : ℝ) : ℝ[X] := (X - C g) * (X - C j)

def value (p : ℝ[X]) (g j t : ℝ) := p.eval t / (poles g j).eval t

def slope (p : ℝ[X]) (g j a : ℝ) :=
  (p.derivative.eval a - value p g j a * (poles g j).derivative.eval a) / (poles g j).eval a

def model (p : ℝ[X]) (g j a : ℝ) : ℝ[X] :=
  C (value p g j a) + C (slope p g j a) * (X - C a) + C (p.coeff 4) * (X - C a)^2

variable {p : ℝ[X]} {a g j : ℝ}

theorem eval_poles (g j t : ℝ) : (poles g j).eval t = (g-t)*(j-t) := by
  simp [poles]
  ring

theorem poles_pos (ha : a < g) (hj : g ≤ j) : 0 < (poles g j).eval a := by
  rw [eval_poles]
  exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans_le hj))

theorem eval_model (p : ℝ[X]) (g j a t : ℝ) :
    (model p g j a).eval t = value p g j a + slope p g j a*(t-a) + p.coeff 4*(t-a)^2 := by
  simp [model]

private theorem lower_degree (hd : p.natDegree ≤ 4) (g j a : ℝ) :
    (p - model p g j a * poles g j).natDegree ≤ 3 := by
  have h₁ : (model p g j a).natDegree ≤ 2 := by unfold model; compute_degree
  have h₂ : (poles g j).natDegree ≤ 2 := by unfold poles; compute_degree
  have h₃ : (model p g j a).coeff 2 = p.coeff 4 := by
    simp [model,pow_two,sub_mul,mul_sub]
  have h₄ : (poles g j).coeff 2 = 1 := by simp [poles,sub_mul,mul_sub]
  have h₅ := (natDegree_sub_le p (model p g j a * poles g j)).trans
    (max_le hd (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show i = 4 ∨ 4 < i by omega) with rfl | h
  · rw [coeff_sub,show 4 = 2 + 2 by rfl,coeff_mul_add_eq_of_natDegree_le h₁ h₂,h₃,h₄]
    simp
  exact coeff_eq_zero_of_natDegree_lt (h₅.trans_lt h)

/-- Value, slope and leading coefficient leave an affine quotient. -/
theorem divide (hd : p.natDegree ≤ 4) (ha : a < g) (hj : g ≤ j) :
    ∃ s : ℝ[X], s.natDegree ≤ 1 ∧ p - model p g j a * poles g j = (X - C a)^2 * s := by
  let r := p - model p g j a * poles g j
  have hp := (poles_pos ha hj).ne'
  have h₁ : r.eval a = 0 := by
    rw [show r = _ from rfl,eval_sub,eval_mul,eval_model]
    simp only [sub_self,mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      value,div_mul_cancel₀ _ hp]
  have h₂ : r.derivative.eval a = 0 := by
    have hm : (model p g j a).derivative.eval a = slope p g j a := by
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
  have hd' : r.natDegree ≤ 3 := lower_degree hd g j a
  rw [hr,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hn,natDegree_pow,
    natDegree_X_sub_C] at hd'
  omega

end
end SPR.N9.Envelope

