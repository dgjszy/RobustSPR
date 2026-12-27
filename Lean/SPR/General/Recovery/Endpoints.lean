import SPR.General.Recovery.Ray
import SPR.General.Projective

/-!
# From the two opposite corners to both endpoint arrays
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {c : ℝ}

private theorem retrieve {p : ℕ} (i : Fin (length n p))
    (hl : select (part n p J.lower J.upper) (-1) i =
      c * select (part n p K.lower K.upper) (-1) i)
    (hu : select (part n p J.lower J.upper) 1 i =
      c * select (part n p K.lower K.upper) 1 i) :
    J.lower (power n p i) = c * K.lower (power n p i) ∧
    J.upper (power n p i) = c * K.upper (power n p i) := by
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · simp only [select,part,(Nat.even_iff.mpr h).neg_one_pow] at hl hu
    constructor <;> linarith only [hl,hu]
  simp only [select,part,(Nat.odd_iff.mpr h).neg_one_pow] at hl hu
  constructor <;> linarith only [hl,hu]

theorem endpoints (hc : 0 < c)
    (hl : point J (-1) 1 = C c * point K (-1) 1)
    (hu : point J 1 (-1) = C c * point K 1 (-1)) : Scaled K J := by
  refine ⟨c,hc,?_⟩
  have coeff {x y : ℝ} (h : point J x y = C c * point K x y) (i : Fin (n + 1)) :
      (point J x y).coeff i = c * (point K x y).coeff i := by rw [h,coeff_C_mul]
  apply each_power
  · intro i
    have h₁ := coeff hl (power n 0 i)
    have h₂ := coeff hu (power n 0 i)
    simp only [point,polynomial_coeff,join_even] at h₁ h₂
    exact retrieve i h₁ h₂
  intro i
  have h₁ := coeff hl (power n 1 i)
  have h₂ := coeff hu (power n 1 i)
  simp only [point,polynomial_coeff,join_odd] at h₁ h₂
  exact retrieve i h₂ h₁

/-- Identical exact images imply identical tests at every frequency. -/
theorem projective_accept (K : RawBox n) (t x y : ℝ) :
    Accept K t x y ↔ ∀ a, K.Projective a →
      0 < x * (evenAxis a).eval t + y * (oddAxis a).eval t := by
  have scale (a : ℝ[X]) {c : ℝ} (hc : 0 < c) :
      0 < x * (evenAxis (C c * a)).eval t + y * (oddAxis (C c * a)).eval t ↔
      0 < x * (evenAxis a).eval t + y * (oddAxis a).eval t := by
    rw [Regular.even_scale,Regular.odd_scale,eval_mul,eval_C,eval_mul,eval_C,
      mul_left_comm x, mul_left_comm y,← mul_add,mul_pos_iff_of_pos_left hc]
  constructor
  · intro h p hp
    obtain ⟨_,_,c,hc,ha⟩ := (K.projective_iff p).mp hp
    exact (scale p hc).mp (h _ ha)
  intro h a ha
  obtain ⟨p,hp,c,hc,rfl⟩ := K.projective_of_contains ha
  exact (scale p hc).mpr (h p hp)

theorem Scaled.projective (h : Scaled K J) (a : ℝ[X]) :
    K.Projective a ↔ J.Projective a := by
  obtain ⟨c,hc,h⟩ := h
  simp only [RawBox.Projective,(h _).1,(h _).2,mul_assoc,mul_le_mul_iff_right₀ hc]

theorem Scaled.support (h : Scaled K J) (i : Fin (n + 1)) :
    K.lower i < K.upper i ↔ J.lower i < J.upper i := by
  obtain ⟨c,hc,h⟩ := h
  rw [(h i).1,(h i).2,mul_lt_mul_iff_right₀ hc]

end
end SPR.General.Recovery
