import SPR.N9.Minor.Third

/-!
# A positive physical intercept strengthens the strict sign
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def quadratic (a b c t : ℝ) := a + t * (b + t * c)
def rem (b a t : ℝ) := a / (b + t)

theorem quadraticD (a b c t : ℝ) :
    HasDerivAt (quadratic a b c) (b + 2 * t * c) t := by
  have h := hasDerivAt_id' t
  convert! (h.mul ((h.mul_const c).const_add b)).const_add a using 1
  ring

theorem quadratic_eq (a b c : ℝ) :
    L.Smooth (quadratic a b c) ∧ L.front (quadratic a b c) = 0 ∧
    L.back (quadratic a b c) = 0 := by
  refine ⟨⟨(quadraticD a b c _).differentiableAt,(quadraticD a b c _).differentiableAt,
    (quadraticD a b c _).differentiableAt⟩,?_,?_⟩
  · simp only [front,P,J,(quadraticD a b c _).deriv,quadratic]
    ring
  · simp only [back,U,V,(quadraticD a b c _).deriv,quadratic,F]
    ring

theorem remD {b t : ℝ} (a : ℝ) (hp : 0 < b + t) :
    HasDerivAt (rem b a) (-a / (b + t) ^ 2) t := by
  simpa only [rem,zero_mul,zero_sub,mul_one] using!
    (hasDerivAt_const t a).fun_div ((hasDerivAt_id' t).const_add b) hp.ne'

theorem correction {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    L.Smooth (rem b a) ∧ L.back (rem b a) < 0 ∧
    L.e ^ 2 * L.front (rem b a) < L.F ^ 2 * L.back (rem b a) := by
  have h₀ := remD a (show 0 < b + 0 by positivity)
  have h₁ := remD a (show 0 < b + 1 by positivity)
  have h₂ := remD a (add_pos hb L.Fp)
  have H : L.back (rem b a) = -(a * L.e ^ 3) / ((b + 1) ^ 2 * (b + L.F) ^ 2) := by
    unfold back U V
    rw [h₁.deriv,h₂.deriv]
    have hf := L.Fp
    unfold rem
    field_simp
    ring
  have K : L.front (rem b a) = -(a * L.e * L.F ^ 2) / (b ^ 2 * (b + 1) * (b + L.F)) := by
    unfold front P J
    rw [h₀.deriv]
    have hf := L.Fp
    unfold rem
    rw [add_zero]
    field_simp
    ring
  have he := L.ep
  have hf := L.Fp
  refine ⟨⟨h₀.differentiableAt,h₁.differentiableAt,h₂.differentiableAt⟩,?_,?_⟩
  · rw [H]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  · rw [H,K]
    field_simp
    nlinarith only [hb,hf,mul_pos hb hf]

end Site

end
end SPR.N9.Minor

