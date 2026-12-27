import SPR.N9.Opposed.Jet

/-!
# Two expansions compared without cancelling a second derivative
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Ratio SPR.General.RadiusBound

/-- The same polynomial is divided by the same positive double factor. -/
theorem tangency {P : ℝ[X]} {v : ℝ} (hp : Sheet P 9) (hv : 0 < v)
    (he : P.eval v = 0) :
    P.derivative.eval v = 0 ∧ 0 ≤ P.derivative.derivative.eval v := by
  obtain ⟨q,hq,h⟩ := Sheet.divide (m := 7) (k := 1) (r := fun _ ↦ v) hp
    (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ hv) (fun _ ↦ he)
  have hq' : P = (X-C v)*(X-C v)*q := by simpa [nodeProduct,sq] using hq
  rw [hq']
  simpa [derivative_mul] using h.nonneg v hv.le

structure Contact (P : ℝ[X]) (v d a b c : ℝ) : Prop where
  positive : 0 ≤ b
  identity : ∀ w : ℝ, (a-w)*3*b + 2*c > 0 →
    d^3 * P.derivative.derivative.derivative.eval v >
      3*w*d^2 * P.derivative.derivative.eval v
  reverse : ∀ w : ℝ, (a-w)*3*b + 2*c < 0 →
    d^3 * P.derivative.derivative.derivative.eval v <
      3*w*d^2 * P.derivative.derivative.eval v

theorem joint {P F G : ℝ[X]} {v d a b c x y z : ℝ} (hp : Sheet P 9) (hv : 0 < v)
    (he : P.eval v = 0) (eq : P = F - G) (hf : 0 < F.eval v)
    (h : Jet v d F a b c) (k : Jet v d G x y z) :
    a = x ∧ Contact P v d a (y-b) (c-z) := by
  obtain ⟨h₁,h₂⟩ := tangency hp hv he
  have hm : G.eval v = F.eval v := by rw [eq,eval_sub] at he; linarith
  have hx := k.one
  rw [hm] at hx
  have ha : a = x := by
    rw [eq,map_sub,eval_sub] at h₁
    exact mul_left_cancel₀ hf.ne' (h.one.symm.trans (by rw [sub_eq_zero.mp h₁,hx]))
  subst x
  have hy := k.two
  have hz := k.three
  rw [hm] at hy hz
  have h₃ : d^2 * P.derivative.derivative.eval v = F.eval v * (y-b) := by
    rw [eq,map_sub,map_sub,eval_sub,mul_sub,h.two,hy]
    ring
  have h₄ : d^3 * P.derivative.derivative.derivative.eval v =
      F.eval v * (a*3*(y-b)+2*(c-z)) := by
    rw [eq,map_sub,map_sub,map_sub,eval_sub,mul_sub,h.three,hz]
    ring
  refine ⟨rfl,nonneg_of_mul_nonneg_right (h₃ ▸ mul_nonneg (sq_nonneg d) h₂) hf,?_,?_⟩
  · intro w hw
    rw [h₄,mul_assoc (3*w),h₃]
    linarith only [mul_pos hf hw]
  intro w hw
  rw [h₄,mul_assoc (3*w),h₃]
  linarith only [mul_neg_of_pos_of_neg hf hw]

end
end SPR.N9.Opposed

