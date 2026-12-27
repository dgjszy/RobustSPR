import SPR.N9.Quartic115.Forms

/-!
# Removing exactly two squares on the lower sheet
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

theorem lower_divide (hv : (M.moved L).Live) :
    ∃ W : ℝ → ℝ, Continuous W ∧ (∀ t, 0 < t → 0 ≤ W t) ∧
      (∀ t, (M.moved L).m < t → 0 < W t) ∧
      ∀ t, M.lowerCost L t = ((t-(M.moved L).τ)*(t-(M.moved L).x))^2*W t := by
  let D := M.moved L
  obtain ⟨P,hd,_,he⟩ := M.norm_form L hv
  have hn : Early.Ray P := by
    refine ⟨(M.lower_origin L).trans_eq (he _),fun t ht => ?_⟩
    rw [← he]
    exact M.lower_nonneg L ht
  have h₁ : P.eval D.τ = 0 := by
    rw [← he,lowerCost,show (M.moved L).S D.τ = 0 from hv.first,mul_zero]
  have h₂ : P.eval D.x = 0 := by
    rw [← he,lowerCost,show (M.moved L).S D.x = 0 from hv.middle,mul_zero]
  obtain ⟨W,hw⟩ := Head.extract hn hd (D.αp.trans D.ατ) D.τx h₁ h₂
  have hf (t : ℝ) : M.lowerCost L t = ((t-D.τ)*(t-D.x))^2*W.eval t := by
    rw [he,hw.factor]
    ring
  refine ⟨fun t => W.eval t,W.continuous,fun _ ht => hw.ray.nonneg _ ht.le,?_,hf⟩
  intro t ht
  exact pos_of_mul_pos_right ((M.lower_late L hv ht).trans_eq (hf t)) (sq_nonneg _)

end
end SPR.N9.FreePin.Layout
