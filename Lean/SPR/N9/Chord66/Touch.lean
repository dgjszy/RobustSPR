import SPR.N9.Chord66.Factors

/-!
# Applying the product comparison where the two readings coincide
-/
namespace SPR.N9.Chord66
noncomputable section

open SPR.N8.Fourth (Rate)
open Quartet

namespace Link

variable {u v β w : ℝ} {f g : ℝ → ℝ}

theorem scale (h : Link u v β f g) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Link u v β (fun t => p*f t) (fun t => q*g t) := by
  obtain ⟨a,b,ha,hb,hs⟩ := h.slope
  refine ⟨mul_pos hp h.fu,mul_pos hp h.fv,mul_pos hq h.gu,mul_pos hq h.gv,?_,a,b,?_,?_,?_⟩
  · rw [mul_mul_mul_comm,mul_mul_mul_comm p (f u)]
    exact mul_le_mul_of_nonneg_left h.mono (mul_pos hp hq).le
  · unfold Rate at *
    simpa only [mul_assoc] using ha.const_mul p
  · unfold Rate at *
    simpa only [mul_assoc] using hb.const_mul q
  · linarith only [mul_le_mul_of_nonneg_left hs (mul_pos hp hq).le]

theorem meet (h : Link u v β f g) (hv : u < v)
    (hu : f u = g u*(w-u)) (hw : f v = g v*(w-v)) :
    ∃ a b, Rate v f a ∧ Rate v g b ∧
      2*(u-β) ≤ (v-β)*((w-u)+(w-v))*(b-a) := by
  obtain ⟨a,b,ha,hb,hs⟩ := h.slope
  refine ⟨a,b,ha,hb,?_⟩
  rw [hu,hw] at hs
  apply le_of_mul_le_mul_left _
    (mul_pos (mul_pos h.gu h.gv) (sub_pos.mpr hv))
  linarith only [hs]

theorem remainder {C : ℝ → ℝ} (h : Link u v β f g) (hv : u < v)
    (hc : DifferentiableAt ℝ C v)
    (he : ∀ t, g t*(w-t)-f t = (t-u)*(t-v)*C t) :
    ∃ a b, 2*(u-β) ≤ (v-β)*((w-u)+(w-v))*(b-a) ∧
      (v-u)*C v = f v*(b-a) - g v := by
  have hu : f u = g u*(w-u) := (sub_eq_zero.mp (by simpa using he u)).symm
  have hw : f v = g v*(w-v) := (sub_eq_zero.mp (by simpa using he v)).symm
  obtain ⟨a,b,ha,hb,hk⟩ := h.meet hv hu hw
  refine ⟨a,b,hk,?_⟩
  unfold Rate at ha hb
  have h₀ := (hb.mul ((hasDerivAt_id' v).const_sub w)).sub ha
  have h₁ := (((hasDerivAt_id' v).sub_const u).mul
    ((hasDerivAt_id' v).sub_const v)).mul hc.hasDerivAt
  rw [show g * (fun x => w-x) - f =
    ((fun x => x-u)*(fun x => x-v))*C from funext he] at h₀
  have hh := h₀.unique h₁
  simp only [Pi.mul_apply,sub_self,mul_zero,zero_mul,zero_add,add_zero] at hh
  rw [hw] at hh ⊢
  linarith only [hh]

end Link

end
end SPR.N9.Chord66
