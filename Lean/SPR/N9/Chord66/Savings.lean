import SPR.N9.Chord66.Split

/-!
# Both late distances remain in the sharp estimate
-/
namespace SPR.N9.Chord66
noncomputable section

open SPR.N8.Fourth (Rate)
open Quartet

namespace Link
variable {u v β w Z : ℝ} {f g C : ℝ → ℝ}

theorem saving (h : Link u v β f g) (hb : β < u) (hv : u < v)
    (hw : v < w) (hz : w ≤ Z) (hc : DifferentiableAt ℝ C v)
    (he : ∀ t, g t*(w-t)-f t*(Z-t) = (t-u)*(t-v)*C t) :
    -(g v-f v)*(1+(u-β)/(w-u)) ≤ (v-β)*C v := by
  have hu : f u*(Z-u) = g u*(w-u) := (sub_eq_zero.mp (by simpa using he u)).symm
  have ht : f v*(Z-v) = g v*(w-v) := (sub_eq_zero.mp (by simpa using he v)).symm
  obtain ⟨a,b,ha,hb',hk⟩ := h.split hb hv hw hz hu ht
  unfold Rate at ha hb'
  have h₀ := (hb'.mul ((hasDerivAt_id' v).const_sub w)).sub
    (ha.mul ((hasDerivAt_id' v).const_sub Z))
  have h₁ := (((hasDerivAt_id' v).sub_const u).mul
    ((hasDerivAt_id' v).sub_const v)).mul hc.hasDerivAt
  rw [show g * (fun x => w-x) - f * (fun x => Z-x) =
    ((fun x => x-u)*(fun x => x-v))*C from funext he] at h₀
  have hh := h₀.unique h₁
  simp only [Pi.mul_apply,sub_self,mul_zero,zero_mul,zero_add,add_zero] at hh
  have hx : (v-u)*C v = f v*(Z-v)*(b-a)-(g v-f v) := by
    linear_combination -hh - b*ht
  have hp := sub_pos.mpr (hv.trans hw)
  field_simp
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  linarith only [mul_le_mul_of_nonneg_left hk h.fv.le,
    congrArg (fun t => (v-β)*(w-u)*t) hx,congrArg (fun t => (u-β)*t) ht]

end Link

end
end SPR.N9.Chord66
