import SPR.N9.NewtonBound.Carrier
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Both derivative directions for the same remainder

The lower direction uses the uncancelled late pole from the
strict cone. The upper direction uses the degree after both pairs.
-/
namespace SPR.N9.NewtonBound
noncomputable section
open Set PinCone Filter Topology

/-- The same constant C occurs at every t. The location h lies to the right. -/
structure Window (p q h t C F d : ℝ) : Prop where
  below : F < C
  lower : (1 / (h - t) - 2 / t - poles p q t) * (C - F) ≤ d
  upper : d ≤ (1 / (h - t) - 1 / (p - t)) * (C - F)

variable {p q h t d : ℝ} {f U R : ℝ → ℝ}

theorem directions (ht : t ∈ Ioo 0 p) (hh : t < h)
    (hu : Strong 0 p U) (hr : Form p 2 (poles p q) R)
    (eu : ∀ x ∈ Ioo 0 p, f x = f h + (x - h) * U x)
    (er : ∀ x ∈ Ioo 0 p, f x = f h + (x - h) * R x)
    (hd : HasDerivAt f d t) : Window p q h t (f h) (f t) d := by
  obtain ⟨a, ha, ha'⟩ := hr.rate ht
  have he : HasDerivAt f (1 * R t + (t - h) * a) t := by
    refine (HasDerivAt.const_add (f h)
      (((hasDerivAt_id' t).sub_const h).mul ha)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact er x hx
  have ht' : t ∈ Ioo 0 h ∩ Ioo 0 p := ⟨⟨ht.1, hh⟩, ht⟩
  have eq {x : ℝ} (hx : x ∈ Ioo 0 h ∩ Ioo 0 p) : R x = U x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.1.2.ne)
    linarith only [eu x hx.2, er x hx.2]
  have hm : MonotoneOn (fun x => (p - x) * R x) (Ioo 0 h ∩ Ioo 0 p) := by
    intro x hx y hy hxy
    dsimp only
    rw [eq hx, eq hy]
    exact hu.discount hx.2 hy.2 hxy
  have hb := hm.derivWithin_nonneg (x := t)
  rw [derivWithin_of_isOpen (isOpen_Ioo.inter isOpen_Ioo) ht'] at hb
  change 0 ≤ deriv ((fun x => p - x) * R) t at hb
  rw [(((hasDerivAt_id' t).const_sub p).mul ha).deriv] at hb
  norm_num at ha'
  have hg := hd.unique he
  have hv := er t ht
  have h₁ := sub_pos.mpr hh
  have h₂ := sub_pos.mpr ht.2
  have h₃ : 1 / (h - t) * (f h - f t) = R t := by
    rw [one_div, inv_mul_eq_div, div_eq_iff h₁.ne']
    linarith only [hv]
  have h₄ : f h - f t = (h - t) * R t := by linarith only [hv]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [eu t ht, mul_pos h₁ (hu.pos ht)]
  · rw [sub_mul, sub_mul, h₃, h₄]
    linarith only [hg, mul_le_mul_of_nonneg_left ha' h₁.le]
  · rw [sub_mul, h₃, h₄, one_div, inv_mul_eq_div, le_sub_comm, div_le_iff₀ h₂]
    rw [hg]
    linarith only [mul_nonneg h₁.le hb]

end
end SPR.N9.NewtonBound
