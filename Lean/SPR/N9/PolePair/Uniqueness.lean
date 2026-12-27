import SPR.N9.PolePair.Cut
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two interior minima kill all four coefficients of the cubic
-/

namespace SPR.N9.PolePair

noncomputable section


open Filter Topology

variable {u v r s k A B C D x : ℝ} {f g : ℝ → ℝ}

theorem derivative (A B C D x : ℝ) :
    HasDerivAt (poly A B C D) (3 * A * x ^ 2 + 2 * B * x + C) x := by
  have h := hasDerivAt_id' x
  convert! (((((h.const_mul A).add_const B).mul h).add_const C).mul h).add_const D using 1
  simp only [Pi.mul_apply]
  ring

theorem at_zero (hx : x = u ∨ x = v) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ W u v t * g t) 0 x := by
  have h := hasDerivAt_id' x
  have hm := ((((h.sub_const u).pow 2).mul ((h.sub_const v).pow 2))).mul hg.hasDerivAt
  rcases hx with rfl|rfl <;> simpa [W] using! hm

theorem vanish (hrs : r < s) (hs : s < x) (hk : x < k)
    (hx : x = u ∨ x = v) (hg : DifferentiableAt ℝ g x)
    (hf : ∀ t, s < t → t < k → 0 ≤ f t) (hz : f x = 0)
    (he : ∀ t < k, r ≠ t → s ≠ t → f t = poly A B C D t + W u v t * g t) :
    poly A B C D x = 0 ∧ 3 * A * x ^ 2 + 2 * B * x + C = 0 := by
  have heq := (he x hk (hrs.trans hs).ne hs.ne).symm.trans hz
  have h₀ : W u v x = 0 := by rcases hx with rfl|rfl <;> simp [W]
  have hm : IsLocalMin (fun t ↦ poly A B C D t + W u v t * g t) x := by
    filter_upwards [lt_mem_nhds hs,gt_mem_nhds hk] with t hl hh
    rw [heq,← he t hh (hrs.trans hl).ne hl.ne]
    exact hf t hl hh
  have h₁ := hm.hasDerivAt_eq_zero ((derivative A B C D x).add (at_zero hx hg))
  exact ⟨by simpa [h₀] using heq,by simpa using h₁⟩

theorem Cut.unique (h : Cut u v r s k f g A B)
    (hr : r < s) (hs : s < u) (hu : u < v) (hv : v < k)
    (hf : ∀ t, s < t → t < k → 0 ≤ f t) (hz : f u = 0) (hy : f v = 0)
    (hg : ∀ t, s < t → t < k → DifferentiableAt ℝ g t) :
    A = 0 ∧ B = 0 ∧ ∀ t < k, r ≠ t → s ≠ t → f t = W u v t * g t := by
  obtain ⟨C,D,H⟩ := h
  obtain ⟨h₁,h₂⟩ := vanish hr hs (hu.trans hv) (Or.inl rfl) (hg u hs (hu.trans hv)) hf hz H
  obtain ⟨h₃,h₄⟩ := vanish hr (hs.trans hu) hv (Or.inr rfl) (hg v (hs.trans hu) hv) hf hy H
  have h₀ := sub_ne_zero.mpr hu.ne
  unfold poly at h₁ h₃
  have ha : A = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 h₀)
    linear_combination (u - v) * (h₂ + h₄) - 2 * (h₁ - h₃)
  subst A
  have hb : B = 0 := by
    apply mul_left_cancel₀ h₀
    linear_combination (h₂ - h₄) / 2
  subst B
  have hc : C = 0 := by simpa using h₂
  subst C
  have hd : D = 0 := by simpa using h₁
  subst D
  exact ⟨rfl,rfl,fun t ht hr hs ↦ by simpa [poly] using H t ht hr hs⟩

end
end SPR.N9.PolePair

