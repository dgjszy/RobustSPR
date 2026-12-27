import SPR.N9.PinCone.Physical

/-!
# Strict support at the middle weak root

The support line is shared by both sides. On removing one pole
the same property holds with a non-strict inequality.
-/
namespace SPR.N9.PinCone
open Polynomial Shift Set
noncomputable section
variable {s p q : ℝ} {D : Data} {M : ℝ[X]} {u : ℝ → ℝ}

theorem Strong.discount (hu : Strong s p u) :
    MonotoneOn (fun t => (p-t)*u t) (Ioo s p) := by
  obtain ⟨a,ha,e⟩ := hu
  intro x hx y hy hxy
  obtain ⟨b,hb,h⟩ := ha.step hx
  dsimp only
  rw [(e _ hx).2,(e _ hy).2,mul_div_cancel₀ _ (sub_pos.mpr hx.2).ne',
    mul_div_cancel₀ _ (sub_pos.mpr hy.2).ne',h y hy]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hxy) (hb.nn hy))

namespace Rising
abbrev Window (p : ℝ) := Ioo 0 p

theorem support (h : Rising D M p q) (hh : D.w 6 ∈ Window p) :
    price D true < ratio M p q (D.w 6) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Window p, t ≠ D.w 6 →
      ratio M p q (D.w 6) + (t-D.w 6) * d < ratio M p q t := by
  obtain ⟨c,u,hc,hu,e⟩ := h
  have ev := e _ hh
  rw [sub_self,zero_mul,add_zero] at ev
  refine ⟨ev.symm ▸ hc,u _,hu.pos hh,?_⟩
  intro t ht hn
  rw [ev,e t ht]
  apply add_lt_add_right
  rcases hn.lt_or_gt with h|h
  · exact mul_lt_mul_of_neg_left (hu.strict ht hh h) (sub_neg.mpr h)
  exact mul_lt_mul_of_pos_left (hu.strict hh ht h) (sub_pos.mpr h)

theorem chord (h : Rising D M p q) {x y : ℝ} (hs : 0 < x)
    (hx : x < D.w 6) (hy : D.w 6 < y) (hp : y < p) :
    ratio M p q x < ratio M p q (D.w 6) ∧
    ratio M p q (D.w 6) < ratio M p q y ∧
    (p-x) * (ratio M p q (D.w 6) - ratio M p q x) * (y-D.w 6) ≤
      (p-y) * (ratio M p q y - ratio M p q (D.w 6)) * (D.w 6-x) := by
  obtain ⟨c,u,hc,hu,e⟩ := h
  have h₁ : x ∈ Window p := ⟨hs,hx.trans (hy.trans hp)⟩
  have h₂ : y ∈ Window p := ⟨hs.trans (hx.trans hy),hp⟩
  have h₃ : D.w 6 ∈ Window p := ⟨hs.trans hx,hy.trans hp⟩
  rw [e _ h₁,e _ h₂,e _ h₃,sub_self,zero_mul,add_zero]
  refine ⟨add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr hx) (hu.pos h₁)),
    lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hy) (hu.pos h₂)),?_⟩
  have hh := mul_le_mul_of_nonneg_right (hu.discount h₁ h₂ (hx.trans hy).le)
    (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)).le
  dsimp only at hh
  linear_combination hh

end Rising
end
end SPR.N9.PinCone
