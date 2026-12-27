import SPR.N9.LinePrice.Joint
import SPR.N9.Origin115.Single
import SPR.N9.Initial115.Growth

/-!
# First derivative and the unshifted pole in the third contact

Both charts have the same reduction. The bound is used before
discarding any late-root ratio.
-/
noncomputable section
namespace SPR.N9.OuterOdds
open Twelve SPR.N8

variable {a b r m : ℝ}

theorem two_small (hr : 0 < r) (ha : r < a) (hb : a < b) (hm : b < m)
    (h : a*b*m < 2*((a-r)*(b-r)*(m-r))) :
    2*r < a ∧ a*b < 2*((a-r)*(b-r)) := by
  have hp := hr.trans (ha.trans hb)
  have hv := mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hb))
  have hx : a*b < 2*((a-r)*(b-r)) := by
    apply (mul_lt_mul_iff_left₀ (hp.trans hm)).mp
    linarith only [h,mul_pos hv hr]
  refine ⟨(mul_lt_mul_iff_left₀ hp).mp ?_,hx⟩
  linarith only [hx,mul_pos (sub_pos.mpr ha) hr]

variable (C : Pole44.Chart) (hs : C.row = 6)
include hs

theorem early_pair :
    2*(C.r-C.τ) < C.a-C.τ ∧
    (C.a-C.τ)*(C.b-C.τ) < 2*((C.a-C.r)*(C.b-C.r)) := by
  have ht := C.τr
  have h₁ := two_small (sub_pos.mpr ht) (sub_lt_sub_right C.ra C.τ)
    (sub_lt_sub_right C.ab C.τ)
    (sub_lt_sub_right ((C.bc.trans C.cw).trans C.wm) C.τ)
  simp only [sub_sub_sub_cancel_right C.a C.r C.τ, sub_sub_sub_cancel_right C.b C.r C.τ, sub_sub_sub_cancel_right C.m C.r C.τ] at h₁
  exact h₁ (C.two_prices hs).1

/-- The loss from moving the first contact cancels the pole b/(b - τ). -/
theorem discount :
    (C.τ-C.α)/C.τ * C.b < C.b-C.τ := by
  obtain ⟨L,h,_⟩ := C.real_live hs
  let D := C.capture hs L
  have hn : ∀ t, 0 ≤ t → 0 ≤ D.S t := by
    intro t ht
    apply nonneg_of_mul_nonneg_right _ (C.sp false)
    rw [← C.lowerChart hs L]
    exact (C.sheet true false).nonneg _ ht
  obtain ⟨hp,hq⟩ := early_pair C hs
  have hw := (D.gap_cost D.τa D.ab').trans (D.opening_gain h hn hp hq)
  change 1/(C.b-C.τ) < 1/(C.τ-C.α) - 1/C.τ at hw
  have ht := C.τp
  have ha := sub_pos.mpr C.ατ
  have hb := sub_pos.mpr (C.τr.trans (C.ra.trans C.ab))
  field_simp at hw ⊢
  linarith only [hw]

end SPR.N9.OuterOdds
end
