import SPR.N9.Earlier.Physical

/-!
# A tangent obstruction and its interval form

The actual earlier location must lie on or below the tangent. A
strict supporting tangent throughout the lower interval rules it out.
-/
namespace SPR.N9.FreePin.Layout
open Polynomial Shift Terminal.Frame Earlier Set SPR.N8
noncomputable section
variable (M : Layout)

theorem earlier_tangent
    (h : (M.D.w 5 - M.four.t) * loss M.four.t M.fourH.t ≤ 4 * M.fourH.t ^ 3) :
    M.profile M.four.t ≤ M.profile M.fourH.t +
      (M.four.t - M.fourH.t) * deriv M.profile M.fourH.t := by
  have hw := M.width_positive
  have hg := hw.slope_nonneg M.fourH.pos
  have hp := hw.pos M.fourH.t M.fourH.pos
  have hr : 0 ≤ (M.D.W false).derivative.eval M.fourH.t := by
    rw [Middle.slope,le_div_iff₀ hp,zero_mul] at hg
    exact hg
  exact Earlier.rising M.four.pos M.order_uv (M.fourH.right 5 (by decide) (by decide))
    hw.coeff hw.degree hr M.lop (M.equal_at M.four) (M.equal_at M.fourH)
    (M.contact_at M.fourH) h

/-- The condition quantifies only over the interval from the second
weak quartic root to the later contact, excluding both endpoints. -/
theorem avoid_tangent
    (h : ∀ t ∈ Ioo (M.D.w 4) M.fourH.t,
      M.profile M.fourH.t + (t - M.fourH.t) * deriv M.profile M.fourH.t < M.profile t) :
    M.fourH.t < 3 * (M.D.w 5 - M.fourH.t) := by
  by_contra! hv
  exact (not_lt.mpr (M.earlier_tangent (Earlier.ceiling M.four.pos M.order_uv hv)))
    (h _ ⟨M.four.left 4 (by decide) (by decide),M.order_uv⟩)

end
end SPR.N9.FreePin.Layout
