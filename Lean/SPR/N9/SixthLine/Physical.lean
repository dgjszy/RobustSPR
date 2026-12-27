import SPR.N9.SixthLine.Bridge

/-!
# The actual fifth reading after removing the leading quadratic

The third upper contact is at m. It is used in the square, not as
the last weak root. No reversal of the ordinary widths is performed here.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Shift SixthLine Filter Topology

variable (M : Layout)

def markedSquare := SixthLine.square M.low.t M.high.t M.six.t

def sixthSupport := Supports (M.D.w 2) (M.D.w 4) (M.D.w 7)
  M.low.t M.high.t M.six.t M.fourH.t M.five.t

def sixthProduct := combined (M.D.w 2) (M.D.w 4) (M.D.w 7)
  M.low.t M.high.t M.six.t ((M.D.P true).coeff 4) (M.D.w 8) (M.D.W true)

theorem sixth_order :
    M.high.t < M.fourH.t ∧ M.fourH.t < M.five.t ∧
    M.five.t < M.D.w 6 ∧ M.D.w 6 < M.six.t ∧ M.six.t < M.D.w 7 :=
  ⟨(M.high.right 3 (by decide) (by decide)).trans (M.fourH.left 3 (by decide) (by decide)),
    (M.fourH.right 5 (by decide) (by decide)).trans (M.five.left 5 (by decide) (by decide)),
    M.five.right 6 (by decide) (by decide), M.six.left 6 (by decide) (by decide),
    M.six.right 7 (by decide) (by decide)⟩

namespace Tail
variable {M} {L : ℝ[X]} (H : M.Tail L)
include H

theorem sixth_read {t : ℝ} (hb : M.high.t < t) (ht : t ≤ M.D.w 6) :
    (M.D.Q true false).eval t =
      M.markedSquare t * (L.eval t - (M.D.w 6 - t) * M.sixthProduct t) := by
  have hh := M.ok.mono 6 7 (by decide) (by decide) (by decide)
  have e : (M.D.Q true false).eval t =
      M.upperSheet.eval t - (M.D.P true).eval t * (M.D.W true).eval t := by
    simp only [upperSheet, Data.Q, Data.W, eval_add, eval_mul, eval_sub]
    ring
  rw [e, H.reconstruction, M.ok.hi_eval]
  unfold markedSquare sixthProduct
  rw [mul_sub (square M.low.t M.high.t M.six.t t),
    SixthLine.factor hh ht (M.order_ab.trans hb) hb M.sixth_order.2.2.2.1]
  rfl

/-- Value and supporting inequality at the same sixth contact. -/
theorem sixth_minimum :
    L.eval M.five.t = (M.D.w 6 - M.five.t) * M.sixthProduct M.five.t ∧
    ∀ᶠ t in 𝓝 M.five.t, (M.D.w 6 - t) * M.sixthProduct t ≤ L.eval t := by
  obtain ⟨hb, hv, hx, hm, _⟩ := M.sixth_order
  have hu := hb.trans hv
  have hs {t : ℝ} (h₁ : M.high.t < t) (h₂ : t ≤ M.D.w 6) :
      0 < M.markedSquare t :=
    square_pos (M.order_ab.trans h₁) h₁ (h₂.trans_lt hm)
  have hz := M.five.zero true false (by decide) (by decide)
  rw [H.sixth_read hu hx.le] at hz
  have h₀ := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hs hu hx.le).ne')
  have h₁ : ∀ᶠ t in 𝓝 M.five.t,
      (M.D.w 6 - t) * M.sixthProduct t ≤ L.eval t := by
    filter_upwards [lt_mem_nhds hu, gt_mem_nhds hx] with t ha hd
    have he := (M.ok.sheet true false).nonneg t (M.high.pos.trans ha).le
    rw [H.sixth_read ha hd.le] at he
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (hs ha hd.le))
  exact ⟨h₀, h₁⟩

theorem sixth_height (hg : M.sixthSupport) :
    (M.D.Q true false).eval M.fourH.t * (M.D.w 6 - M.five.t) ^ 2 *
        M.markedSquare (M.D.w 6) ≤
      M.upperSheet.eval (M.D.w 6) * (M.five.t - M.fourH.t) ^ 2 *
        M.markedSquare M.fourH.t := by
  obtain ⟨hb, hv, hx, hm, _⟩ := M.sixth_order
  have hu := hb.trans hv
  have hh := M.ok.mono 6 7 (by decide) (by decide) (by decide)
  have hl := M.ok.mono 7 8 (by decide) (by decide) (by decide)
  have hs {t : ℝ} (h₁ : M.high.t < t) (h₂ : t ≤ M.D.w 6) :
      0 < M.markedSquare t :=
    square_pos (M.order_ab.trans h₁) h₁ (h₂.trans_lt hm)
  obtain ⟨h₀, h₁⟩ := H.sixth_minimum
  have hvh := hv.trans hx
  have h₂ := SixthLine.reduction H.bound.degree M.fourH.pos hv hx
    (M.fourH.left 2 (by decide) (by decide)) (M.fourH.left 4 (by decide) (by decide))
    (hx.trans hh) (M.order_ab.trans hb) hb (hx.trans hm) M.ok.lead.le hl.le
    (M.ok.widths true) hg h₀ h₁
  rw [H.sixth_read hb hvh.le, H.reconstruction]
  change M.markedSquare _ * _ * _ * _ ≤ M.markedSquare _ * _ * _ * _
  unfold sixthProduct
  convert mul_le_mul_of_nonneg_left h₂
    (mul_pos (hs hb hvh.le) (hs (hu.trans hx) le_rfl)).le using 1 <;> ring

end Tail
end
end SPR.N9.FreePin.Layout
