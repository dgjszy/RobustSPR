import SPR.N9.CutPrice.Bound

/-!
# A test of the second fourth - cell jet using no earlier position

The recovered sextic is specified by the full polynomial identity.
The actual profile derivative may replace the uniform width estimate.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Set Filter Topology CutPrice

variable (M : Layout)

/-- A bound involving the second contact and exterior roots only. -/
theorem two_exteriors (h : M.tilted) :
    let c := M.D.w 3
    let j := M.D.w 7
    let s := M.D.w 4
    let v := M.fourH.t
    ∃ Y : ℝ[X], Y.natDegree ≤ 6 ∧ 0 < Y.coeff 6 ∧
      (∀ t, (M.D.Q true false).eval t = (M.five.t - t) ^ 2 * Y.eval t) ∧
      CutPrice.lower (Y.eval c / (j - c)) (Y.eval j / (j - c)) c j s v <
        CutPrice.cap (CutPrice.body Y c j) s v := by
  obtain ⟨Y, hd, hp, hr⟩ := M.sixth
  refine ⟨Y, hd, hp, hr,?_⟩
  have pos (t : ℝ) (ht : 0 < t) (hne : M.five.t ≠ t) : 0 ≤ Y.eval t := by
    have hh := (M.ok.sheet true false).nonneg t ht.le
    rw [hr] at hh
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hc := M.four.left 3 (by decide) (by decide)
  have hj := M.fourH.right 7 (by decide) (by decide)
  have he (t : ℝ) (ha : M.D.w 3 < t) (hb : t < M.five.t) :
      M.stripped t = Y.eval t / SupportCut.base (M.D.w 3) (M.D.w 7) t := by
    have ht := hb.trans (M.five.right 7 (by decide) (by decide))
    rw [M.strip_read hr ha hb, mul_div_cancel_left₀ _ (show SupportCut.base
      (M.D.w 3) (M.D.w 7) t ≠ 0 from (mul_pos (sub_pos.mpr ha) (sub_pos.mpr ht)).ne')]
  refine CutPrice.obstruction hd hp.le hc (M.four.left 4 (by decide) (by decide)) M.order_uv hj
    (pos _ (M.ok.wpos 3 (by decide) (by decide)) (M.five.left 3 (by decide) (by decide)).ne')
    (pos _ (M.ok.wpos 7 (by decide) (by decide)) (M.five.right 7 (by decide) (by decide)).ne)
    ?_ (he _ hc (M.order_uv.trans M.order_vx)) (M.strict_tilt h)
  filter_upwards [Ioo_mem_nhds (hc.trans M.order_uv) M.order_vx] with t ht
  exact he t ht.1 ht.2

end
end SPR.N9.FreePin.Layout
