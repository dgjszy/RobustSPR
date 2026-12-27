import SPR.N9.PinCone.Pairs
import SPR.N9.SupportCut.Quotient

/-!
# Quartic obstruction in the two orientations of the free pair

All distances are in the unshifted chart. The displayed polynomial is
specified by its values on the entire line, without dividing at a pole.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial Set Filter Topology SupportCut

variable (M : Layout)

/-- Dividing the true spectrum by the square at the fifth cell. -/
theorem sixth : ∃ Y : ℝ[X], Y.natDegree ≤ 6 ∧ 0 < Y.coeff 6 ∧
    ∀ t, (M.D.Q true false).eval t = (M.five.t - t) ^ 2 * Y.eval t := by
  have ht : M.first.t < M.five.t :=
    (M.first.right 4 (by decide) (by decide)).trans (M.five.left 4 (by decide) (by decide))
  obtain ⟨J, hJ⟩ := PinCone.pair (M.ok.sheet true false) M.first.pos ht
    (M.first.zero _ _ (by decide) (by decide)) (M.five.zero _ _ (by decide) (by decide))
  refine ⟨(X - C M.first.t) ^ 2 * J,?_,?_,?_⟩
  · exact natDegree_mul_le_of_le (m := 2) (by compute_degree!) hJ.sheet.degree
  · have he : ((X - C M.first.t) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, natDegree_X_sub_C]
    have hmon := ((monic_X_sub_C M.first.t).pow 2).coeff_natDegree
    rw [he] at hmon
    rw [show 6 = 2 + 4 from rfl, coeff_mul_add_eq_of_natDegree_le he.le hJ.sheet.degree,
      hmon, one_mul, hJ.top, M.ok.lead_eq]
    exact mul_pos M.ok.lead (M.ok.top _ _)
  intro t
  rw [hJ.read, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  unfold PinCone.square
  ring

theorem strip_read {Y : ℝ[X]}
    (hY : ∀ t, (M.D.Q true false).eval t = (M.five.t - t) ^ 2 * Y.eval t)
    {t : ℝ} (hc : M.D.w 3 < t) (hx : t < M.five.t) :
    Y.eval t = base (M.D.w 3) (M.D.w 7) t * M.stripped t := by
  have hj := hx.trans (M.five.right 7 (by decide) (by decide))
  have ha := sub_pos.mpr hc
  have hb := sub_pos.mpr hj
  have he := sub_pos.mpr hx
  unfold stripped profile Earlier.fee base
  rw [hY]
  field_simp

/-- The quotient has to attain a negative value strictly inside the fourth cell. -/
theorem quartic_cut (h : M.shallow) :
    ∃ R : ℝ[X], R.natDegree ≤ 4 ∧ R.eval M.four.t < 0 ∧
      ∀ t, (M.D.Q true false).eval t = (M.five.t - t) ^ 2 *
        (base (M.D.w 3) (M.D.w 7) t * SupportCut.line M.stripped M.fourH.t t +
          (t - M.fourH.t) ^ 2 * R.eval t) := by
  obtain ⟨Y, hy, _, hr⟩ := M.sixth
  have hc := M.four.left 3 (by decide) (by decide)
  have hj := M.fourH.right 7 (by decide) (by decide)
  have ht : DifferentiableAt ℝ M.stripped M.fourH.t := by
    refine (M.contact_at M.fourH).differentiableAt.div
      (d := fun t => (M.five.t - t) ^ 2) ?_ (sq_pos_of_pos (sub_pos.mpr M.order_vx)).ne'
    fun_prop
  have hh : ∀ᶠ t in 𝓝 M.fourH.t, Y.eval t = base (M.D.w 3) (M.D.w 7) t * M.stripped t := by
    filter_upwards [Ioo_mem_nhds (hc.trans M.order_uv) M.order_vx] with t hmem
    exact M.strip_read hr hmem.1 hmem.2
  obtain ⟨R, hd, hneg, he⟩ := quotient hy hc M.order_uv hj hh
    (M.strip_read hr hc (M.order_uv.trans M.order_vx)) ht (M.strict_drop h)
  exact ⟨R, hd, hneg, fun t => by rw [hr, he]⟩

end
end SPR.N9.FreePin.Layout
