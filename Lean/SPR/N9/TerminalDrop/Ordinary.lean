import SPR.N9.HeadTail.Physical

/-!
# A fourth-degree price even on the true reciprocal chart
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Fourth Filter Topology

private theorem derivative_bound {E : ℝ[X]} (h : Middle.Width E) {t : ℝ} (ht : 0 < t) :
    t * E.derivative.eval t ≤ 4 * E.eval t := by
  have hd := h.degree
  have hd' := E.natDegree_derivative_le
  rw [eval_eq_sum_range' (show E.derivative.natDegree < 4 by omega),
    eval_eq_sum_range' (show E.natDegree < 5 by omega)]
  norm_num [Finset.sum_range_succ,coeff_derivative]
  linarith only [h.coeff 0,mul_nonneg (h.coeff 1) ht.le,mul_nonneg (h.coeff 2) (sq_nonneg t),
    mul_nonneg (h.coeff 3) (pow_nonneg ht.le 3)]

def paidWidth := taylor M.zero (M.D.W false)
theorem price_width : Middle.Width M.paidWidth :=
  Origin.moved_width M.pos ⟨natDegree_sub_le_of_le (M.ok.deg _ _) (M.ok.deg _ _),
    M.ok.widths _,M.ok.pos _⟩

theorem aq : M.a < M.q := M.aη.trans (M.ηπ.trans
  (M.πK.trans (M.Kx.trans (M.xp.trans M.pq))))
theorem bq : M.b < M.q := M.bc.trans (M.cπ.trans
  (M.πK.trans (M.Kx.trans (M.xp.trans M.pq))))
theorem yq : M.y < M.q := M.yj.trans (M.jp.trans M.pq)
theorem ap : 0 < M.a := M.zpos.trans M.za
theorem bp : 0 < M.b := M.ap.trans (M.aη.trans M.ηb)
theorem qp : 0 < M.q := M.ap.trans M.aq

theorem upper_charge : Middle.slope M.paidWidth M.q ≤ 4 / M.q := by
  rw [Middle.slope,div_le_div_iff₀ (M.price_width.pos _ M.qp) M.qp,mul_comm _ M.q]
  exact derivative_bound M.price_width M.qp

theorem price_rate : Rate M.q (fun t => M.paidWidth.eval t)
    (Middle.slope M.paidWidth M.q) := by
  unfold Rate Middle.slope
  rw [mul_div_cancel₀ _ (M.price_width.pos _ M.qp).ne']
  exact M.paidWidth.hasDerivAt _

end
end SPR.N9.FreePin.Layout
