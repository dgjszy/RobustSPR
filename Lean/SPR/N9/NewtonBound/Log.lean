import SPR.N9.NewtonBound.Input
import SPR.N9.CrossedPrice.Jet
import SPR.N9.PinCone.Physical

/-!
# Logarithmic derivative of the common ratio at the two marked points
-/
namespace SPR.N9.NewtonBound
noncomputable section
open Polynomial SPR.N8 Fourth CrossedPrice Filter Topology
variable {J W : ℝ[X]} {c d u v j b t p q : ℝ}

theorem rate_div {f g : ℝ → ℝ} {a e : ℝ} (hf : Rate t f a) (hg : Rate t g e)
    (h : g t ≠ 0) : Rate t (fun z => f z / g z) (a - e) := by
  unfold Rate at *
  convert hf.div hg h using 1
  field_simp

/-- All charged terms are original rates, including the full width. -/
def slope (c d u v j p q : ℝ) (W : ℝ[X]) (t : ℝ) :=
  weight c d u v t + Middle.slope W t - 1 / (j - t) + poles p q t

theorem ratio_rate (h : Jet J W c d u v j b t) (hd : J.natDegree ≤ 4)
    (hw : 0 < W.eval t) (ht : t < j) (hp : j < p) (hq : p < q) :
    Rate t (PinCone.ratio J p q) (slope c d u v j p q W t) := by
  have hv : Rate t (view J j) (weight c d u v t + Middle.slope W t) := by
    unfold Rate
    convert deriv_view hd ht using 1
    rw [h.value, h.deriv, Middle.slope]
    field_simp
    ring
  have h₁ := ht.trans hp
  have h₂ := h₁.trans hq
  have hb := ((Rate.linear h₁.ne).mul (Rate.linear h₂.ne)).square
  have he := rate_div (hv.mul (Rate.linear ht.ne)) hb
    (pow_ne_zero _ (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)).ne')
  have hd' : weight c d u v t + Middle.slope W t + 1 / (t - j) -
      2 * (1 / (t - p) + 1 / (t - q)) = slope c d u v j p q W t := by
    rw [slope, poles, ← neg_sub j t, ← neg_sub p t, ← neg_sub q t]
    simp only [div_neg]
    ring
  rw [hd'] at he
  unfold Rate at he ⊢
  have eq {z : ℝ} (hz : z < j) :
      view J j z * (j - z) / ((p - z) * (q - z)) ^ 2 = PinCone.ratio J p q z := by
    rw [view, div_mul_cancel₀ _ (sub_pos.mpr hz).ne', PinCone.ratio, PinCone.square,
      ← neg_sub z p, ← neg_sub z q, neg_mul_neg]
  rw [← eq ht]
  exact he.congr_of_eventuallyEq (by
    filter_upwards [gt_mem_nhds ht] with z hz
    exact (eq hz).symm)

end
end SPR.N9.NewtonBound
