import SPR.N9.CutPrice.Bend

/-!
# The repeated - node difference of two positive exterior poles

Compute this for the actual earlier pin rather than bounding the slope
of the entire graph. Only the single derivative at v is used.
-/
namespace SPR.N9.CutPrice
noncomputable section
open Polynomial Set Filter Topology

variable {u v c j A B : ℝ} {Z : ℝ[X]} {f : ℝ → ℝ}

def rate (A B c j v : ℝ) := -(A / (v - c) ^ 2) + B / (j - v) ^ 2

def charge (A B c j u v : ℝ) :=
  A / (u - c) / (v - c) ^ 2 + B / (j - u) / (j - v) ^ 2

theorem slope_eq (hd : Z.natDegree ≤ 4) (hc : c < v) (hj : v < j)
    (he : ∀ᶠ t in 𝓝 v, f t = A / (t - c) + B / (j - t) - Z.eval t) :
    deriv f v = rate A B c j v - slope Z v := by
  have h := hasDerivAt_id' v
  have a := (hasDerivAt_const v A).div (h.sub_const c) (sub_pos.mpr hc).ne'
  have b := (hasDerivAt_const v B).div (h.const_sub j) (sub_pos.mpr hj).ne'
  rw [(((a.add b).sub (slope_at hd v)).congr_of_eventuallyEq he).deriv]
  simp [rate, neg_div]

theorem left_price (A : ℝ) (hc : c < u) (hu : u < v) :
    A / (u - c) - A / (v - c) - (u - v) * (-(A / (v - c) ^ 2)) =
      (u - v) ^ 2 * (A / (u - c) / (v - c) ^ 2) := by
  have h := sub_pos.mpr hc
  have k := sub_pos.mpr (hc.trans hu)
  field_simp
  ring

theorem right_price (B : ℝ) (hu : u < v) (hj : v < j) :
    B / (j - u) - B / (j - v) - (u - v) * (B / (j - v) ^ 2) =
      (u - v) ^ 2 * (B / (j - u) / (j - v) ^ 2) := by
  have h := sub_pos.mpr hj
  have k := sub_pos.mpr (hu.trans hj)
  field_simp
  ring

theorem joint (hd : Z.natDegree ≤ 4) (hc : c < u) (hu : u < v) (hj : v < j)
    (he : ∀ᶠ t in 𝓝 v, f t = A / (t - c) + B / (j - t) - Z.eval t)
    (ha : f u = A / (u - c) + B / (j - u) - Z.eval u) :
    f u - f v - (u - v) * deriv f v =
      (u - v) ^ 2 * (charge A B c j u v - bend Z u v) := by
  rw [ha, he.self_of_nhds, slope_eq hd (hc.trans hu) hj he]
  unfold rate charge
  linear_combination left_price A hc hu + right_price B hu hj - second hd u v

end
end SPR.N9.CutPrice
