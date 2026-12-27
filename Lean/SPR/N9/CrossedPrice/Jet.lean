import SPR.N9.CrossedPrice.Identity

/-!
# Recovering both jets from a single width

The common upper spectrum vanishes at the two exterior contacts t.
Only its nonnegativity in a neighbourhood of each contact is needed.
-/
namespace SPR.N9.CrossedPrice
noncomputable section
open Polynomial SPR.N8 Fourth Filter Topology

variable {t c d u v j b : ℝ} {M W : ℝ[X]}

def denom (u v t : ℝ) := ((u - t) * (v - t)) ^ 2

def axes (c d t : ℝ) := (c - t) * (d - t)

def ratio (c d u v t : ℝ) := axes c d t / denom u v t

def weight (c d u v t : ℝ) :=
  1 / (t - c) + 1 / (t - d) - 2 * (1 / (t - u) + 1 / (t - v))

/-- The common value and derivative of a rational reading. -/
structure Jet (M W : ℝ[X]) (c d u v j b t : ℝ) : Prop where
  value : view M j t = b * ratio c d u v t * W.eval t
  deriv : bill M j t = b * ratio c d u v t *
    (W.derivative.eval t + weight c d u v t * W.eval t)

theorem extract (hd : M.natDegree ≤ 4)
    (ht : t < j) (hc : t ≠ c) (he : t ≠ d) (hu : t ≠ u) (hv : t ≠ v)
    (hz : denom u v t * view M j t = b * axes c d t * W.eval t)
    (hn : ∀ᶠ y in 𝓝 t, b * axes c d y * W.eval y ≤ denom u v y * view M j y) :
    Jet M W c d u v j b t := by
  have hp : 0 < denom u v t := sq_pos_of_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hu.symm) (sub_ne_zero.mpr hv.symm))
  have hm : IsLocalMin
      (fun y => denom u v y * view M j y - b * axes c d y * W.eval y) t := by
    filter_upwards [hn] with y hy
    change denom u v t * view M j t - b * axes c d t * W.eval t ≤ _
    rw [hz, sub_self]
    exact sub_nonneg.mpr hy
  have hr : Rate t (denom u v) (2 * (1 / (t - u) + 1 / (t - v))) :=
    ((Rate.linear hu).mul (Rate.linear hv)).square
  have hg : Rate t (axes c d) (1 / (t - c) + 1 / (t - d)) :=
    (Rate.linear hc).mul (Rate.linear he)
  unfold Rate at hr hg
  have ha := hr.mul (deriv_view hd ht)
  have hy := ((hg.const_mul b).mul (W.hasDerivAt t))
  have hzero := hm.hasDerivAt_eq_zero (ha.sub hy)
  have eq : denom u v t * ratio c d u v t = axes c d t := mul_div_cancel₀ _ hp.ne'
  constructor
  · apply mul_left_cancel₀ hp.ne'
    linear_combination hz - b * W.eval t * eq
  · apply mul_left_cancel₀ hp.ne'
    unfold weight
    linear_combination hzero - 2 * (1 / (t - u) + 1 / (t - v)) * hz -
      b * (W.derivative.eval t + (1 / (t - c) + 1 / (t - d) -
        2 * (1 / (t - u) + 1 / (t - v))) * W.eval t) * eq

end
end SPR.N9.CrossedPrice
