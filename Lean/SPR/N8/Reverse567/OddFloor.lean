import SPR.N8.Reverse567.Affine

/-!
# The odd-gain lower envelope (236)

Each fractional affine function takes its minimum at an endpoint.
The common interval includes all three displacements in (235).
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def envelope (t a b r : ℝ) := min a (t/(t+r)*(a+b*r))

theorem endpoint {t a b r z : ℝ} (ht : 0 < t) (hz : 0 < z) (hr : z < r) :
    envelope t a b r ≤ t / (t + z) * (a + b * z) := by
  have hp := hz.trans hr
  rcases le_total a (t*b) with ha|ha
  · apply (min_le_left _ _).trans
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha hz.le]
  · apply (min_le_right _ _).trans
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hr).le]

def oddFloor (B : Frame) (w t : ℝ) :=
  max (envelope (t - w) 1 (B.driftK w / (B.n - w)) (B.reach w))
    (envelope (t - w) (B.prefactor w * (B.n - w + B.bias w))
      (B.prefactor w * B.driftK w) (B.reach w))

variable {w t : ℝ} (P : B.Pivot w) (C : B.Coefficients)

include H P C

/-- In particular the lower bound can be used at both x and n. -/
theorem Data.oddFloor (ht : w < t) : B.oddFloor w t < B.oddRatio w t := by
  have hw := sub_pos.mpr ht
  have hz := sub_pos.mpr B.ηξ
  have hξ := B.ξπ.trans P.pπ
  have hη := sub_pos.mpr (B.ηξ.trans (hξ.trans ht))
  have hd := add_pos hw hz
  have he : (t-w)/(t-w+(B.ξ-B.η)) < (t-B.ξ)/(t-B.η) := by
    rw [div_lt_div_iff₀ hd hη]
    linarith only [mul_pos hz (sub_pos.mpr hξ)]
  have hp : 0 < B.ratioH w := div_pos
    (mul_pos B.Gp (sub_pos.mpr (P.wi.trans B.iN)))
    (mul_pos B.gp (sub_pos.mpr (P.wi.trans B.i_n)))
  have h₁ {a b : ℝ} (hh : a+b*(B.ξ-B.η) < B.ratioH w) :
      envelope (t-w) a b (B.reach w) < B.oddRatio w t := by
    refine (endpoint hw hz (H.reach P C)).trans_lt ?_
    have hq := mul_lt_mul_of_pos_left hh (div_pos hw hd)
    apply hq.trans
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left he hp
  exact max_lt (h₁ (H.firstAffine P C)) (h₁ (H.secondAffine P C))

end Frame

end
end SPR.N8.Reverse567
