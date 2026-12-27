import SPR.N9.PinCone.Layout

/-!
# Eliminate the shared height by discounting at an upper bound for p

For z < x < h < p ≤ T, the quotient at x lies below the chord
from z to h in the coordinate 1/(T−t). The proof uses the same
remainder at both marks.
-/
namespace SPR.N9.PairedCarrier
noncomputable section
open PinCone Set
variable {z x h p T : ℝ} {R f : ℝ → ℝ}

/-- Coefficient of the early observation. -/
def weight (T h x z : ℝ) :=
  (T - z) * (h - x) / ((T - x) * (h - z))

theorem bounds (hz : z < x) (hx : x < h) (ht : h < T) :
    0 < weight T h x z ∧ weight T h x z < 1 := by
  have hx' := sub_pos.mpr (hx.trans ht)
  have hz' := sub_pos.mpr (hz.trans hx)
  have hp := mul_pos hx' hz'
  refine ⟨div_pos (mul_pos (sub_pos.mpr (hz.trans (hx.trans ht)))
    (sub_pos.mpr hx)) hp, ?_⟩
  rw [weight, div_lt_iff₀ hp]
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hz)]

theorem at_upper (hz : 0 < z) (ho : z < x) (hx : x < h) (hp : h < p)
    (ht : p ≤ T) (hr : Strong 0 p R)
    (he : ∀ t ∈ Ioo 0 p, f t = f h + (t - h) * R t) :
    f x ≤ (1 - weight T h x z) * f h + weight T h x z * f z := by
  have h₁ : z ∈ Ioo 0 p := ⟨hz,ho.trans (hx.trans hp)⟩
  have h₂ : x ∈ Ioo 0 p := ⟨hz.trans ho,hx.trans hp⟩
  have hd := hr.discount h₁ h₂ ho.le
  dsimp only at hd
  have hh : (T - z) * R z ≤ (T - x) * R x := by
    linarith only [hd, mul_le_mul_of_nonneg_left (hr.strict h₁ h₂ ho).le
      (sub_nonneg.mpr ht)]
  rw [he x h₂, he z h₁, weight]
  have hm := sub_pos.mpr ((hx.trans hp).trans_le ht)
  have hn := sub_pos.mpr (ho.trans hx)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh
    (mul_pos hn (sub_pos.mpr hx)).le]

end
end SPR.N9.PairedCarrier

namespace SPR.N9.FreePin.Layout.Crossing
noncomputable section
open Polynomial PairedCarrier
variable {M : Layout} {J K : ℝ[X]}

theorem joint_height (H : M.Crossing J K) {T : ℝ} (ht : M.seven.t ≤ T) :
    let w := weight T (M.D.w 6) M.five.t M.first.t
    M.meter J M.five.t ≤
      (1 - w) * M.meter J (M.D.w 6) + w * M.meter J M.first.t := by
  obtain ⟨a,R,_,hr,he⟩ := H.same
  have hh := he _ M.hh_mem
  rw [sub_self, zero_mul, add_zero] at hh
  have hx := M.five.right 6 (by decide) (by decide)
  have hz := (M.first.right 3 (by decide) (by decide)).trans
    (M.five.left 3 (by decide) (by decide))
  apply at_upper M.first.pos hz hx M.hh_mem.2 ht hr
  intro t ht
  rw [show M.meter J (M.D.w 6) = a from hh]
  exact he t ht

end
end SPR.N9.FreePin.Layout.Crossing
