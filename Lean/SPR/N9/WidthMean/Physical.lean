import SPR.N9.WidthMean.Radius
import SPR.N9.RootMean.Physical

/-!
# A price independent of the unknown gap on both one-ended families

The first origin remains the physical root of the true odd endpoint.
In the single family all four outer roots are above y.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open RootMean Real
variable (D : Frame)

def outerMean (t : ℝ) := pair (D.γ - t) (D.δ - t)

def baseMean (t : ℝ) :=
  D.ρ + D.π - D.α - t + (1 + 2 * √2) * pair (D.ρ - D.α) (D.π - D.α)

namespace Matches
variable {D} {A : Width115.Axis} {o : ℝ} (h : D.Matches A o)
include h

theorem fixed {t : ℝ} (ht : t ≤ D.i) :
    D.baseMean t ≤ D.outerMean t := by
  rw [h.low₂] at ht
  have hu := A.fixed_mean (le_sub_iff_add_le.mp ht)
  rw [baseMean,outerMean,h.low₁,h.high₁,h.high₂,h.high₃,h.high₄]
  simp only [sub_sub_sub_cancel_right]
  unfold Width115.Axis.unitRoot Width115.Axis.lateMean at hu
  convert hu using 1 <;> ring_nf

theorem actual {t : ℝ} (ht : t ≤ D.i) :
    D.i - t + pair (D.ρ - D.α) (D.π - D.α) + 2 * D.lowProduct / D.pairGap ≤
      D.outerMean t := by
  rw [h.low₂] at ht
  have hu := A.measured_mean (le_sub_iff_add_le.mp ht)
  rw [lowProduct,outerMean,h.low₁,h.low₂,h.high₁,h.high₂,h.high₃,h.high₄,h.pair_eq]
  simp only [sub_sub_sub_cancel_right]
  unfold Width115.Axis.unitRoot Width115.Axis.lateMean Width115.Axis.prod at hu
  convert hu using 1 <;> ring_nf

end Matches
end
end SPR.N9.Twelve.Frame

namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 RootMean
variable (C : Chart)

theorem mean_floor (hs : C.row = 6) (L : Twin.Pair) :
    let D := C.capture hs L
    (C.y - C.r) * D.baseMean C.r ^ 3 < (C.mean4 C.r ^ 2) ^ 2 := by
  let D := C.capture hs L
  let m := D.outerMean C.r
  have he := (C.single_matches hs L).fixed (t := C.r) (C.rc.trans
    (C.cw.trans (C.wξ.trans (C.ξπ.trans C.πi)))).le
  have hg := (C.weak_order.trans C.sd).trans
    (C.dx.trans (C.xβ.trans (C.βk.trans C.kγ)))
  have hd := C.γj.trans C.jδ
  have hl := C.δp.trans C.pl
  have hm : 0 < m := Real.sqrt_pos.mpr
    (mul_pos (sub_pos.mpr hg) (sub_pos.mpr (hg.trans hd)))
  have hn : m ^ 2 = (C.γ - C.r) * (C.δ - C.r) :=
    pair_sq (sub_pos.mpr hg).le (sub_pos.mpr (hg.trans hd)).le
  have h₁ : m < C.l - C.r := by
    have hh := pair_bound (sub_pos.mpr hg).le (sub_pos.mpr (hg.trans hd)).le
    change 2 * m ≤ _ at hh
    linarith only [hh,hd,hl]
  have h₂ : D.baseMean C.r ^ 3 ≤ m ^ 3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr he
  rw [C.fourth_power (C.weak_order.trans C.sd)]
  refine (mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr C.ry).le).trans_lt ?_
  have ht := mul_lt_mul (sub_lt_sub_right C.yh C.r) h₁.le hm
    (sub_pos.mpr (C.ry.trans C.yh)).le
  have hv := mul_lt_mul_of_pos_right ht (pow_pos hm 2)
  rw [hn] at hv
  rw [pow_succ,hn]
  convert hv using 1 <;> ring

end
end SPR.N9.Pole44.Chart
