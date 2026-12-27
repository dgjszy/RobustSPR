import SPR.N8.Twin.Leaf
import SPR.N8.Twin.Parameters

/-!
# Enclosing the four parameters and their two ratios

The monotone expression 1−1/(1+u) is used for the share of ξ² called p.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

theorem l1 : Lo 1 1 := by simpa using Lo.nat 1
theorem l2 : Lo 2 2 := by simpa using Lo.nat 2
theorem l3 : Lo 3 3 := by simpa using Lo.nat 3
theorem l5 : Lo 5 5 := by simpa using Lo.nat 5
theorem l8 : Lo 8 8 := by simpa using Lo.nat 8
theorem h1 : Hi 1 1 := by simpa using Hi.nat 1
theorem h2 : Hi 2 2 := by simpa using Hi.nat 2
theorem h4 : Hi 4 4 := by simpa using Hi.nat 4
theorem h5 : Hi 5 5 := by simpa using Hi.nat 5

structure Inside (R : Region) (b : Cell) : Prop where
  xl : Lo (b 0).lo R.x
  xh : Hi (b 0).hi R.x
  sl : Lo (b 1).lo R.s
  sh : Hi (b 1).hi R.s
  ul : Lo (b 2).lo R.u
  uh : Hi (b 2).hi R.u
  vl : Lo (b 3).lo R.v
  vh : Hi (b 3).hi R.v

namespace Inside

variable {R : Region} {b : Cell} (h : Inside R b)

include h

theorem loq : Lo (ql b) R.q := by
  rw [R.eq]
  exact (h.xl.pow 2).div (h1.add h.uh) (add_pos one_pos R.up)

theorem hiq : Hi (qh b) R.q := by
  rw [R.eq]
  exact (h.xh.pow 2).div (l1.add h.ul) (add_pos one_pos R.up)

theorem lop : Lo (pl b) R.p := by
  have hp := add_pos one_pos R.up
  rw [R.p_eq]
  exact (l1.sub (h1.div (l1.add h.ul) hp)
    ((div_le_one hp).mpr (le_add_of_nonneg_right R.up.le))).mul (h.xl.pow 2)

theorem hip : Hi (ph b) R.p := by
  have hp := add_pos one_pos R.up
  rw [R.p_eq]
  exact (h1.sub (l1.div (h1.add h.uh) hp)
    ((div_le_one hp).mpr (le_add_of_nonneg_right R.up.le))).mul (h.xh.pow 2)

theorem width : Lo (anchor b) (R.s * (1 + R.p + 2 * R.x)) :=
  h.sl.mul ((l1.add h.lop).add (l2.mul h.xl))

theorem gross : Hi (coarse b) (R.u * R.v / (1 + R.p)) := by
  have hv : R.u*R.v ≤ 1/R.s-R.q := by
    rw [le_sub_iff_add_le,le_div_iff₀ R.sp]
    linarith only [R.area]
  exact ((h.uh.mul h.vh).div (l1.add h.lop) R.one).best
    ((((h1.div h.sl R.sp).sub h.loq (by linarith only [hv,mul_pos R.up R.vp])).weaken
      (mul_pos R.up R.vp).le hv).div (l1.add h.lop) R.one)

theorem base : Hi (coarse b) R.w := h.gross.weaken R.wp.le R.limit

theorem tight (he : 0 < R.e) : Hi (improved b) R.w := by
  let a := R.u*R.v/(1+R.p)
  have h₁ : 0 < a-R.s*(1+R.p) := sub_pos.mpr (R.gap.trans_le R.limit)
  have h₂ := (h.sl.mul (h.xl.pow 2)).div
    ((h1.add h.hip).mul (h.gross.sub (h.sl.mul (l1.add h.lop)) (sub_nonneg.mp h₁.le)))
      (mul_pos R.one h₁)
  exact (h.gross.div (l1.add h₂) (add_pos_of_pos_of_nonneg one_pos h₂.nn)).weaken
    R.wp.le (R.deeper he).1

end Inside

end Test

end
end SPR.N8.Twin
