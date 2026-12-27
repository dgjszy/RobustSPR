import SPR.N9.Trident.Branches
import SPR.N9.Trident.Envelope

/-!
# A common admissible window on both nonic charts
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


open Spur.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

open Triple (Window)

/-- Every marked point is measured from v in units of v. -/
structure Link (W : Window) : Prop where
  a : W.a * B.v = B.y - B.v
  j : W.J * B.v = B.j - B.v
  m : W.M * B.v = B.p - B.v
  o : W.O * B.v = I.Ω - B.v
  p : W.P * B.v = R.k - B.v
  n : W.Z * B.v = R.n - B.v
  t : W.T * B.v = 2 * B.v - 2 * B.L.m
  z : W.z = I.ζ
  y : W.Y * B.v = R.Y
  high : W.f = 1 → B.y ^ 2 ≤ B.L.p

theorem window (h : Spaced.Late B) (hm : B.L.m < 0) : ∃ W, Link R W := by
  obtain ⟨f,hf,hq⟩ := branch R h hm
  have hv := B.vpos
  have hj := R.jk
  have hn := R.ln
  refine ⟨⟨unit B B.y,unit B B.j,unit B B.p,unit B I.Ω,unit B R.k,unit B R.n,
    (2 * B.v - 2 * B.L.m) / B.v,I.ζ,f,R.Y / B.v,div_pos (sub_pos.mpr B.vy) hv,
    monotone B.yj,monotone B.jp,monotone I.op,
    div_le_div_of_nonneg_right (sub_le_sub_right R.ok _) hv.le,
    monotone hj,monotone (B.pl.trans hn),I.zp,I.z1,?_,?_,?_,?_,?_,hf⟩,
    ⟨unit_eq _,unit_eq _,unit_eq _,unit_eq _,unit_eq _,unit_eq _,
      div_mul_cancel₀ _ hv.ne',rfl,div_mul_cancel₀ _ hv.ne',hq⟩⟩
  · unfold unit
    field_simp
    linarith only [width I]
  · unfold unit
    field_simp
    linarith only [span I]
  · unfold unit
    field_simp
    linarith only [cap I]
  · unfold unit
    field_simp
    linarith only [R.yEq]
  · unfold unit
    field_simp
    linarith only [distance R hm,B.vy]

end
end SPR.N9.Trident

