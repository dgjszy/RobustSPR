import SPR.N8.Triple.Branches
import SPR.N8.Triple.Estimate

/-!
# Physical realization of the common scalar window
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five Five.Interp Five.Coordinates Middle Tail56

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

/-- Every marked point is measured from v in units of v. -/
structure Link (W : Window) : Prop where
  a : W.a*B.v = B.y-B.v
  j : W.J*B.v = B.j-B.v
  m : W.M*B.v = B.p-B.v
  o : W.O*B.v = I.Ω-B.v
  p : W.P*B.v = R.k-B.v
  n : W.Z*B.v = R.n-B.v
  t : W.T*B.v = 2*B.v-2*B.L.m
  z : W.z = I.ζ
  y : W.Y*B.v = R.Y
  high : W.f = 1 → B.y^2 ≤ B.L.p

theorem window (h : TailPeak.Late B) (hm : B.L.m < 0) : ∃ W, Link R W := by
  obtain ⟨f,hf,hq⟩ := branch R h hm
  have hv := B.vpos
  obtain ⟨hj,hn⟩ := brackets R
  refine ⟨⟨unit B B.y,unit B B.j,unit B B.p,unit B I.Ω,unit B R.k,unit B R.n,
    (2*B.v-2*B.L.m)/B.v,I.ζ,f,R.Y/B.v,div_pos (sub_pos.mpr B.vy) hv,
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
    linarith only [I.large]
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
end SPR.N8.Triple
