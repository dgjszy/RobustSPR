import SPR.N8.Five.Upper
import SPR.N8.Five.Rising

/-!
# Two linked cubic products from the four central rows
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

/-- The same upper and lower true polynomials constrain the affine factors. -/
structure Interp (B : Data) where
  β : ℝ
  Ω : ℝ
  ω : ℝ
  ζ : ℝ
  ab : B.a < β
  bu : β < B.u
  yo : B.y < Ω
  op : Ω < B.p
  wp : 0 < ω
  zp : 0 < ζ
  z1 : ζ ≤ 1
  gap : ∀ t, B.D.eval t = ω*((t-β)*B.V t-ζ*(t-Ω)*B.U t)
  rise : Form.Rising (fun t => B.H.eval t+ω*(t-β)*B.V t)
    (B.H.coeff 3+ω) B.u B.v B.x B.y

theorem Data.interp (B : Data) : Nonempty (Interp B) := by
  obtain ⟨F⟩ := B.line
  obtain ⟨R⟩ := F.rising
  obtain ⟨β,ab,bu,he⟩ := F.zero
  obtain ⟨Ω,yo,op,hg⟩ := F.other (R.right B.yp.le)
  refine ⟨⟨β,Ω,F.w,(F.w-B.D.coeff 3)/F.w,ab,bu,yo,op,F.pos,
    div_pos (sub_pos.mpr F.dominates) F.pos,
    (div_le_one F.pos).mpr (sub_le_self _ (B.dw.coeff _)),?_,?_⟩⟩
  · intro t
    have hh := hg t
    rw [Line.gap,he] at hh
    have hw := F.pos.ne'
    field_simp
    linear_combination -hh
  · have heq : F.diff = (fun t => B.H.eval t+F.w*(t-β)*B.V t) := by
      funext t
      rw [Line.diff,he]
    rw [← heq]
    exact R

namespace Interp

variable {B : Data} (I : Interp B)

theorem bp : 0 < I.β := B.apos.trans I.ab
theorem po : 0 < I.Ω := B.ypos.trans I.yo
theorem tb : B.τ < I.β := B.τa.trans I.ab
theorem bo : I.β < I.Ω := I.bu.trans (B.uy.trans I.yo)
theorem bv : I.β < B.v := I.bu.trans B.uv
theorem vo : B.v < I.Ω := B.vy.trans I.yo
theorem bl : I.β < B.l := I.bv.trans B.vl
theorem ol : I.Ω < B.l := I.op.trans B.pl

end Interp

end
end SPR.N8.Five
