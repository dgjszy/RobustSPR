import SPR.N9.SixBox.Data
import SPR.N9.BCut.Joint

/-!
# All the scalar tests on one ten-row witness
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open SixBox

def point (g : L.preferred) : Point where
  H := L.ptr L.h
  D := L.ptr L.d
  B := L.ptr L.B
  T := L.ptr L.γ
  b := L.x L.b
  x := L.x L.ξ
  η := L.x L.η
  p := L.amp
  r := L.flip.amp
  half := L.half g
  hb := L.hB'
  bd := L.Bd'
  d1 := L.D1'
  tp := one_div_pos.mpr L.xγp
  th := one_div_lt_one_div_of_lt L.xhp L.xhγ
  ep := L.xηp
  eb := L.xηb
  bx := L.xbξ
  x1 := L.xξ1
  pp := L.amp_pos
  rp := L.flip.amp_pos

theorem point_Z (g : L.preferred) : (L.point g).Z = L.Z := by
  have ht := L.xb1.trans L.x1d
  have hd := sub_pos.mpr ht
  have hb := sub_pos.mpr (ht.trans L.xdB)
  have h₁ := L.xdp
  have h₂ := L.xBp
  have h₃ := L.xγp
  have step {x : ℝ} (hp : 0 < x) : 1 - 1 / x * L.x L.b = (x - L.x L.b) / x := by
    field_simp
  simp only [Point.Z,SixBox.width,point,Point.k,ptr,Z,cost,rate,weight,step h₁,step h₂]
  congr 1
  have := sub_pos.mpr L.xb1
  field_simp

theorem point_tests (g : L.preferred) : (L.point g).Tests := by
  have hj : (L.point g).J = L.surplus := L.product_eq
  have hs : (L.point g).s = L.peak := congrArg (L.x L.b + ·) (L.point_Z g)
  refine ⟨?_,L.gap_value,L.width_bound g,?_,L.refund g,?_,?_,?_,?_⟩
  · rw [hs]
    exact L.xξs.trans L.sZ
  · rw [L.point_Z g]
    exact L.direct_bound
  · rw [hj]
    exact L.surplus_one
  · rw [L.point_Z g]
    exact L.second_charge
  · rw [Point.Y,hs,L.point_Z g]
    exact L.fourth_charge g
  rw [hs,hj,L.point_Z g]
  exact L.descent g

end
end SPR.N9.Residues.Row
