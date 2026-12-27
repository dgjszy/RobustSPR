import SPR.N9.Width115.All

/-!
# The two actual quartic axes, also after reversing the physical chart
-/
namespace SPR.N9.Shift.Data.Valid
noncomputable section

open Polynomial SPR.N8 Width115 Bands
variable {D : Data} (h : D.Valid)

def physical (e : Bool) (hv : D.Valid) : Width115.Axis where
  α := D.z e false 0
  ρ := D.z e true 0
  π := D.z e true 1
  i := D.z e false 1
  k := D.z e false 2
  γ := D.z e true 2
  δ := D.z e true 3
  n := D.z e false 3
  g := (D.A e true).coeff 4
  p := (D.A e false).coeff 4
  E := D.W e
  gp := hv.top _ _
  pp := hv.top _ _
  ap := hv.zpos _ _ _
  ar := hv.order e 0
  rp := hv.upper _ _ (by decide)
  pi := hv.order e 1
  ik := hv.upper _ _ (by decide)
  kg := hv.order e 2
  gd := hv.upper _ _ (by decide)
  dn := hv.order e 3
  width := ⟨natDegree_sub_le_of_le (hv.deg _ _) (hv.deg _ _),hv.widths _,hv.pos _⟩
  actual t := by rw [W,eval_sub,hv.edge_eval,hv.edge_eval]

include h

theorem width_room (e : Bool) :
    D.z e false 2 + (D.z e false 0 + D.z e false 1 - D.z e true 0 - D.z e true 1) <
      D.z e true 2 := (h.physical e).room

theorem width_surplus (e : Bool) (t : ℝ) (ht : 0 ≤ t) :
    let A := h.physical e
    0 < A.gap ∧ 0 < A.rest ∧
    A.p*((A.k-t)*(A.n-t)) + A.g*A.rest ≤ A.g*((A.γ-t-A.gap)*(A.δ-t)) :=
  ⟨(h.physical e).gap_pos,(h.physical e).rest_pos,(h.physical e).paid ht⟩

end
end SPR.N9.Shift.Data.Valid
