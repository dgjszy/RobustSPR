import SPR.N9.RatioCost.Gaps

/-!
# One unoptimized odd amplitude at both changes of edge
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem due_eq :
    L.V ^ 3 * L.due = L.V * (1 - L.V * (L.bill.b - L.bill.e)) * (1 - L.V) := by
  have hp := L.yv
  rw [due,L.affine_inv]
  change L.V ^ 3 * ((L.V⁻¹ - L.bill.b + L.bill.e) * (L.V⁻¹ - 1)) = _
  field_simp
  ring

theorem bill_pos : 0 < 1 - L.V * (L.bill.b - L.bill.e) := by
  have hp := mul_pos (pow_pos L.yv 3) L.due_pos
  rw [L.due_eq] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hp (sub_pos.mpr L.V1).le) L.yv.le

/-- The fourth inequality of the first four contacts, before moving either root. -/
theorem fourth_read :
    (L.V + L.beta) * (L.S₀ - L.V) * (L.V - L.H₀) * (L.V - L.B₀) *
        L.V * (1 - L.V * (L.bill.b - L.bill.e)) * L.H.eval L.a <
      (L.V + L.offset) * (L.C₀ - L.V) * (L.V - L.D₀) * (L.V - L.Z₀) ^ 2 *
        (L.X₀ - L.V) * L.bill.m * L.H₁.eval L.a := by
  have h := L.rawV
  rw [L.pastV L.ra,L.lowerV (L.ab.trans L.bs) L.sv,L.upperV L.vh,L.upperV L.vB,
    L.pastV L.ap,L.lowerV L.ac L.cv,L.upperV L.vd,L.upperV L.vZ,L.lowerV L.aξ (L.ξA.trans L.Av),
    L.lowerV L.aA L.Av,L.unit] at h
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.V1).le
  rw [beta,offset,← sub_eq_add_neg,← sub_eq_add_neg]
  have hu := congrArg (fun t => (L.V - L.Y L.r) * (L.S₀ - L.V) * (L.V - L.H₀) *
    (L.V - L.B₀) * t * L.H.eval L.a) L.due_eq
  linarith only [h,hu]

end
end SPR.N9.Bend.Fan
