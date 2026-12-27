import SPR.N9.PairJet.Weight

/-!
# The exact two-pole charge from the original divided difference
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

variable (b f : Bool)

theorem step1 :
    let R := P.arm b f
    P.Reads b f (P.g₁ f) (R.n/R.v) (R.C/R.Z+R.n*R.y/R.v)
      (R.K₁/(R.v*R.Z*R.V)) := by
  let R := P.arm b f
  have hz := R.Zp
  have hv := R.vp
  have hu := R.Vp
  apply (P.initial b f).drop P.ip
  · rw [← P.ve]
    exact div_mul_cancel₀ _ hv.ne'
  · rw [← P.Ze b f]
    change (R.C/R.Z+R.n*R.y/R.v)*R.Z = R.C + R.n/R.v*R.y*R.Z
    field_simp
  · rw [← P.Ve]
    change R.K₁/(R.v*R.Z*R.V)*R.V = R.K + R.U*R.V*(R.C/R.Z+R.n*R.y/R.v)
    unfold Arm.K₁ Arm.T Arm.J
    field_simp
    ring

theorem step2 :
    let R := P.arm b f
    P.den b f * (-P.dd b (P.g₂ f)) = R.K₂ P.I/(R.v*R.Z*R.V*(R.V+P.I)) := by
  let R := P.arm b f
  let n := R.n/(R.v*(R.v+P.I))
  let C := (R.C/R.Z+R.n*R.y/R.v + R.n*R.y*R.Z/(R.v*(R.v+P.I)))/(R.Z+P.I)
  have hz := R.Zp
  have hv := R.vp
  have hu := R.Vp
  have h₁ := add_pos hv P.Ip
  have h₂ := add_pos hz P.Ip
  have h₃ := add_pos hu P.Ip
  have h : P.Reads b f (P.g₂ f) n C (R.K₂ P.I/(R.v*R.Z*R.V*(R.V+P.I))) := by
    apply (P.step1 b f).drop P.αp
    · rw [← P.low,← P.αe false f]
      change n*(R.v+P.I) = R.n/R.v
      unfold n
      field_simp
    · rw [← P.αe b f]
      change C*(R.Z+P.I) = R.C/R.Z+R.n*R.y/R.v+n*R.y*R.Z
      unfold C n
      rw [div_mul_cancel₀ _ h₂.ne']
      ring
    · rw [← P.high,← P.αe true f]
      change R.K₂ P.I/(R.v*R.Z*R.V*(R.V+P.I))*(R.V+P.I) =
        R.K₁/(R.v*R.Z*R.V) + R.U*R.V*C
      rw [← div_div,div_mul_cancel₀ _ h₃.ne',div_eq_iff (by positivity),
        mul_comm]
      exact (collect_two hv hu hz P.Ip.le R.K₁ R.U R.C R.n R.y).symm
  exact h.cost

end Stage

end
end SPR.N9.PairJet
