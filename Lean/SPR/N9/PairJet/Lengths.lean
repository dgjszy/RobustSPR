import SPR.N9.PairJet.Stage

/-!
# Both repeated nodes use the same five physical distances
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

theorem c : P.G.c = P.γ-P.Y := rfl
theorem D : P.G.D = P.Y-P.i := rfl
theorem w : P.G.w = P.N-P.p := rfl
theorem de : P.G.d = P.γ-P.i := by
  simp only [G,arm,Arm.d,gaps]
  ring
theorem ae : P.G.a = P.N-P.γ := by
  simp only [G,arm,Arm.a,gaps]
  ring
theorem be : P.G.b = P.q-P.γ := by
  simp only [G,arm,Arm.b,Arm.a,gaps]
  ring
theorem ue : P.G.u = P.p-P.Y := by
  simp only [G,arm,Arm.u,gaps]
  ring
theorem Ue : P.G.U = P.q-P.Y := by
  simp only [G,arm,Arm.U,Arm.b,Arm.a,gaps]
  ring
theorem ve : P.G.v = P.p-P.i := by
  simp only [G,arm,Arm.v,Arm.d,gaps]
  ring
theorem Ve : P.G.V = P.q-P.i := by
  simp only [G,arm,Arm.V,Arm.d,Arm.b,Arm.a,gaps]
  ring
theorem Le : P.G.L = P.δ-P.Y := by
  simp only [G,arm,Arm.L,Arm.a,gaps]
  ring
theorem Me : P.G.M = P.δ-P.i := by
  simp only [G,arm,Arm.M,Arm.d,Arm.a,gaps]
  ring

theorem ye (b f : Bool) : (P.arm b f).y = P.node b - P.Y := by
  cases b
  · exact P.ue
  · exact P.Ue

theorem Ze (b f : Bool) : (P.arm b f).Z = P.node b - P.i := by
  cases b
  · exact P.ve
  · exact P.Ve

theorem αe (b f : Bool) : (P.arm b f).Z + P.I = P.node b - P.α := by
  rw [P.Ze,I]
  ring

theorem prod (b f : Bool) :
    (P.arm b f).W + P.G.D*(P.arm b f).S =
      P.G.v*P.G.V*(P.arm b f).Z := by
  have he : P.G.v = P.G.u+P.G.D := by rw [P.ve,P.ue,P.D]; ring
  have hf : P.G.V = P.G.U+P.G.D := by rw [P.Ve,P.Ue,P.D]; ring
  have hg : (P.arm b f).Z = (P.arm b f).y + P.G.D := by rw [P.Ze,P.ye,P.D]; ring
  rw [he,hf,hg]
  change P.G.u*P.G.U*(P.arm b f).y + P.G.D*(P.G.u*P.G.U+P.G.u*(P.arm b f).y+
    P.G.U*(P.arm b f).y+P.G.D*(P.G.u+P.G.U+(P.arm b f).y)+P.G.D^2) = _
  ring

end Stage

end
end SPR.N9.PairJet
