import SPR.N9.PairJet.Poles

/-!
# All six signed comparisons in the frequency variable
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone
namespace Stage
variable (P : Stage)

def c₀ (b : Bool) := (P.arm b false).Z/(P.G.c*P.G.L)
def c₁ (b : Bool) := (P.arm b false).R/(P.G.c*P.G.d*P.G.L*P.G.M)
def c₂ (b : Bool) :=
  let z := (P.arm b false).Z
  ((P.arm b false).R+P.G.L*P.G.M*(z+P.G.c+P.G.d*P.G.c/(z+P.I))/(P.G.d+P.I)) /
    (P.G.c*P.G.d*P.G.L*P.G.M*(P.G.M+P.I))

variable (b f : Bool)

def charge (x : ℝ) := P.G.a/P.G.d*x*(P.arm b f).factor*P.dd b P.fcn

theorem scale_charge (x : ℝ) :
    P.den b f * P.charge b f x = P.G.a/P.G.d*x*(P.arm b f).A := by
  unfold charge Arm.A
  rw [← P.ddF b f]
  ring

theorem zero : P.charge b f (P.c₀ b) ≤ -P.dd b (P.g₀ f) := by
  apply le_of_mul_le_mul_left _ (P.den_pos b f)
  rw [P.scale_charge,(P.initial b f).cost]
  let R := P.arm b f
  change R.a/R.d*(R.Z/(R.c*R.L))*R.A ≤ R.K
  have := R.cp
  have := R.dp
  have := R.Lp
  field_simp
  linarith only [R.lane0]

theorem one : P.charge b f (P.c₁ b) ≤ -P.dd b (P.g₁ f) := by
  apply le_of_mul_le_mul_left _ (P.den_pos b f)
  rw [P.scale_charge,(P.step1 b f).cost]
  let R := P.arm b f
  change R.a/R.d*(R.R/(R.c*R.d*R.L*R.M))*R.A ≤ R.K₁/(R.v*R.Z*R.V)
  have := R.cp
  have := R.dp
  have := R.Lp
  have := R.Mp
  have := R.vp
  have := R.Vp
  have := R.Zp
  field_simp
  have h := R.lane1
  unfold Arm.H at h
  linarith only [h]

theorem two : P.charge b f (P.c₂ b) ≤ -P.dd b (P.g₂ f) := by
  apply le_of_mul_le_mul_left _ (P.den_pos b f)
  rw [P.scale_charge,P.step2 b f]
  let R := P.arm b f
  let x := R.R + R.L*R.M*(R.Z+R.c+R.d*R.c/(R.Z+P.I))/(R.d+P.I)
  change R.a/R.d*(x/(R.c*R.d*R.L*R.M*(R.M+P.I)))*R.A ≤ R.K₂ P.I/(R.v*R.Z*R.V*(R.V+P.I))
  have := R.cp
  have := R.dp
  have := R.Lp
  have := R.Mp
  have := R.vp
  have := R.Vp
  have := R.Zp
  have := P.Ip
  have h : R.a*R.A*R.V*R.v*R.Z*x ≤ (R.M+P.I)*(R.H*R.K₂ P.I)/(R.V+P.I) :=
    R.lane2 P.Ip.le
  rw [le_div_iff₀ (add_pos R.Vp P.Ip)] at h
  unfold Arm.H at h
  field_simp
  linarith only [h]

end Stage

end
end SPR.N9.PairJet
