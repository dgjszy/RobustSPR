import SPR.N9.Reprice.Read

/-!
# Three Newton coefficients at each repeated node
-/
namespace SPR.N9.Reprice
noncomputable section

open SecPair PairCone PairJet

variable (P : Stage)

variable (b : Bool)

theorem read0 :
    let R := P.arm b false
    P.den b false * (-P.dd b (g₀ P)) = R.K₀ - P.I * single R P.I := by
  rw [resolvent,Span.dd_sub,Span.dd_scalar]
  linarith only [(P.original b false).cost,
    congrArg (fun x => P.I*x) (read1 P b).cost]

theorem scale_f (x : ℝ) :
    P.den b false * (P.G.a/(P.G.d+P.I)*x*P.dd b P.fcn) =
      P.G.a/(P.G.d+P.I)*x*(P.arm b false).A₀ := by
  rw [← P.ddF b false]
  ring

theorem zero :
    P.G.a/(P.G.d+P.I)*P.c₀ b*P.dd b P.fcn ≤ -P.dd b (g₀ P) := by
  apply le_of_mul_le_mul_left _ (P.den_pos b false)
  rw [scale_f,read0]
  let R := P.arm b false
  change R.a/(R.d+P.I)*(R.Z/(R.c*R.L))*R.A₀ ≤ R.K₀ - P.I*single R P.I
  have he : R.a*R.A₀*R.Z*(R.v+P.I)*(R.Z+P.I)*(R.V+P.I) ≤
      R.c*R.L*(R.d+P.I)*((R.v+P.I)*(R.Z+P.I)*(R.V+P.I)*R.K₀-P.I*L₁ R P.I) :=
    sub_nonneg.mp (checked R.toGaps .base b P.Ip.le)
  have := R.cp
  have := R.Lp
  have := add_pos R.dp P.Ip
  have := add_pos R.vp P.Ip
  have := add_pos R.Vp P.Ip
  have := add_pos R.Zp P.Ip
  unfold single
  field_simp
  linarith only [he]

theorem one :
    P.G.a/(P.G.d+P.I)*P.c₁ b*P.dd b P.fcn ≤ -P.dd b (g₁ P) := by
  apply le_of_mul_le_mul_left _ (P.den_pos b false)
  rw [scale_f,(read1 P b).cost]
  let R := P.arm b false
  change R.a/(R.d+P.I)*(R.R/(R.c*R.d*R.L*R.M))*R.A₀ ≤ single R P.I
  have he : R.a*R.A₀*R.R*(R.v+P.I)*(R.Z+P.I)*(R.V+P.I) ≤
      R.c*R.d*R.L*R.M*(R.d+P.I)*L₁ R P.I :=
    sub_nonneg.mp (checked R.toGaps .one b P.Ip.le)
  have := R.cp
  have := R.Lp
  have := R.dp
  have := R.Mp
  have := add_pos R.dp P.Ip
  have := add_pos R.vp P.Ip
  have := add_pos R.Vp P.Ip
  have := add_pos R.Zp P.Ip
  unfold single
  field_simp
  linarith only [he]

theorem two :
    P.G.a/(P.G.d+P.I)*P.c₂ b*P.dd b P.fcn ≤ -P.dd b (g₂ P) := by
  apply le_of_mul_le_mul_left _ (P.den_pos b false)
  rw [scale_f,read2]
  let R := P.arm b false
  change R.a/(R.d+P.I)*((R.R+R.L*R.M*(R.Z+R.c+R.d*R.c/(R.Z+P.I))/(R.d+P.I)) /
    (R.c*R.d*R.L*R.M*(R.M+P.I)))*R.A₀ ≤ double R P.I
  have he : R.a*R.A₀*R.coefficient P.I*(R.v+P.I)^2*(R.Z+P.I)*(R.V+P.I)^2 ≤
      R.c*R.d*R.L*R.M*(R.M+P.I)*(R.d+P.I)^2*L₂ R P.I :=
    sub_nonneg.mp (checked R.toGaps .two b P.Ip.le)
  have := R.cp
  have := R.Lp
  have := R.dp
  have := R.Mp
  have := add_pos R.Mp P.Ip
  have := add_pos R.dp P.Ip
  have := add_pos R.vp P.Ip
  have := add_pos R.Vp P.Ip
  have := add_pos R.Zp P.Ip
  unfold double
  unfold Arm.coefficient at he
  field_simp
  linarith only [he]

end
end SPR.N9.Reprice
