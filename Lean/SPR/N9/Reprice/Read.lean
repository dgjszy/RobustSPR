import SPR.N9.Reprice.Certified
import SPR.N9.PairJet.Test

/-!
# Shift the inverse factor before taking any divided differences
-/
namespace SPR.N9.Reprice
noncomputable section

open SecPair PairCone PairJet

variable (P : Stage)

/-- Replace a single factor t−i by t−α, leaving the interpolant unchanged. -/
def g₀ := P.shift P.N * (P.shift P.Y)⁻¹ * (P.shift P.α)⁻¹
def g₁ := P.main * (P.shift P.α)⁻¹
def g₂ := g₁ P * (P.shift P.α)⁻¹

theorem resolvent : g₀ P = P.main - const P.I * g₁ P := by
  have hi : P.shift P.α = P.shift P.i + const P.I := by
    unfold Span.shift Stage.I
    rw [const_sub]
    ring
  unfold g₀ g₁
  calc
    _ = P.main * P.shift P.i * (P.shift P.α)⁻¹ := by
      rw [Stage.main,mul_assoc _ _ (P.shift P.i),mul_comm _ (P.shift P.i),P.inverse P.ip,mul_one]
    _ = P.main * (P.shift P.α * (P.shift P.α)⁻¹) - const P.I * (P.main * (P.shift P.α)⁻¹) := by
      rw [hi]
      ring
    _ = _ := by rw [P.inverse P.αp,mul_one]

def T (R : Arm) := R.U*R.V*R.B
def J (R : Arm) := R.w*R.U*R.y*R.V
def L₁ (R : Arm) (I : ℝ) :=
  (R.v+I)*(R.Z+I)*R.K₀ + (R.v+I)*T R + R.Z*J R
def L₂ (R : Arm) (I : ℝ) :=
  L₁ R I*(R.v+I)*(R.Z+I) + (R.V+I)*((R.v+I)*((R.v+I)*T R+R.Z*J R)+J R*R.Z*(R.Z+I))

def line (R : Arm) (I : ℝ) := (R.B+R.w/(R.v+I)*R.y*R.Z)/(R.Z+I)
def single (R : Arm) (I : ℝ) := L₁ R I/((R.v+I)*(R.Z+I)*(R.V+I))
def double (R : Arm) (I : ℝ) := L₂ R I/((R.v+I)^2*(R.Z+I)^2*(R.V+I)^2)

variable (b : Bool)

theorem read1 :
    let R := P.arm b false
    P.Reads b false (g₁ P) (R.w/(R.v+P.I)) (line R P.I) (single R P.I) := by
  let R := P.arm b false
  have h₁ := add_pos R.vp P.Ip
  have h₂ := add_pos R.Zp P.Ip
  have h₃ := add_pos R.Vp P.Ip
  apply (P.original b false).drop P.αp
  · rw [← P.low,← P.αe false false]
    exact div_mul_cancel₀ _ h₁.ne'
  · rw [← P.αe b false]
    exact div_mul_cancel₀ _ h₂.ne'
  · rw [← P.high,← P.αe true false]
    change single R P.I*(R.V+P.I) = R.K₀ + R.U*R.V*line R P.I
    unfold single line L₁ T J
    field_simp
    ring

theorem read2 :
    let R := P.arm b false
    P.den b false * (-P.dd b (g₂ P)) = double R P.I := by
  let R := P.arm b false
  let n := R.w/(R.v+P.I)^2
  let C := (line R P.I+n*R.y*R.Z)/(R.Z+P.I)
  have h₁ := add_pos R.vp P.Ip
  have h₂ := add_pos R.Zp P.Ip
  have h₃ := add_pos R.Vp P.Ip
  have h : P.Reads b false (g₂ P) n C (double R P.I) := by
    apply (read1 P b).drop P.αp
    · rw [← P.low,← P.αe false false]
      change n*(R.v+P.I) = R.w/(R.v+P.I)
      unfold n
      field_simp
    · rw [← P.αe b false]
      exact div_mul_cancel₀ _ h₂.ne'
    · rw [← P.high,← P.αe true false]
      change double R P.I*(R.V+P.I) = single R P.I + R.U*R.V*C
      unfold double single L₂ C line n T J
      field_simp
  exact h.cost

end
end SPR.N9.Reprice
