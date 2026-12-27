import SPR.N9.SecPair.Scalars

/-!
# The terminal pair in the original frequency coordinate
-/
namespace SPR.N9.PairJet
noncomputable section

open SecPair PairCone

structure Stage extends Span where
  α : ℝ
  i : ℝ
  Y : ℝ
  γ : ℝ
  N : ℝ
  δ : ℝ
  αi : α < i
  iY : i < Y
  Yγ : Y < γ
  γp : γ < p
  pN : p < N
  Nδ : N < δ
  δq : δ < q
  cap : 2*(q-N) < γ-Y+2*(N-γ)

namespace Stage
variable (P : Stage)

def I := P.i-P.α
theorem Ip : 0 < P.I := sub_pos.mpr P.αi
theorem Yp : P.Y < P.p := P.Yγ.trans P.γp
theorem ip : P.i < P.p := P.iY.trans P.Yp
theorem αp : P.α < P.p := P.αi.trans P.ip
theorem pδ : P.p < P.δ := P.pN.trans P.Nδ
theorem Nq : P.N < P.q := P.Nδ.trans P.δq

def gaps : Gaps where
  c := P.γ-P.Y
  D := P.Y-P.i
  t := P.p-P.γ
  w := P.N-P.p
  r := P.δ-P.N
  j := P.q-P.δ
  cp := sub_pos.mpr P.Yγ
  Dp := sub_pos.mpr P.iY
  tp := sub_pos.mpr P.γp
  wp := sub_pos.mpr P.pN
  rp := sub_pos.mpr P.Nδ
  jp := sub_pos.mpr P.δq
  cap := by linarith only [P.cap]

def arm (b f : Bool) : Arm := ⟨P.gaps,b,f⟩

/-- Use the left repeated node and the constant multiplier for common lengths. -/
abbrev G := P.arm false false

def fcn := P.shift P.δ * P.shift P.γ * (P.shift P.Y)⁻¹ * (P.shift P.i)⁻¹
def main := P.shift P.N * (P.shift P.Y)⁻¹ * (P.shift P.i)⁻¹
def linear (f : Bool) := const (P.arm false f).Q - const (P.arm false f).rate * P.shift P.q
def g₀ (f : Bool) := P.linear f * P.main
def g₁ (f : Bool) := P.g₀ f * (P.shift P.i)⁻¹
def g₂ (f : Bool) := P.g₁ f * (P.shift P.α)⁻¹

end Stage

end
end SPR.N9.PairJet
