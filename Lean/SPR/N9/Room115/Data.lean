import SPR.N9.Room115.Advance

/-!
# Real odd roots in the same origin as the fifth reading
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Width115
variable {D : Frame} (F : D.Fifth)

def lost := F.ε+F.ξ-D.η

/-- Matching is done before the translation, so x ≥ 0 is tested in the
original variable even if the translated first root is negative. -/
structure OddData (A : Axis) (o : ℝ) : Prop where
  op : 0 ≤ o
  early : F.ε = A.α-o
  first : A.ρ = o
  second : D.η = A.π-o
  left : F.ξ = A.i-o
  next : F.u = A.k-o
  high : D.β = A.γ-o
  low : D.ν = A.δ-o
  last : F.N = A.n-o
  rate : F.θ = A.p/A.g

structure Budget : Prop where
  gain : 0 < F.lost
  open₀ : F.u+F.lost < D.β
  shift : (-F.ε)*(D.η-F.ε) < F.lost*(F.u-F.ξ+F.lost)
  top : F.θ*((F.u+F.lost-D.τ)*(F.N-D.τ)) < (D.β-D.τ)*(D.ν-D.τ)
  bottom : D.ν-D.τ+(D.β-F.u-F.lost) ≤ F.θ*(F.N-D.τ)

namespace OddData
variable {F} {A : Axis} {o : ℝ} (h : F.OddData A o)
include h

theorem diff : F.lost = A.gap := by
  rw [lost,h.early,h.left,h.second,← h.first]
  unfold Axis.gap
  ring

theorem first_budget : F.Budget := by
  have ht := add_nonneg h.op (D.αp.trans D.ατ).le
  constructor
  · rw [h.diff]
    exact A.gap_pos
  · rw [h.next,h.diff,h.high]
    linarith only [A.room]
  · rw [h.early,h.second,h.diff,h.next,h.left,← h.first]
    have he := A.uniform
    unfold Axis.prod at he
    linarith only [he]
  · rw [h.rate,h.next,h.diff,h.last,h.high,h.low,div_mul_eq_mul_div,
      div_lt_iff₀ A.gp]
    convert A.upper ht using 1 <;> ring
  · rw [h.rate,h.next,h.diff,h.last,h.high,h.low,div_mul_eq_mul_div,
      le_div_iff₀ A.gp]
    have he := A.late ht
    unfold Axis.opening at he
    convert he using 1 <;> ring
end OddData

end
end SPR.N9.Twelve.Frame.Fifth
