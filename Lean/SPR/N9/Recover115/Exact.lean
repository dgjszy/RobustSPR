import SPR.N9.Recover115.Criterion

/-!
# Three charges of the normalized one-dimensional problem
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Recover115
variable {D : Frame} (F : D.Fifth)

def constantFee (p q : ℝ) :=
  fixed F.taken (F.draw p q) (q-D.β) (F.v-D.i) (D.k-D.β) (D.β-F.v)

def leftFee (p q : ℝ) :=
  Recover115.debit F.taken (F.draw p q) (q-D.β) (F.v-D.i) (D.k-D.β) (D.β-F.v) (F.v-D.τ)

def rightFee (p q : ℝ) :=
  F.draw p q*(q-D.β)*right (F.v-D.i) (D.k-D.β) (D.β-F.v)

/-- Test independent of the unknown d and x. -/
def allows (p q : ℝ) :=
  ∀ z, 0 < z → z < D.β-F.v → 0 < F.rightFee p q-F.draw p q*z^2 →
    F.constantFee p q + test (D.β-F.v) (F.leftFee p q) (F.rightFee p q) (F.draw p q) z < 1

theorem paid_split (p q : ℝ) :
    F.taken*((D.x-D.τ)/(D.x-F.v)) +
      F.draw p q*(q-D.x)*((D.x-D.i)/(D.x-F.v)*D.risk D.x) =
    F.constantFee p q + (F.leftFee p q/(D.x-F.v) + F.rightFee p q/(D.β-D.x) +
      F.draw p q*(D.β-D.x)) := by
  have h := dual (sub_pos.mpr F.vx) (sub_pos.mpr D.xβ)
    F.taken (F.draw p q) (q-D.β) (F.v-D.i) (D.k-D.β) (F.v-D.τ)
  rw [show D.x-F.v+(D.β-D.x)=D.β-F.v by ring,
    show D.x-F.v+(F.v-D.τ)=D.x-D.τ by ring,
    show q-D.β+(D.β-D.x)=q-D.x by ring,
    show D.x-F.v+(F.v-D.i)=D.x-D.i by ring,
    show D.β-D.x+(D.k-D.β)=D.k-D.x by ring] at h
  unfold constantFee leftFee rightFee risk
  simpa only [add_assoc] using h

end
end SPR.N9.Twelve.Frame.Fifth
