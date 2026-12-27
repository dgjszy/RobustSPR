import SPR.N9.Bend.FanRead

/-!
# Three rising ratios from one cubic reading, with the unspent tail terms
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


/-- Logarithms of the three ratios in the common seven-mark comparison. -/
def A₁ := L.rate L.r + L.rate L.s + L.rate L.i - (L.rate 0 + L.rate L.c + L.rate L.d)
def A₂ := 2 * L.rate L.a + 2 * L.rate L.b + L.rate L.i -
  (L.rate L.Z + L.rate L.η + L.rate L.π + L.rate L.c + L.rate L.d)
def A₃ := L.A₁ + L.A₂ + L.rate L.h + L.rate L.η + L.rate L.π
def jump (R : ℝ[X]) := growth L.f L.g R - L.rate 0 - 2 * L.rate L.j

theorem tail : L.rate L.n + L.rate L.Z < L.rate L.z + L.rate L.o := by
  rcases le_total L.z L.o with h|h
  · rw [Z,max_eq_right h]
    exact add_lt_add_left (step_right L.fg L.gn L.nz) _
  rw [Z,max_eq_left h,add_comm (L.rate L.n)]
  exact add_lt_add_right (step_right L.fg L.gn (L.nW.trans L.Wo)) _

theorem A₁p : 0 < L.A₁ := by
  have h : 0 < L.rate L.r + L.rate L.s + L.rate L.α + L.rate L.i -
      (L.rate 0 + L.rate L.c + L.rate L.d + L.rate L.η) := L.down
  unfold A₁
  linarith only [h,step_left L.fg L.αη L.ηf]

variable {R : ℝ[X]}

theorem cost (hR : Peel L.P R L.a L.b L.w) :
    L.energy + L.rate L.r + L.rate L.s + L.rate L.h + L.rate L.l =
      2 * (L.rate L.a + L.rate L.b + L.rate L.w) + growth L.f L.g R := by
  linarith only [L.energy_eq,hR.rate L.Pf L.Pg]

theorem margin₂ (hR : Peel L.P R L.a L.b L.w) :
    L.rate L.B - L.rate L.k + (L.rate L.ρ - L.rate L.α) + (L.rate L.γ - L.rate L.w)+
      (L.rate L.L₃ - L.rate L.w) + (L.rate L.δ - L.rate L.j) < L.A₂ + L.jump R := by
  unfold A₂ jump
  linarith only [L.strictly,L.balance,L.cost hR,L.tail]

theorem margin₃ (hR : Peel L.P R L.a L.b L.w) :
    2 * (L.rate L.B - L.rate L.k + (L.rate L.η - L.rate L.α) + (L.rate L.L₃ - L.rate L.w))+
      (L.rate L.o - L.rate L.n) + (L.rate L.z - L.rate L.l) < L.A₃ + L.jump R := by
  unfold A₃ A₂ A₁ jump
  linarith only [L.nonneg,L.balance,L.cost hR,L.tail]

/-- When the cubic fails the desired strict lower bound all three ratios rise. -/
theorem rising (hR : Peel L.P R L.a L.b L.w) (hr : L.jump R ≤ 0) :
    0 < L.A₁ ∧ 0 < L.A₂ ∧ 0 < L.A₃ := by
  have h₀ := step_middle L.fB L.Bk L.kg
  have h₁ := step_right L.fg L.gw (L.wγ.trans L.γL₃)
  refine ⟨L.A₁p,?_,?_⟩
  · linarith only [L.margin₂ hR,hr,h₀,h₁,step_left L.fg L.αρ L.ρf,
      step_right L.fg L.gw L.wγ,step_right L.fg L.gj L.jδ]
  linarith only [L.margin₃ hR,hr,h₀,h₁,step_left L.fg L.αη L.ηf,
    step_right L.fg L.gn (L.nW.trans L.Wo),step_right L.fg (L.gj.trans L.jl) L.lz]

end Fan

end
end SPR.N9.Bend

