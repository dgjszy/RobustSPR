import SPR.N9.Bend.Comparison

/-!
# The physical first pair supplies a strict logarithmic budget
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


theorem ra : L.r < L.a := L.left.left 1 (by decide) (by decide)
theorem rp : 0 < L.r := L.ok.wpos 1 (by decide) (by decide)
theorem ρb : L.ρ < L.b := L.ρη.trans L.ηb
theorem bξ : L.b < L.ξ := L.bc.trans (L.cu.trans L.uξ)
theorem ξs : L.ξ < L.s :=
  L.ok.after true true 0 3 (by decide) (by decide) (by decide) (by decide)
theorem bs : L.b < L.s := L.bξ.trans L.ξs
theorem bπ : L.b < L.π := L.bξ.trans L.ξπ
theorem bd : L.b < L.d := L.right.right 4 (by decide) (by decide)
theorem bB : L.b < L.B := L.bf.trans L.fB
theorem bh : L.b < L.h := L.bf.trans (L.fg.trans L.gh)
theorem hγ : L.h < L.γ := L.hw.trans L.wγ
theorem L₃δ : L.L₃ < L.δ := L.ok.bands true false false true 2 3 (by decide)
theorem bL₃ : L.b < L.L₃ := L.bh.trans (L.hγ.trans L.γL₃)
theorem bZ : L.b < L.Z := L.bh.trans L.hZ
theorem bo : L.b < L.o := L.bL₃.trans (L.ok.upper true false (by decide))
theorem bz : L.b < L.z := L.bh.trans (L.hj.trans (L.jl.trans L.lz))

abbrev earlyRate (x : ℝ) := step L.a L.b x

theorem early_account :
    L.earlyRate L.r + L.earlyRate L.s + L.earlyRate L.h + L.earlyRate L.l +
      (L.earlyRate L.ρ + L.earlyRate L.π + L.earlyRate L.γ + L.earlyRate L.δ) =
    L.earlyRate 0 + (L.earlyRate L.c + L.earlyRate L.d + L.earlyRate L.j + L.earlyRate L.z) +
      (L.earlyRate L.η + L.earlyRate L.B + L.earlyRate L.L₃ + L.earlyRate L.o) := by
  have h := L.left.balance L.right L.ok true false (by decide) (by decide)
  rw [L.left.weak_growth L.right L.ok false,L.left.weak_growth L.right L.ok true,
    L.left.edge_growth L.right L.ok false true (by decide),
    L.left.edge_growth L.right L.ok true false (by decide)] at h
  exact h

theorem early_bill :
    L.earlyRate L.r + L.earlyRate L.s + 2 * L.earlyRate L.h + L.earlyRate L.ρ + L.earlyRate L.π <
    L.earlyRate 0 + L.earlyRate L.c + L.earlyRate L.d + 2 * L.earlyRate L.Z +
      L.earlyRate L.η + L.earlyRate L.B := by
  have cap (x : ℝ) (hx : L.b < x) (hz : x ≤ L.Z) : L.earlyRate x ≤ L.earlyRate L.Z := by
    rcases hz.eq_or_lt with rfl|h
    · exact le_rfl
    exact (step_right L.ab hx h).le
  linarith only [L.early_account,cap _ L.bo (le_max_right _ _),cap _ L.bz (le_max_left _ _),
    step_right L.ab L.bh L.hγ,step_right L.ab (L.bh.trans L.hj) L.jl,
    step_right L.ab L.bL₃ L.L₃δ]

theorem cheap_bill :
    L.earlyRate L.s + 2 * L.earlyRate L.h + L.earlyRate L.π <
    L.earlyRate L.c + L.earlyRate L.d + 2 * L.earlyRate L.Z + L.earlyRate L.B := by
  linarith only [L.early_bill,step_left L.ab L.rp L.ra,step_middle L.aρ L.ρη L.ηb]

end Fan

end
end SPR.N9.Bend

