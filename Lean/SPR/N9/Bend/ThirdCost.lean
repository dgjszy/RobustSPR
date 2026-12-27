import SPR.N9.Bend.Third

/-!
# The first and third marks in one descending coordinate
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


abbrev U := L.Y L.u
abbrev S₀ := L.Y L.s
abbrev P₀ := L.Y L.π
abbrev C₀ := L.Y L.c
abbrev D₀ := L.Y L.d
abbrev E₀ := L.Y L.η
abbrev X₀ := L.Y L.ξ
abbrev H₀ := L.Y L.h
abbrev Z₀ := L.Y L.Z
abbrev B₀ := L.Y L.B
abbrev b₀ := L.Y L.b

theorem yu : 0 < L.U := L.rising_Y L.au
theorem Uc : L.U < L.C₀ := L.descending L.ac L.cu
theorem cE : L.C₀ < L.E₀ := L.cut.CE
theorem UE : L.U < L.E₀ := L.Uc.trans L.cE
theorem XU : L.X₀ < L.U := L.descending L.au L.uξ
theorem SX : L.S₀ < L.X₀ := L.descending L.aξ L.ξs
theorem PX : L.P₀ < L.X₀ := L.descending L.aξ L.ξπ
theorem U1 : 1 < L.U := L.cut.X1.trans L.XU
theorem ps : 0 < L.S₀ := L.rising_Y (L.ab.trans L.bs)
theorem hpU : L.H₀ < L.U := L.descending L.au L.uh

def gapU (x : ℝ) := |L.U - L.Y x|

theorem gapU_eq {x : ℝ} (ha : L.a ≠ x) (hb : L.u ≠ x) :
    L.gapU x = L.Y L.u * Real.exp (L.stepU x) := by
  have h : L.Y L.u - L.Y x = L.Y L.u * ((L.u - x) / (L.a - x)) := by
    have ha' := sub_ne_zero.mpr ha
    have hx := sub_ne_zero.mpr ha.symm
    have hp := sub_pos.mpr L.au
    unfold Y
    field_simp
    ring
  rw [gapU,h,abs_mul,abs_of_pos L.yu,abs_div,stepU,step,changeLog,
    Real.exp_sub,← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr hb)),
    ← Real.log_abs,Real.exp_log (abs_pos.mpr (sub_ne_zero.mpr ha))]


theorem upperU {x : ℝ} (h : L.u < x) : L.gapU x = L.U - L.Y x :=
  abs_of_pos (sub_pos.mpr (L.descending L.au h))

theorem lowerU {x : ℝ} (h : L.a < x) (k : x < L.u) : L.gapU x = L.Y x - L.U := by
  rw [gapU,abs_sub_comm,abs_of_pos (sub_pos.mpr (L.descending h k))]

def priceU := L.U * (L.U - L.H₀) ^ 2 * (L.E₀ - L.U)
def offerU := (L.C₀ - L.U) * (L.U - L.D₀) * (L.U - L.Z₀) ^ 2

theorem reading :
    (L.U - L.S₀) * (L.U - L.P₀) * L.priceU * L.H.eval L.a <
      L.offerU * (L.U - L.X₀) * (L.U - 1) * L.H₁.eval L.a := by
  have he := Real.exp_lt_exp.mpr L.cheapU
  simp only [two_mul,Real.exp_add,Real.exp_log L.H₀p,Real.exp_log L.H₁p] at he
  have hπ := L.uξ.trans L.ξπ
  have hs := L.uξ.trans L.ξs
  have hi : L.U * L.gapU L.s * L.gapU L.π * L.gapU L.h ^ 2 * L.gapU L.η * L.H.eval L.a <
      L.gapU L.c * L.gapU L.d * L.gapU L.Z ^ 2 * L.gapU L.ξ * L.gapU L.A * L.H₁.eval L.a := by
    rw [L.gapU_eq (L.ab.trans L.bs).ne hs.ne,L.gapU_eq (L.ab.trans L.bπ).ne hπ.ne,
      L.gapU_eq (L.ab.trans L.bh).ne L.uh.ne,L.gapU_eq L.aη.ne L.ηu.ne',
      L.gapU_eq L.ac.ne L.cu.ne',L.gapU_eq (L.ab.trans L.bd).ne L.ud.ne,
      L.gapU_eq (L.ab.trans L.bZ).ne L.uZ.ne,L.gapU_eq L.aξ.ne L.uξ.ne,
      L.gapU_eq L.aA.ne L.uA.ne]
    linarith only [mul_lt_mul_of_pos_left he (pow_pos L.yu 6)]
  rw [L.upperU hs,L.upperU hπ,L.upperU L.uh,L.lowerU L.aη L.ηu,L.lowerU L.ac L.cu,
    L.upperU L.ud,L.upperU L.uZ,L.upperU L.uξ,L.upperU L.uA,L.unit] at hi
  unfold priceU offerU
  convert hi using 1
  ring

end Fan

end
end SPR.N9.Bend

