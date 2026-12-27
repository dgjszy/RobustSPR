import SPR.N9.Residues.Raw

/-!
# Two simultaneous distance restrictions in the original units
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

/-- The low-root gap needs just b < c, not the quantitative comparison at b. -/
theorem low_gap :
    rate L.a L.A + rate L.a L.B + rate L.a L.h - rate L.a L.γ <
      rate L.a L.η - rate L.a L.ξ := by
  have hh := L.front
  have he : rate L.a L.c < rate L.a L.b :=
    one_div_lt_one_div_of_lt (sub_pos.mpr L.ab) (sub_lt_sub_right L.bc _)
  unfold earlyFee at hh
  linarith only [hh,he]

/-- The charges of m,n,q can all be retained. -/
theorem steep_core :
    ∃ t ∈ Set.Icc L.a L.b,
      2 * rate t L.ξ + rate t L.A + rate t L.d + 2 * rate t L.B - rate t L.γ +
        rate t L.m + rate t L.n + rate t L.q < rate t L.s + 2 * rate t L.π := by
  obtain ⟨t,ht,he⟩ := L.steep
  refine ⟨t,ht,?_⟩
  have h := ht.2
  unfold burden feeX feeF at he
  linarith only [he,L.paid h L.bu L.uξ,
    L.paid h (show L.b < L.i from L.slot_right 2) L.iA,
    L.paid h (show L.b < L.v from L.slot_right 3) L.vd,
    L.paid h (show L.b < L.f from L.slot_right 4) L.fB,
    L.paid h (show L.b < L.g from L.slot_right 6) L.gh,
    L.paid h (show L.b < L.w from L.slot_right 7) L.wγ,
    L.paid h (show L.b < L.N from L.slot_right 9) L.Nδ,
    L.paid h (show L.b < L.y from L.slot_right 10) L.yl,L.paid h L.bγ
      (L.γL₃.trans (L.L₃N.trans L.Nδ))]

end Row
end
end SPR.N9.Residues
