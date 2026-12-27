import SPR.N9.Residues.Factors

/-!
# One list of actual distances pays for both reductions
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem paid {x y t : ℝ} (ht : t ≤ L.b) (hx : L.b < x) (h : x < y) :
    rate t y < rate t x :=
  one_div_lt_one_div_of_lt (sub_pos.mpr (ht.trans_lt hx)) (sub_lt_sub_right h _)

theorem extra {x t : ℝ} (ht : t ≤ L.b) (hx : L.b < x) : 0 < rate t x :=
  one_div_pos.mpr (sub_pos.mpr (ht.trans_lt hx))

theorem joint_pay {t : ℝ} (h : t ≤ L.b) :
    L.feeX t + L.feeF t + L.feeH t + rate t L.i + rate t L.v + rate t L.f ≤
      L.burden t := by
  unfold feeX feeF feeH burden
  linarith only [L.paid h L.bu (L.uξ.trans L.ξs),L.paid h L.bξ L.ξπ,
    L.paid h (show L.b < L.g from L.slot_right 6) L.gh,
    L.paid h (show L.b < L.w from L.slot_right 7) (L.wγ.trans L.γL₃),
    L.paid h (show L.b < L.N from L.slot_right 9) L.Nδ,
    L.paid h (show L.b < L.y from L.slot_right 10) L.yl,
    L.paid h (show L.b < L.n from L.slot_right 12) (L.nW₄.trans L.W₄o),
    L.extra h (show L.b < L.m from L.slot_right 11),
    L.extra h (show L.b < L.q from L.slot_right 13)]

def earlyFee := rate L.a L.A + rate L.a L.B + rate L.a L.h -
  rate L.a L.γ + rate L.a L.ξ - rate L.a L.c

theorem joint_front :
    L.feeX L.a + L.feeF L.a + L.feeH L.a + L.earlyFee ≤ L.burden L.a := by
  have h := L.ab.le
  unfold earlyFee
  linarith only [L.joint_pay h,L.paid h (show L.b < L.i from L.slot_right 2) L.iA,
    L.paid h (show L.b < L.v from L.slot_right 3)
      (L.vd.trans (L.df.trans (L.fB.trans (L.Bk.trans (L.kg.trans L.gh))))),
    L.paid h (show L.b < L.f from L.slot_right 4) L.fB,
    L.extra h L.bγ,L.paid h L.bc (L.cu.trans L.uξ)]

theorem odd_front :
    L.feeC L.a + L.feeF L.a + L.feeH L.a + L.earlyFee ≤ L.burden L.a := by
  have h := L.ab.le
  unfold feeC feeF feeH burden earlyFee
  linarith only [L.paid h L.bu (L.uξ.trans L.ξπ),
    L.paid h (show L.b < L.v from L.slot_right 3) L.vd,
    L.paid h (show L.b < L.w from L.slot_right 7) (L.wγ.trans L.γL₃),
    L.paid h (show L.b < L.N from L.slot_right 9) L.Nδ,
    L.paid h (show L.b < L.n from L.slot_right 12) (L.nW₄.trans L.W₄o),
    L.paid h (show L.b < L.q from L.slot_right 13) L.qz,
    L.paid h (show L.b < L.i from L.slot_right 2) L.iA,
    L.paid h (show L.b < L.f from L.slot_right 4) L.fB,
    L.paid h (show L.b < L.g from L.slot_right 6) L.gh,
    L.paid h L.bγ L.γj,L.extra h (show L.b < L.y from L.slot_right 10),
    L.extra h (show L.b < L.m from L.slot_right 11)]

end Row
end
end SPR.N9.Residues
