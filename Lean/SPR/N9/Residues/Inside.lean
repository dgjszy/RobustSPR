import SPR.N9.Residues.Chart

/-!
# Interior chart values needed in both readings
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem bq : L.b < L.q := L.bA.trans L.Aq
theorem ξA : L.ξ < L.A := L.ξs.trans L.sA
theorem ξq : L.ξ < L.q := L.ξA.trans L.Aq
theorem πA : L.π < L.A := L.πi.trans L.iA
theorem Ad : L.A < L.d := L.Av.trans L.vd
theorem dB : L.d < L.B := L.df.trans L.fB
theorem Bh : L.B < L.h := L.Bk.trans (L.kg.trans L.gh)
theorem hγ : L.h < L.γ := L.hw.trans L.wγ
theorem nq : L.n < L.q := L.nW₄.trans L.W₄q
theorem mq : L.m < L.q := L.mn.trans L.nq
theorem δq : L.δ < L.q := L.δy.trans (L.yl.trans (L.lm.trans L.mq))
theorem γq : L.γ < L.q := L.γj.trans (L.jδ.trans L.δq)
theorem hq : L.h < L.q := L.hγ.trans L.γq
theorem Bq : L.B < L.q := L.Bh.trans L.hq
theorem dq : L.d < L.q := L.dB.trans L.Bq
theorem ηq : L.η < L.q := L.ηb.trans L.bq
theorem πq : L.π < L.q := L.πA.trans L.Aq
theorem sq : L.s < L.q := L.sA.trans L.Aq
theorem xρp : 0 < L.x L.ρ := L.x_pos L.aρ (L.ρη.trans L.ηq)
theorem xρη : L.x L.ρ < L.x L.η := L.x_lt L.ρη L.ηq
theorem xηp : 0 < L.x L.η := L.xρp.trans L.xρη
theorem xηb : L.x L.η < L.x L.b := L.x_lt L.ηb L.bq
theorem xbp : 0 < L.x L.b := L.xηp.trans L.xηb
theorem xbc : L.x L.b < L.x L.c := L.x_lt L.bc (L.cu.trans (L.uξ.trans L.ξq))
theorem xcξ : L.x L.c < L.x L.ξ := L.x_lt (L.cu.trans L.uξ) L.ξq
theorem xbξ : L.x L.b < L.x L.ξ := L.xbc.trans L.xcξ
theorem xξs : L.x L.ξ < L.x L.s := L.x_lt L.ξs L.sq
theorem xξπ : L.x L.ξ < L.x L.π := L.x_lt L.ξπ L.πq
theorem xξp : 0 < L.x L.ξ := L.xbp.trans L.xbξ
theorem xξ1 : L.x L.ξ < 1 := L.x_unit L.ξA
theorem xπ1 : L.x L.π < 1 := L.x_unit L.πA
theorem xs1 : L.x L.s < 1 := L.x_unit L.sA
theorem x1d : 1 < L.x L.d := by simpa only [x_A] using L.x_lt L.Ad L.dq
theorem xdB : L.x L.d < L.x L.B := L.x_lt L.dB L.Bq
theorem xBh : L.x L.B < L.x L.h := L.x_lt L.Bh L.hq
theorem xhγ : L.x L.h < L.x L.γ := L.x_lt L.hγ L.γq

end Row
end
end SPR.N9.Residues
