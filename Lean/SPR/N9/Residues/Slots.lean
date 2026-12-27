import SPR.N9.Residues.Peaks
import SPR.N9.Residues.Valleys
import SPR.N9.Residues.Markers
import SPR.N9.Residues.Shape

/-!
# Fourteen fixed interlacing sites with no auxiliary comparison roots
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

/-- Every site is an original contact or a true root. -/
def slots : Fin 14 → ℝ :=
  ![L.u,L.ξ,L.i,L.v,L.f,L.B,L.g,L.w,L.γ,L.N,L.y,L.m,L.n,L.q]

theorem slot_order : StrictMono L.slots := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact L.uξ
  · exact L.ok.bands true true false false 0 1 (by decide)
  · exact L.iA.trans L.Av
  · exact L.vd.trans L.df
  · exact L.fB
  · exact L.Bk.trans L.kg
  · exact L.gh.trans L.hw
  · exact L.wγ
  · exact L.ok.bands false true true true 2 2 (by decide)
  · exact L.Nδ.trans (L.δy)
  · exact L.yl.trans L.lm
  · exact L.mn
  · exact L.nW₄.trans (L.W₄q)

theorem alternating : Alternates L.slots L.compare := by
  refine ⟨L.slot_order,?_⟩
  intro i
  fin_cases i
  · change 0 < (-1 : ℝ) ^ 13 * L.compare.eval L.u
    norm_num
    exact L.at_u
  · change 0 < (-1 : ℝ) ^ 12 * L.compare.eval L.ξ
    norm_num
    exact L.at_ξ
  · change 0 < (-1 : ℝ) ^ 11 * L.compare.eval L.i
    norm_num
    exact L.at_i
  · change 0 < (-1 : ℝ) ^ 10 * L.compare.eval L.v
    norm_num
    exact L.at_v
  · change 0 < (-1 : ℝ) ^ 9 * L.compare.eval L.f
    norm_num
    exact L.at_f
  · change 0 < (-1 : ℝ) ^ 8 * L.compare.eval L.B
    norm_num
    exact L.at_B
  · change 0 < (-1 : ℝ) ^ 7 * L.compare.eval L.g
    norm_num
    exact L.at_g
  · change 0 < (-1 : ℝ) ^ 6 * L.compare.eval L.w
    norm_num
    exact L.at_w
  · change 0 < (-1 : ℝ) ^ 5 * L.compare.eval L.γ
    norm_num
    exact L.at_γ
  · change 0 < (-1 : ℝ) ^ 4 * L.compare.eval L.N
    norm_num
    exact L.at_N
  · change 0 < (-1 : ℝ) ^ 3 * L.compare.eval L.y
    norm_num
    exact L.at_y
  · change 0 < (-1 : ℝ) ^ 2 * L.compare.eval L.m
    norm_num
    exact L.at_m
  · change 0 < (-1 : ℝ) ^ 1 * L.compare.eval L.n
    norm_num
    exact L.at_n
  · change 0 < (-1 : ℝ) ^ 0 * L.compare.eval L.q
    norm_num
    exact L.at_q

theorem bu : L.b < L.u := L.bc.trans L.cu
theorem slot_right (i : Fin 14) : L.b < L.slots i :=
  L.bu.trans_le (L.slot_order.monotone (Fin.zero_le i))

end Row
end
end SPR.N9.Residues
