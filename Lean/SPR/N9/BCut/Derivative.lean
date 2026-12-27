import SPR.N9.BCut.Jet

/-!
# Both jets at b use the original contact
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SPR.General
variable (L : Row)

open Tilt BCut

theorem b_jet :
    1 / (L.b - L.r) - rate L.b L.s - rate L.b L.h - rate L.b L.l +
      (1 / (L.b - L.ρ) - rate L.b L.π - rate L.b L.γ - rate L.b L.δ) =
    1 / L.b + (-rate L.b L.c - rate L.b L.d - rate L.b L.j - rate L.b L.z) +
      (1 / (L.b - L.η) - rate L.b L.B - rate L.b L.L₃ - rate L.b L.o) := by
  have hx := jet_four (L.ok.w_order false) (L.ok.deg false) (L.ok.w_zero false)
    (L.ok.lead false) (L.ra.trans L.ab).ne' L.bs.ne L.bh.ne L.bl.ne
  have hc := jet_four (L.ok.w_order true) (L.ok.deg true) (L.ok.w_zero true)
    (L.ok.lead true) L.bc.ne L.bd.ne L.bj.ne L.bz.ne
  have hf := jet_four (L.ok.z_order false true) (L.ok.edge false true)
    (L.ok.root false true) (L.ok.top false true) (L.ρη.trans L.ηb).ne'
    L.bπ.ne L.bγ.ne L.bδ.ne
  have hh := jet_four (L.ok.z_order true false) (L.ok.edge true false)
    (L.ok.root true false) (L.ok.top true false) L.ηb.ne' L.bB.ne L.bL₃.ne L.bo.ne
  have h := same_jet (hx.mul hf) (((Jet.at_X L.bp).mul hc).mul hh)
    (L.ok.sheet true false) L.bp (L.b₀.zero true false (by decide) (by decide))
  have e (t : ℝ) : 1 / (L.b - t) = -rate L.b t := by rw [rate,← div_neg,neg_sub]
  simp only [e] at h ⊢
  simp only [sub_eq_add_neg] at h ⊢
  exact h

end
end SPR.N9.Residues.Row
