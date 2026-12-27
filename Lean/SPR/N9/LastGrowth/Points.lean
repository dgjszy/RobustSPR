import SPR.N9.LastCost.TwoPoles

/-!
# Comparing the actual first and sixth rows
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem at_g : (M.reduced false).eval M.g = 0 := Model.lower M 5 rfl
theorem gh : M.g < M.h := M.gB.trans M.Bh
theorem gk : M.g < M.k := M.gB.trans M.Bk
theorem gn : M.g < M.n := M.gq.trans M.qn
theorem gl : M.g < M.l := M.gh.trans M.hl
theorem gj : M.g < M.j := M.gh.trans M.hj
theorem sg : M.s < M.g := M.sv.trans M.vg
theorem ai : M.a < M.i := M.av.trans M.vi
theorem ig : M.i < M.g := (M.iA.trans (M.Af.trans M.fg))
theorem gp : 0 < M.g := M.init.trans_lt M.ag

theorem Xa : 0 < M.Xw.eval M.a := by
  have hs := M.ar.trans M.rs
  have hh := hs.trans M.sh
  rw [M.weakX,mul_assoc (_*_)]
  exact mul_pos (M.lead false) (mul_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr M.ar) (sub_neg.mpr hs))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr (M.am.trans M.ml))))

theorem Xg : 0 < M.Xw.eval M.g := by
  rw [M.weakX,mul_assoc (_*_)]
  exact mul_pos (M.lead false) (mul_pos
    (mul_pos (sub_pos.mpr (M.rs.trans M.sg)) (sub_pos.mpr M.sg))
    (mul_pos_of_neg_of_neg (sub_neg.mpr M.gh) (sub_neg.mpr M.gl)))

theorem Ga : M.G.eval M.a < 0 := by
  rw [M.G_eval]
  exact mul_neg_of_pos_of_neg (M.top false false) (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr M.ai) (sub_neg.mpr (M.ag.trans M.gk)))
    (sub_neg.mpr (M.ag.trans M.gn)))

theorem Gg : 0 < M.G.eval M.g := by
  rw [M.G_eval,mul_assoc (_-_)]
  exact mul_pos (M.top false false) (mul_pos (sub_pos.mpr M.ig)
    (mul_pos_of_neg_of_neg (sub_neg.mpr M.gk) (sub_neg.mpr M.gn)))

theorem Pa : 0 < M.upper.eval M.a := by
  rw [M.at_low M.reducedZero]
  exact mul_pos M.Xa (M.positive_width false M.init)

theorem Pg : 0 < M.upper.eval M.g := by
  rw [M.at_low M.at_g]
  exact mul_pos M.Xg (M.positive_width false M.gp.le)

end
end SPR.N9.LastSeven.Face
