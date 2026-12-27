import SPR.N9.BCut.Slope
import SPR.N9.BCut.Origin
import SPR.N9.BCut.Strip

/-!
# Pairing all remaining factors before normalization
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open BCut

theorem strip_p :
    L.cut L.c * (-L.cut L.η) * L.cut L.d * L.cut L.B * L.cut L.γ <
      L.surplus * L.cut L.s * L.cut L.π * (-L.cut L.ρ) * L.cut L.q ^ 2 := by
  have he : 0 < -L.cut L.η := neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr L.ηb)
    (sub_pos.mpr (L.aρ.trans L.ρη)))
  have hr := he.trans (gain_front L.aρ L.ρη L.ηb)
  refine strip ?_ (L.bp.trans (gain_left L.rp L.ra L.ab))
    (L.cut_pos L.bs) (L.cut_pos L.bh) (L.cut_pos L.bl) hr (L.cut_pos L.bπ)
    (L.cut_pos L.bγ) (L.cut_pos L.bδ) L.bp (L.cut_pos L.bc) (L.cut_pos L.bd)
    (L.cut_pos L.bz) he (L.cut_pos L.bB) L.origin_ratio
    (edge_mono L.ab L.bh (L.hγ.trans L.γj))
    (edge_mono L.ab L.bγ (L.γL₃.trans (L.L₃N.trans
      ((L.ok.upper true true (by decide : (2 : Fin 4) < 3)).trans L.W₄o))))
    (edge_mono L.ab L.bl (L.lm.trans L.mq))
    (edge_mono L.ab L.bδ L.δq) (edge_mono L.ab L.bγ L.γL₃)
  change (L.cut L.r * L.cut L.s * L.cut L.h * L.cut L.l) *
      (-L.cut L.ρ * L.cut L.π * L.cut L.γ * L.cut L.δ) * L.a =
    L.b * (L.cut L.c * L.cut L.d * L.cut L.j * L.cut L.z) *
      (-L.cut L.η * L.cut L.B * L.cut L.L₃ * L.cut L.o)
  simp only [neg_mul,mul_neg,L.cut_P]

end
end SPR.N9.Residues.Row
