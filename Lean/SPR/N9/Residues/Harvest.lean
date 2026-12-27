import SPR.N9.Residues.Seam
import SPR.N9.Residues.Pay
import SPR.N9.Residues.Sum

/-!
# The first two contacts force a bound for the normalized product
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem cut_pos {e : ℝ} (h : L.b < e) : 0 < L.cut e := edge_pos L.ab h

theorem cut_bound : L.cut L.s * L.cut L.π < L.cut L.c * L.cut L.q := by
  have hl := tail_cross L.ap L.ab L.bL₃ L.L₃N L.Nq L.bo L.tail_gap
  have hx : L.cut L.L₃ * L.cut L.o < L.cut L.q * L.cut L.δ :=
    hl.trans (mul_lt_mul_of_pos_left (edge_mono L.ab (L.bL₃.trans L.L₃N) L.Nδ)
      (L.cut_pos L.bq))
  have he : 0 < -L.cut L.η :=
    neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr L.ηb)
      (sub_pos.mpr (L.aρ.trans L.ρη)))
  exact pay L.cut_P L.bp (L.cut_pos L.bc) (L.cut_pos L.bd) (L.cut_pos L.bj)
    (L.cut_pos L.bz) (L.cut_pos L.bB) he (mul_pos (L.cut_pos L.bL₃) (L.cut_pos L.bo))
    (L.cut_pos L.bδ) (gain_left L.rp L.ra L.ab) (gain_front L.aρ L.ρη L.ηb)
    (edge_mono L.ab L.bd (L.dB.trans L.Bh))
    (edge_mono L.ab L.bB (L.Bh.trans L.hγ))
    (edge_mono L.ab L.bj (L.jδ.trans (L.δy.trans L.yl))) hx (edge_lt L.ab L.bz)

theorem cut_eq {e : ℝ} (h : L.b < e) (he : e < L.q) :
    L.cut e = (1 - L.x L.b / L.x e) * L.cut L.q := by
  have := L.scale_pos
  have := sub_pos.mpr he
  have := sub_pos.mpr (L.ab.trans h)
  have := sub_pos.mpr L.bq
  have := sub_pos.mpr L.aq
  unfold cut edge x
  field_simp
  ring

/-- The term sπ/c is measured using the true weak root c. -/
theorem cut_product :
    L.x L.s * L.x L.π / L.x L.c < L.x L.ξ + L.Z := by
  have h := L.cut_bound
  rw [L.cut_eq L.bs L.sq,L.cut_eq L.bπ L.πq,
    L.cut_eq L.bc (L.cu.trans (L.uξ.trans L.ξq)),mul_mul_mul_comm,
    mul_assoc _ (L.cut L.q)] at h
  have hh := lt_of_mul_lt_mul_right h (mul_pos (L.cut_pos L.bq) (L.cut_pos L.bq)).le
  have hc := L.xbp.trans L.xbc
  have hs := L.xξp.trans L.xξs
  have hp := L.xξp.trans L.xξπ
  have hk : L.x L.s * L.x L.π / L.x L.c < L.x L.s + L.x L.π - L.x L.b := by
    rw [div_lt_iff₀ hc]
    apply lt_of_mul_lt_mul_left _ L.xbp.le
    field_simp at hh
    linarith only [hh]
  linarith only [hk,L.pair_sum]

end Row
end
end SPR.N9.Residues
