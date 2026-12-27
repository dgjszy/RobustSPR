import SPR.N9.Twin.Move
import SPR.N9.Residues.TailCross

/-!
# A nonstrict comparison at two upper roots suffices for the strict tail gap
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

open Residues (edge)

theorem H_ratio (t : ℝ) :
    t⁻¹ ^ 4 * (-L.H.eval t) = L.H.coeff 4 *
      (edge 0 L.η t * edge 0 L.B t * (edge 0 L.L₃ t * (-edge 0 L.o t))) := by
  have e : L.H.eval t = L.H.coeff 4 *
      ((t - L.η) * (t - L.B) * (t - L.L₃) * (t - L.o)) := L.ok.edge_eval true false t
  rw [e]
  simp only [edge,sub_zero,div_eq_mul_inv]
  ring

theorem tail_read :
    L.W₄⁻¹ ^ 4 * (-L.H.eval L.W₄) ≤ L.N⁻¹ ^ 4 * (-L.H.eval L.N) := by
  have hn := L.ok.zpos true true 2
  have hw := L.ok.zpos true true 3
  have hd : L.W.natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (L.ok.edge true true) (L.ok.edge true false))
  have h := L.ok.flip.width_mono false (inv_pos.mpr hw) (inv_anti₀ hn L.NW.le)
  rw [Data.flip_width] at h
  change (L.W.reflect 4).eval L.W₄⁻¹ ≤ (L.W.reflect 4).eval L.N⁻¹ at h
  rw [Windows.Data.inv_eval hd (inv_pos.mpr hw),Windows.Data.inv_eval hd (inv_pos.mpr hn),
    inv_inv,inv_inv,W,Data.W,eval_sub,eval_sub,L.ok.root true true 2,L.ok.root true true 3,
    zero_sub,zero_sub] at h
  exact h

theorem LN : L.L₃ < L.N := L.ok.order true 2
theorem bW₄ : L.b < L.W₄ := L.bL₃.trans (L.LN.trans L.NW)
theorem uW : L.u < L.W₄ := L.uN.trans L.NW
theorem vW : L.v < L.W₄ := L.vN.trans L.NW
theorem hW : L.h < L.W₄ := L.hγ.trans (L.γL₃.trans (L.LN.trans L.NW))

theorem outer :
    1 / L.W₄ - 1 / L.o < 1 / L.L₃ - 1 / L.N := by
  have h := L.tail_read
  rw [L.H_ratio,L.H_ratio] at h
  exact Residues.outer_gap (L.ok.zpos true false 0) (L.ηb.trans L.bB)
    (L.ok.upper true false (by decide)) L.LN L.NW
    (le_of_mul_le_mul_left h (L.ok.top true false)) L.Wo

end
end SPR.N9.Bend.Fan
