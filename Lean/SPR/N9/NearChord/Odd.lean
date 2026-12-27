import SPR.N9.Prices667.Remove

/-!
# The odd term of the divided spectrum at any point between g and h
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Bow

def oddPrice (t : ℝ) := Real.log M.σ + (gap M.c t + gap M.d t + gap t M.j + gap t M.z) +
    (gap M.ξ t + gap M.A t + gap t M.N + gap t M.W)

theorem odd_term {t : ℝ} (ha : M.g ≤ t) (hb : t ≤ M.h) :
    0 < M.Cw.eval t * (M.H true).eval t ∧
    Tag (M.Cw.eval t * (M.H true).eval t) (M.oddPrice t) := by
  have hc := M.cg.trans_le ha
  have hd := M.dg.trans_le ha
  have hj := hb.trans_lt M.hj
  have hz := hj.trans (M.jq.trans M.qz)
  have hx := (M.ξs.trans M.sg).trans_le ha
  have hi := (M.Af.trans M.fg).trans_le ha
  have hn := hj.trans (M.jy.trans M.yN)
  have hw := hn.trans M.NW
  rw [M.weakC,M.H_high]
  refine ⟨?_,((Tag.same M.sp).mul ((((Tag.up hc).mul (Tag.up hd)).mul
    (Tag.down hj)).mul (Tag.down hz))).mul
    ((((Tag.up hx).mul (Tag.up hi)).mul (Tag.down hn)).mul (Tag.down hw))⟩
  rw [mul_assoc ((t-M.c)*(t-M.d)),mul_assoc ((t-M.ξ)*(t-M.A))]
  exact mul_pos (mul_pos M.sp (mul_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hd))
    (mul_pos_of_neg_of_neg (sub_neg.mpr hj) (sub_neg.mpr hz))))
    (mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hi))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hn) (sub_neg.mpr hw)))

theorem above_g :
    M.oddPrice M.g < Real.log ((M.reduced true).eval M.g) := by
  obtain ⟨hp,h⟩ := M.odd_term le_rfl M.gh.le
  rw [← h.value]
  apply Real.log_lt_log hp
  rw [reduced,eval_add,eval_mul,eval_mul]
  exact lt_add_of_pos_left _ (mul_pos M.Xg M.Gg)

theorem at_h :
    Tag ((M.reduced true).eval M.h) (M.oddPrice M.h) := by
  have he : M.Xw.eval M.h = 0 := by rw [M.weakX]; simp
  rw [reduced,eval_add,eval_mul,eval_mul,he,zero_mul,zero_add]
  exact (M.odd_term M.gh.le le_rfl).2

end
end SPR.N9.LastSeven.Face
