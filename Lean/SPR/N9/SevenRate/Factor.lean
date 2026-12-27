import SPR.N9.LastSeven.Peel
import SPR.N9.Bow.Increase

/-!
# The actual five-factor denominator and its four moving ratios
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Bow
variable (M : Face)

def ratio (t : ℝ) :=
  term M.v M.i t * term M.f M.h t * term M.f M.k t * term M.q M.n t

theorem fh : M.f < M.h := (M.fg.trans (M.gB.trans M.Bh))
theorem fk : M.f < M.k := (M.fg.trans (M.gB.trans M.Bk))
theorem vl : M.v < M.l := (M.vm.trans M.ml)

theorem falling {t : ℝ} (ht : t < M.v) : Fall M.v t M.ratio :=
  (((term_fall ht le_rfl M.vi).mul (term_fall ht M.vf.le M.fh)).mul
    (term_fall ht M.vf.le M.fk)).mul (term_fall ht M.vq.le M.qn)

theorem base_pos {t : ℝ} (ht : t < M.v) : 0 < M.base t :=
  mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (ht.trans M.vi))
    (sub_pos.mpr (ht.trans (M.vf.trans M.fh)))) (sub_pos.mpr (ht.trans (M.vf.trans M.fk))))
    (sub_pos.mpr (ht.trans M.vl))) (sub_pos.mpr (ht.trans (M.vq.trans M.qn)))

variable {M} {R : ℝ[X]} (H : M.Residual R)
include H

theorem form {t : ℝ} (ht : t < M.v) :
    (M.v-t)*M.ratio t*weighted R M.q M.l t = (M.reduced true).eval t / M.base t := by
  have h₁ := sub_pos.mpr (ht.trans M.vi)
  have h₂ := sub_pos.mpr (ht.trans (M.vf.trans M.fh))
  have h₃ := sub_pos.mpr (ht.trans (M.vf.trans M.fk))
  have h₄ := sub_pos.mpr (ht.trans M.vl)
  have h₅ := sub_pos.mpr (ht.trans (M.vq.trans M.qn))
  rw [H.at_row,ratio,base]
  unfold term weighted
  field_simp
  ring

end
end SPR.N9.LastSeven.Face
