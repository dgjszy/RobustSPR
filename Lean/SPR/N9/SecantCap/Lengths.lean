import SPR.N9.PeakChord.Root
import SPR.N9.SecantCap.Window

/-!
# Physical coordinates for the free secant

The height difference is bounded by the true odd root from the fixed
chord and by the separation product from the first contact.
-/

noncomputable section
namespace SPR.N9.SecantCap
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def span := h M - e M
def near := (l M - e M) / span M
def far := (K M - z M) / span M
def share := (c M - r M) / (z M - r M)
def target := (s M - e M) / (z M - e M)
def quota := (z M - P M) / (z M - e M)

theorem sp : 0 < span M := sub_pos.mpr ((RootFee.le' M).trans (lh M))
theorem np : 0 < near M := div_pos (sub_pos.mpr (RootFee.le' M)) (sp M)
theorem fp : 0 < far M := div_pos (sub_pos.mpr (E M).ik) (sp M)
theorem wp : 0 < share M := div_pos (sub_pos.mpr (rc M)) (sub_pos.mpr (RootFee.rz M))
theorem tp : 0 < target M := div_pos (sub_pos.mpr ((eP M).trans (Ps M)))
  (sub_pos.mpr (RootFee.ze M))
theorem tu : target M < 1 :=
  (div_lt_one (sub_pos.mpr (RootFee.ze M))).mpr (sub_lt_sub_right (sz M) _)
theorem qp : 0 < quota M := div_pos (sub_pos.mpr (Pz M)) (sub_pos.mpr (RootFee.ze M))
theorem qu : quota M < 1 :=
  (div_lt_one (sub_pos.mpr (RootFee.ze M))).mpr (sub_lt_sub_left (eP M) _)

theorem height : h M - l M < I M := by
  obtain ⟨p⟩ := Secant.exists_peak M
  have h₁ := mul_pos (sub_pos.mpr (Secant.domain M (Descent.fifthRow M))) (Chord9.joint_pos p)
  have hl : 0 < l M := (RiseData.zp M).trans (zl M)
  have hz := RiseData.zp M
  have h₂ := mul_pos (mul_pos (div_pos hl hz) (div_pos (RiseData.ip M) hz))
    (show 0 < Secant.y M from Secant.pp M _)
  have ht := Chord9.roots p
  have hu : h M / z M < l M / z M + I M / z M := by
    exact lt_of_lt_of_le ((lt_add_of_pos_right _ h₁).trans ht) (sub_le_self _ h₂.le)
  rw [← add_div,div_lt_div_iff_of_pos_right hz] at hu
  linarith only [hu]

theorem twice : h M - l M < 2 * l M := by
  have hl : 0 < l M := (RiseData.zp M).trans (zl M)
  have ht : highResidue M < (l M - a M) * (l M - f M) :=
    lt_of_not_ge (RiseData.no_lift M)
  have hd := mul_le_mul (sub_le_self (l M) M.init)
    (sub_le_self (l M) (M.init.trans (ab M).le |>.trans
      ((bz M).trans ((ig M).trans (gf M))).le)) (sub_pos.mpr (fl M)).le hl.le
  by_contra! hh
  have hu : l M < K M - l M := by linarith only [height M,RiseData.IK M,hh]
  unfold highResidue at ht
  linarith only [ht,hd,mul_lt_mul_of_pos_left hu (sub_pos.mpr (lh M)),
    mul_le_mul_of_nonneg_right hh hl.le,sq_nonneg (l M)]

end SPR.N9.SecantCap
end
