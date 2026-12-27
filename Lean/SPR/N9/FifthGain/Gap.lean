import SPR.N9.FifthGain.Signal

/-!
# Two exact divided differences

The low quotient has a strictly negative residue at its simple pole.
The high function has positive curvature before its pole. The identities
are proved with all positive denominators visible.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face) {t : ℝ}

def Z (t : ℝ) := (t - r M) * (t - s M) / (t - c M)
def lowResidue := (c M - r M) * (s M - c M)
def highResidue := (h M - l M) * (K M - l M)

theorem low_pos : 0 < lowResidue M :=
  mul_pos (sub_pos.mpr (rc M)) (sub_pos.mpr ((cP M).trans ((Pu M).trans (us M))))

theorem high_pos : 0 < highResidue M :=
  mul_pos (sub_pos.mpr (lh M)) (sub_pos.mpr (lk M))

theorem Z_eval (ht : c M < t) :
    Z M t = t + c M - r M - s M - lowResidue M / (t - c M) := by
  have hd := sub_pos.mpr ht
  rw [Z,lowResidue]
  field_simp
  ring

theorem ψ_eval (ht : t < l M) :
    ψ M t = h M + K M - l M - t + highResidue M / (l M - t) := by
  have hd := sub_pos.mpr ht
  rw [ψ,highResidue]
  field_simp
  ring

theorem G_mul (ht : e M < t) : G M t * (t - e M) = Z M t := by
  rw [G,← div_div,div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
  rfl

theorem G_pos (ht : v M ≤ t) : 0 < G M t :=
  div_pos (mul_pos (sub_pos.mpr ((rc M).trans ((cv M).trans_le ht)))
    (sub_pos.mpr ((sv M).trans_le ht)))
    (mul_pos (sub_pos.mpr ((cv M).trans_le ht)) (sub_pos.mpr ((ev M).trans_le ht)))

theorem ψ_pos (ht : t < l M) : 0 < ψ M t :=
  div_pos (mul_pos (sub_pos.mpr (ht.trans (lh M))) (sub_pos.mpr (ht.trans (lk M))))
    (sub_pos.mpr ht)

def slopeZ := 1 + lowResidue M / ((v M - c M) * (f M - c M))
def slopeψ := highResidue M / ((l M - v M) * (l M - f M)) - 1

theorem slope_gt : 1 < slopeZ M :=
  lt_add_of_pos_right _ (div_pos (low_pos M)
    (mul_pos (sub_pos.mpr (cv M)) (sub_pos.mpr ((cv M).trans (vf M)))))

theorem low_gap :
    G M (f M) * (f M - e M) - G M (v M) * (v M - e M) =
      (f M - v M) * slopeZ M := by
  have hf := (cv M).trans (vf M)
  have hd := sub_pos.mpr hf
  have hv := sub_pos.mpr (cv M)
  rw [G_mul M ((ev M).trans (vf M)),G_mul M (ev M),Z_eval M hf,Z_eval M (cv M),slopeZ]
  field_simp
  ring

theorem high_gap : ψ M (f M) - ψ M (v M) = (f M - v M) * slopeψ M := by
  have hv := (vf M).trans (fl M)
  have hd := sub_pos.mpr hv
  have hf := sub_pos.mpr (fl M)
  rw [ψ_eval M (fl M),ψ_eval M hv,slopeψ]
  field_simp
  ring

end SPR.N9.FifthGain
end
