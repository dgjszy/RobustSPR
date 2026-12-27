import SPR.N9.Rebate.Reflect

/-!
# The endpoint q and the affine shift of reciprocal coordinates
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

def base (t : ℝ) := (L.A - L.a) / (t - L.a)

def atQ : RatioCost.Shift :=
  ⟨L.base L.q,div_pos (sub_pos.mpr L.aA) (sub_pos.mpr L.aq),
    (div_lt_one (sub_pos.mpr L.aq)).mpr (sub_lt_sub_right L.Aq _)⟩

theorem atQ_eq {t : ℝ} (ht : t ≠ L.a) :
    L.atQ.Y (L.base t) = 1 / L.x t := by
  have he : L.atQ.w = (L.q - L.A) / (L.q - L.a) := by
    change 1 - (L.A - L.a) / (L.q - L.a) = _
    have := sub_pos.mpr L.aq
    field_simp
    ring
  rw [RatioCost.Shift.Y,he,one_div,x,inv_div]
  change ((L.A - L.a) / (t - L.a) - (L.A - L.a) / (L.q - L.a)) /
    ((L.q - L.A) / (L.q - L.a)) = (L.q - t) / (L.scale * (t - L.a))
  have := sub_pos.mpr L.aq
  have := sub_pos.mpr L.Aq
  have := sub_pos.mpr L.aA
  have := sub_ne_zero.mpr ht
  unfold scale
  field_simp
  ring

theorem gap_width (g : L.preferred) : L.x L.ξ - L.x L.η < L.x L.B - 1 := by
  let T := L.fan g
  have hb : L.atQ.Z < T.B₀ := T.descending T.aB L.Bq
  have h : 1 / L.atQ.Y (L.base L.ξ) - 1 / L.atQ.Y (L.base L.η) <
      1 / L.atQ.Y (L.base L.B) - 1 :=
    L.atQ.inv hb T.B1' T.cut.X1 (T.XU.trans T.UE) T.inverse_cost
  rwa [L.atQ_eq (L.ab.trans L.bξ).ne',L.atQ_eq (L.aρ.trans L.ρη).ne',
    L.atQ_eq (L.ab.trans L.bB).ne',one_div_one_div,one_div_one_div,one_div_one_div] at h

end
end SPR.N9.Residues.Row
