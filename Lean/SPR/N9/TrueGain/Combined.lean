import SPR.N9.TrueGain.Physical
import SPR.N9.TrueGain.Eliminate
import SPR.N9.TerminalGap.Physical

/-!
# A lower bound on the last gap using the two actual upper readings

The same quantity must pass a three-fraction test obtained from the
penultimate derivative. It involves neither of the two late locations.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial TrueGain Terminal.Frame

variable (M : Layout)

def mandatory := need M.levy (-M.forced (M.D.w 7)) (M.D.w 7 - M.D.w 5)

theorem levy_pos : 0 < M.levy := by
  have hd := M.ok.mono 3 5 (by decide) (by decide) (by decide)
  have ha := M.order_ab.trans (M.high.right 3 (by decide) (by decide))
  have a := sub_pos.mpr (ha.trans hd)
  have b := sub_pos.mpr (ha.trans (hd.trans
    (M.ok.mono 5 7 (by decide) (by decide) (by decide))))
  have c := sub_pos.mpr hd
  have d := sub_pos.mpr (M.ok.mono 3 7 (by decide) (by decide) (by decide))
  have e := sub_pos.mpr (M.six.right 7 (by decide) (by decide))
  have f := sub_pos.mpr (M.six.left 5 (by decide) (by decide))
  have g := M.true_price.1
  unfold levy TrueGain.amount
  positivity

theorem mandatory_lt : M.mandatory < 1 / (M.seven.t - M.D.w 7) := by
  have h := M.true_price.2
  apply TrueGain.cost (sub_pos.mpr (M.seven.left 7 (by decide) (by decide)))
    (sub_pos.mpr (M.ok.mono 5 7 (by decide) (by decide) (by decide))) M.levy_pos
  rwa [sub_add_sub_cancel]

theorem last_required {R : ℝ}
    (h : R ^ 2 < (M.seven.t - M.D.w 7) * (M.sevenH.t - M.D.w 7)) :
    R ^ 2 * M.mandatory < M.sevenH.t - M.D.w 7 :=
  required (sub_pos.mpr (M.seven.left 7 (by decide) (by decide))) M.mandatory_lt h

theorem fraction_test :
    1 < TrueGain.test M.mandatory (M.D.w 7 - M.six.t) (M.D.w 7 - M.low.t)
      (M.D.w 7 - M.D.w 4) := by
  obtain ⟨L,H⟩ := M.obtain_tail
  have hp := M.seven.left 7 (by decide) (by decide)
  have hf := M.gaps.floor_at_a hp (M.width_positive.slope_nonneg M.seven.pos) (H.at_pin M.seven)
  have hv := div_pos (mul_pos (sub_pos.mpr M.order_pq) H.positive) H.posP
  have he := (lt_add_of_pos_right _ hv).trans H.first_cap
  apply pass (sub_pos.mpr hp) M.mandatory_lt (le_max_left _ _)
    (sub_pos.mpr (M.six.right 7 (by decide) (by decide)))
    (sub_pos.mpr (M.low.right 7 (by decide) (by decide)))
    (sub_pos.mpr (M.ok.mono 4 7 (by decide) (by decide) (by decide)))
  rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_add_sub_cancel]
  exact hf.trans he

end
end SPR.N9.FreePin.Layout
