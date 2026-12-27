import SPR.N9.Residues.Prices
import SPR.N9.Residues.Match
import SPR.N9.Residues.Touch

/-!
# Two strict distance tests without comparison roots
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

open Set

/-- Front slope bound with the original width, in the physical coordinate. -/
theorem front :
    L.earlyFee < rate L.a L.η - rate L.a L.b := by
  have hh := erase (L.ok.sheet true false) L.ap L.Pa L.ep.ne' L.second_reduction
  have hj := L.joint_cost (left_mem_Icc.mpr L.ab.le)
  let r := 1 / L.a - L.burden L.a + L.earlyFee
  have hu : Cost L.jointPart L.a r :=
    hj.weaken (by unfold r feeJoint; linarith only [L.joint_front])
  have hv : Cost L.oddPart L.a r :=
    L.odd_cost.weaken (by unfold r feeOdd; linarith only [L.odd_front])
  have hc := ((Cost.ahead L.aρ).mul (Cost.ahead (L.aρ.trans L.ρη))).mul (hu.add hv)
  by_contra! hn
  have ht := L.front_test
  rw [hh.2] at ht
  exact ht.not_ge (hc.slope_nonneg L.ejet L.ep (by unfold r; linarith only [hn]))

theorem dInfo (t : ℝ) (ht : t ∈ Icc L.a L.b) :
    0 < L.denom.eval t ∧ Tilt.Jet L.denom t (1 / t - L.burden t) :=
  ⟨L.dpos (L.ap.trans_le ht.1) ht.2,L.djet (L.ap.trans_le ht.1) ht.2⟩

theorem joint_grows : grows L.a L.b (frac L.jointPart L.denom) := by
  apply grows_of_cost (fun _ h => L.joint_cost h) L.dInfo
  intro t h
  unfold feeJoint
  linarith only [L.joint_pay h.2,
    L.extra h.2 (show L.b < L.i from L.slot_right 2),
    L.extra h.2 (show L.b < L.v from L.slot_right 3),
    L.extra h.2 (show L.b < L.f from L.slot_right 4)]

/-- The only coefficient allowed to fall is the one with two copies of F. -/
theorem steep :
    ∃ t ∈ Icc L.a L.b, L.burden t < L.feeX t + 2 * L.feeF t := by
  by_contra! hn
  have hs : grows L.a L.b (frac L.squarePart L.denom) := by
    apply grows_of_cost (fun _ h => L.square_cost h) L.dInfo
    intro t ht
    exact sub_le_sub_left (hn t ht) _
  have he := erase_third (L.ok.sheet true false) L.ap L.bp L.Pa L.Pb
    (L.dpos L.ap L.ab.le).ne' (L.dpos L.bp le_rfl).ne' L.first_reduction
  have hr : L.ρ ∈ Icc L.a L.b := ⟨L.aρ.le,(L.ρη.trans L.ηb).le⟩
  have ht : L.η ∈ Icc L.a L.b := ⟨(L.aρ.trans L.ρη).le,L.ηb.le⟩
  have hk : frac (left L.ρ * left L.ρ * L.squarePart + left L.ρ * left L.η * L.jointPart)
      L.denom = fun t => paired L.ρ L.ρ (frac L.squarePart L.denom) t +
        paired L.ρ L.η (frac L.jointPart L.denom) t := by
    funext t
    simp only [paired,frac,left,eval_add,eval_mul,eval_sub,eval_C,eval_X,add_div,mul_div_assoc]
  have hh := L.third_test
  rw [he,hk,third_add L.ab hs L.joint_grows] at hh
  exact hh.not_ge (add_nonneg (third_nonneg hr hr hs) (third_nonneg hr ht L.joint_grows))

end Row
end
end SPR.N9.Residues
