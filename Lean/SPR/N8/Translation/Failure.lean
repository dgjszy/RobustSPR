import SPR.N8.Translation.Moments
import SPR.N8.Translation.StrictTest

/-!
# Direct failure after any strictly positive translation below the first root

This is an implication from a positive-first interior witness. All its
frequencies remain positive, and the translated box has no strict solution.
No choice of a continuous path of witnesses is made.
-/

namespace SPR.N8.PhaseChart.Realizes

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
  {T : FiniteContactWitness K (numeratorPoly D.weak)} {B : ReferencePhase (numeratorPoly D.weak)}
  {p q : ℕ} (h : PhaseChart.Realizes T B .positive p q)

include hs hf h

/-- The first positive-height row has crossed at least the first source band. -/
theorem firstEven_lt_node (i : Fin 9) : firstEven hs < T.node i := by
  let j : Fin PhaseChart.positive.rows := ⟨0, by decide⟩
  have ht : 0 < PhaseChart.positive.source p q j := by
    rw [PhaseChart.source, if_pos (show PhaseChart.positive.up j = true by decide)]
    exact Nat.succ_pos _
  have hfirst := (h.band_order hs hf D j 0).1.mpr ht
  exact (lt_of_le_of_lt (firstEven_le_band hs hf _ _) hfirst).trans_le
    (h.node_mono.monotone (Fin.zero_le i))

omit hf in
private theorem weak_constant : 0 < (evenAxis (numeratorPoly D.weak)).eval 0 := by
  have ⟨hz, _⟩ := h.regular
  have hweak := (weakReference_properties hs D).2.2.2.1
  have ha := parityCorner_mem K false false
  have hh := pairing_nonneg (hs _ ha) (hweak _ ha) 0
  rw [pairing_axes, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul, add_zero,
    evenAxis_parityCorner] at hh
  have hn : (evenAxis (numeratorPoly D.weak)).eval 0 ≠ 0 := by
    simpa [← coeff_zero_eq_eval_zero, coeff_evenAxis] using hz
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hh (evenEnd_at_zero_pos hs _)) hn.symm

/-- On all actual chosen corners the translated test would have positive
pairings. The original positive masses give a strictly negative sum. -/
theorem shift_fails {c : ℝ} (hc : 0 < c) (hl : c < firstEven hs) :
    ¬ (Shift.box K c 1 hc.le zero_le_one).HasSPR := by
  rintro ⟨b, hd, hstrict⟩
  let J := Shift.box K c 1 hc.le zero_le_one
  have hj : J.Stable := Shift.stable hc.le zero_le_one hs hf hl le_rfl
  have ha := parityCorner_mem J false false
  have hodd := Shift.strict_odd_pos ha.1 ha.2.1 (hj _ ha) hd (hstrict _ ha) hc.le
  let V := taylor (-c) (oddAxis b)
  let P := evenAxis (numeratorPoly D.weak) * V
  have hv : V.natDegree ≤ 3 := by
    dsimp only [V]
    rw [natDegree_taylor]
    exact oddAxis_degree_le hd.le
  have hp : P.natDegree ≤ 8 := by
    have he : (evenAxis (numeratorPoly D.weak)).natDegree ≤ 4 :=
      evenAxis_degree_le (natDegree_numeratorPoly_le _)
    exact (natDegree_mul_le.trans (Nat.add_le_add he hv)).trans (by decide)
  have hp0 : 0 < P.eval 0 := by
    dsimp only [P, V]
    rw [eval_mul, taylor_eval, zero_add]
    exact mul_pos (h.weak_constant hs D) hodd
  have hcost := h.scalar_pos hs hf D hp hp0
  have hrow (i : Fin 9) :
      c * (T.height i * P.eval (T.node i)) <
        Segment.pairing (T.denominator i) (Shift.pull c b) (T.frequency i) := by
    obtain ⟨_, _, hcorner, _, hO⟩ := T.corner_axes hs hf D (h.all_mem i)
    have aux (e o : Bool) (ha' : T.denominator i = parityCorner K e o) :
        0 < Segment.pairing (T.denominator i) (Shift.pull c b) (T.frequency i) -
          c * ((oddAxis (T.denominator i)).eval (T.node i) * V.eval (T.node i)) := by
      have hm := parityCorner_mem J e o
      have hh := (Segment.frequencySPR_iff_pairing_pos (hj _ hm)).mp (hstrict _ hm)
        (Real.sqrt (T.node i - c))
      rw [ha']
      exact (Shift.pull_pairing K hc.le e o b (T.frequency i)
        (hl.trans (h.firstEven_lt_node hs hf D i))) ▸ hh
    have hh := aux _ _ hcorner
    change (oddAxis (T.denominator i)).eval (T.node i) =
      (evenAxis (numeratorPoly D.weak)).eval (T.node i) * T.height i at hO
    rw [hO] at hh
    dsimp only [P]
    rw [eval_mul]
    linarith only [hh]
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ ↦ mul_lt_mul_of_pos_left (hrow i) (h.physical_pos i).2)
  rw [h.physical_moment _ (Shift.pull_degree hd.le c)] at hh
  apply (mul_pos hc hcost).not_ge
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun i _ ↦ mul_left_comm _ _ _)).trans_le hh.le

end
end SPR.N8.PhaseChart.Realizes
