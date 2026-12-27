import SPR.N9.Bands.Forms

/-!
# Values of the two channels at one marked contact

The actual weak ray selects the two signs, and the nonzero physical
height forces both selected denominator values to be nonzero. Flipping
the corner strictly increases each term of the pairing.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

private theorem value_sign {s : Bool} {x : ℝ} (he : decide (x < 0) = s)
    (hn : x ≠ 0) : Signed (!s) x := by
  subst s
  rcases lt_or_gt_of_ne hn with hh | hh
  · simp [Signed,hh]
  · simpa [Signed,hh.not_gt] using hh

namespace Realization

variable (R : Realization K b d) {i : Fin 10}

/-- Signs on both weak channels in squared frequency. -/
theorem block_sign (hi : d.chart.live i) (odd : Bool) :
    Signed (!(choice odd (d.cell i))) ((block b odd).eval (R.t i)) := by
  have ht := R.inside hi
  have hw := ((R.support.row i).physical_data ht).1
  have hm := R.phase.amplitude_pos hw
  obtain ⟨he,ho⟩ := (R.support.row i).axes ht R.ref
  obtain ⟨hE,hO⟩ := axis_values_of_phase hw (R.phase.value _)
  have hc := (R.support.row i).in_cell R.phase R.ref ht
  rw [R.index hi] at hc
  have off {x y : ℝ} (hx : 0 < x) : decide (x * y < 0) = decide (y < 0) := by
    have hh : x * y < 0 ↔ y < 0 :=
      ⟨fun h ↦ neg_of_mul_neg_right h hx.le,mul_neg_of_pos_of_neg hx⟩
    simp only [hh]
  cases odd
  · change Signed (!(quadrantEvenNegative (d.cell i))) ((evenAxis b).eval (R.t i))
    apply value_sign _ he
    rw [hE,off hm,hc.trig_signs.1]
  · change Signed (!(quadrantOddNegative (d.cell i))) ((X * oddAxis b).eval (R.t i))
    rw [eval_mul,eval_X]
    apply Signed.left _ (R.pos hi)
    apply value_sign _ ho
    rw [hO,off (div_pos hm hw),hc.trig_signs.2]

theorem selected_axis (hi : d.chart.live i) (odd : Bool) :
    axial odd (R.support.row i).den = edge K odd (choice odd (d.cell i)) := by
  rw [R.selected hi,axial_corner]
  cases odd <;> rfl

theorem axis_ne (hi : d.chart.live i) (odd : Bool) :
    (edge K odd (choice odd (d.cell i))).eval (R.t i) ≠ 0 := by
  have ht := R.inside hi
  obtain ⟨he,ho⟩ := (R.support.row i).axes ht R.ref
  have hp := (R.support.row i).height_ne ht
  obtain ⟨hw,_,_,hF,hH⟩ := (R.support.row i).physical_data ht
  rw [← R.selected_axis hi,t]
  cases odd
  · change (evenAxis (R.support.row i).den).eval _ ≠ 0
    rw [hF]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sq_pos_of_pos hw).ne') ho) hp
  · change (oddAxis (R.support.row i).den).eval _ ≠ 0
    rw [hH]
    exact mul_ne_zero he hp

theorem face_zero (hi : d.chart.live i) (odd : Bool) :
    (face K b odd (choice odd (d.cell i)) (choice (!odd) (d.cell i))).eval (R.t i) = 0 := by
  have hh : member K odd (choice odd (d.cell i)) (choice (!odd) (d.cell i)) =
      (R.support.row i).den := by
    rw [R.selected hi]
    cases odd <;> rfl
  rw [t,face_real,hh]
  exact (R.support.row i).pairing (R.inside hi) R.ref

private theorem move (hi : d.chart.live i) (odd : Bool) :
    let u := choice odd (d.cell i)
    (block b odd).eval (R.t i) * (edge K odd u).eval (R.t i) <
      (block b odd).eval (R.t i) * (edge K odd (!u)).eval (R.t i) := by
  have hh := R.ref.edge_lt odd (R.pos hi)
  have hs := R.block_sign hi odd
  dsimp only
  cases hu : choice odd (d.cell i)
  · rw [hu] at hs
    exact mul_lt_mul_of_pos_left hh hs
  · rw [hu] at hs
    exact mul_lt_mul_of_neg_left hh hs

theorem opposite_pos (hi : d.chart.live i) :
    0 < (face K b false (!choice false (d.cell i)) (!choice true (d.cell i))).eval (R.t i) := by
  have hz := R.face_zero hi false
  rw [← hz]
  simp only [face,eval_add,eval_mul,Bool.not_false]
  exact add_lt_add (R.move hi false) (R.move hi true)

end Realization
end SPR.N9

