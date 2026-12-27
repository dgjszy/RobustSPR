import SPR.N8.Origin.Physical
import SPR.N8.Reflection.Exclusion

/-!
# The last zero-end configuration is impossible

Read the second, third, sixth, seventh and eighth positive rows.
They supply the five low and high zeros, the signs at four positions
and all the strict inequalities needed in the direct head argument.
-/

namespace SPR.N8

open SPR.General View

namespace Origin

/-- Five contacts on the same upper odd endpoint. -/
def Pattern (k : PhaseChart) (l r : ℕ) (b c f g h : Fin k.rows) : Prop :=
  k.offset = 1 ∧ k.dropTop = 0 ∧ b < c ∧ f < g ∧
  cell k l r false b = 3 ∧ cell k l r false c = 3 ∧
  cell k l r false f = 6 ∧ cell k l r false g = 6 ∧ cell k l r false h = 7 ∧
  source k l r false b = 2 ∧ source k l r false c = 4 ∧
  source k l r false f = 5 ∧ source k l r false g = 7 ∧ source k l r false h = 6

instance (k : PhaseChart) (l r : ℕ) (b c f g h : Fin k.rows) :
    Decidable (Pattern k l r b c f g h) := by unfold Pattern; infer_instance

/-- Retain the cut pair if it does not give the five-row pattern. -/
def keep (k : PhaseChart) (p : ℕ × ℕ) : Bool :=
  let i := Early.position k
  !decide (Pattern k p.1 p.2 (i 1) (i 2) (i 5) (i 6) (i 7))

/-- Final finite lists after the zero endpoint. -/
def finite (k : PhaseChart) := (Reflection.finite k).filter (keep k)

set_option maxHeartbeats 6000000 in
-- Recompute all five cut catalogues, including strict paths and all physical tests.
/-- There are no surviving origin or two-end cases. -/
theorem counts :
    [ (finite .positive).length, (finite .negative).length, (finite .infinity).length,
      (finite .origin).length, (finite .both).length ] = [22,22,2,0,0] := by decide +kernel

end Origin

namespace Witness

variable {K : Box 8} (W : Witness K)

/-- No direct chart has this five-row configuration. -/
theorem no_origin_pattern (b c f g h : Fin W.chart.rows) :
    ¬ Origin.Pattern W.chart W.left W.right b c f g h := by
  rintro ⟨lo,hi,hbc,hfg,cb,cc,cf,cg,ch,sb,sc,sf,sg,sh⟩
  have R : W.OneEnd false := ⟨lo,hi⟩
  let x := W.atNode false
  have hm := W.atNode_mono false
  have layout : R.Layout (x b) (x c) (x f) (x g) (x h) := by
    refine ⟨(R.compare b 1).1.mpr ?_,hm hbc,(R.compare c 2).2.mpr ?_,
      (R.compare f 4).1.mpr ?_,hm hfg,(R.compare g 5).2.mpr ?_,
      (R.compare h 5).1.mpr ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [cb]; decide
    · rw [cc]; decide
    · rw [cf]; decide
    · rw [cg]; decide
    · rw [ch]; decide
    · have w := W.band_cmp false b 3
      dsimp only at w
      rw [cb,sb] at w
      exact w.2.mpr (by decide)
    · have w := W.band_cmp false c 3
      dsimp only at w
      rw [cc,sc] at w
      exact w.1.mpr (by decide)
    · have w := W.band_cmp false f 5
      dsimp only at w
      rw [cf,sf] at w
      exact w.2.mpr (by decide)
    · have w := W.band_cmp false g 5
      dsimp only at w
      rw [cg,sg] at w
      exact w.1.mpr (by decide)
    · have w := W.band_cmp false c 2
      dsimp only at w
      rw [cc,sc] at w
      exact (W.band_lt false (show rootIndex 2 true < rootIndex 2 false by decide)).trans
        (w.1.mpr (by decide))
    · have w := W.band_cmp false c 4
      dsimp only at w
      rw [cc,sc] at w
      exact (w.2.mpr (by decide)).trans (W.band_lt false (by decide))
    · have w := W.band_cmp false f 4
      dsimp only at w
      rw [cf,sf] at w
      exact w.1.mpr (by decide)
    · have w := W.band_cmp false g 6
      dsimp only at w
      rw [cg,sg] at w
      exact w.1.mpr (by decide)
  apply R.no_layout b layout
  · have w := W.actual_even false c
    rw [cc,sc] at w
    exact w
  · have w := W.actual_even false h
    rw [ch,sh] at w
    exact w
  · have w := W.actual_even false f
    rw [cf,sf] at w
    exact w
  · have w := W.actual_even false g
    rw [cg,sg] at w
    exact w
  · have w := W.atNode_zero false b
    dsimp only at w
    rw [cb] at w
    exact R.sheet_zero false (W.atNode_pos _ _) w
  · have w := W.atNode_zero false c
    dsimp only at w
    rw [cc] at w
    exact R.sheet_zero false (W.atNode_pos _ _) w
  · have w := W.atNode_zero false f
    dsimp only at w
    rw [cf] at w
    exact R.sheet_zero true (W.atNode_pos _ _) w
  · have w := W.atNode_zero false g
    dsimp only at w
    rw [cg] at w
    exact R.sheet_zero true (W.atNode_pos _ _) w
  · have w := W.atNode_zero false h
    dsimp only at w
    rw [ch] at w
    exact R.sheet_zero false (W.atNode_pos _ _) w

theorem mem_origin : W.cuts ∈ Origin.finite W.chart := by
  refine List.mem_filter.mpr ⟨W.mem_reflection,?_⟩
  simp only [Origin.keep,Bool.not_eq_true']
  exact decide_eq_false (W.no_origin_pattern _ _ _ _ _)

/-- A failing witness can never have a weak zero at the origin. -/
theorem offset_zero : W.chart.offset = 0 := by
  have h := W.mem_origin
  have hg := Origin.counts
  simp only [List.cons.injEq,and_true] at hg
  have ho := List.length_eq_zero_iff.mp hg.2.2.2.1
  have hb := List.length_eq_zero_iff.mp hg.2.2.2.2
  cases he : W.chart <;> first
    | rfl
    | rw [he,ho] at h; contradiction
    | rw [he,hb] at h; contradiction

end Witness
end SPR.N8
