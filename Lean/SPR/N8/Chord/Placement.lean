import SPR.N8.Chord.Layout

/-!
# Root placement for the five-row comparisons

The reversed orientation exchanges the odd endpoints. The five rows
are read in increasing reversed coordinate, with no re-monicization.
-/

namespace SPR.N8.Back

open General View

noncomputable section

variable {K : Box 8} (W : Witness K) {sw : Bool} {t a b x z : Fin W.chart.rows}

/-- Place all roots without a comparison between the weak and actual
second even roots. -/
def placement (R : W.Regular) (h : Pattern W.chart W.left W.right sw t a b x z) :
    Layout := by
  have cells := h.2.2.2.2.2.2
  have ct := cells.1
  have ca := cells.2.1
  have cb := cells.2.2.1
  have cx := cells.2.2.2.1
  have cz := cells.2.2.2.2.1
  have actual := cells.2.2.2.2.2
  have st := actual.1
  have sa := actual.2.1
  have sb := actual.2.2.1
  have sx := actual.2.2.2.1
  have sz := actual.2.2.2.2
  let g := R.root true
  let B := W.band true
  let v := W.atNode true
  have ht := W.band_cmp true t 0
  have ha := W.band_cmp true a 0
  have hb := W.band_cmp true b 1
  have hx := W.band_cmp true x 3
  dsimp only at ht ha hb hx
  rw [ct,st] at ht
  rw [ca,sa] at ha
  rw [cb,sb] at hb
  rw [cx,sx] at hx
  have hz : B 4 false < v z := by
    have hz := W.band_cmp true z 4
    dsimp only at hz
    rw [cz,sz] at hz
    cases sw
    · exact hz.1.mpr (by decide)
    · exact lt_trans (W.band_lt true (by decide : rootIndex 4 false < rootIndex 4 true))
        (hz.1.mpr (by decide))
  refine ⟨sw,v t,v a,v b,v x,v z,g 0,g 1,g 2,g 3,g 4,g 5,g 6,
    B 0 false,B 2 false,B 4 false,B 6 false,B 0 true,B 2 true,B 4 true,B 6 true,
    B 1 false,B 3 false,B 5 false,W.band_pos _ _ _,ht.1.mpr (by decide),
    (R.compare true t 0).2.mpr ?_,(R.compare true a 0).1.mpr ?_,ha.2.mpr (by decide),
    W.band_lt true (by decide),hb.1.mpr (by decide),(R.compare true b 1).2.mpr ?_,
    R.root_mono _ (by decide),R.root_mono _ (by decide),R.le_band _ _ rfl,
    W.band_lt true (by decide),R.band_le _ _ rfl,(R.compare true x 3).1.mpr ?_,
    hx.2.mpr (by decide),W.band_lt true (by decide),R.band_le _ _ rfl,
    W.band_lt true (by decide),R.band_le _ _ rfl,R.root_mono _ (by decide),
    R.le_band _ _ rfl,W.band_lt true (by decide),W.band_lt true (by decide),
    R.band_le _ _ rfl,R.root_mono _ (by decide),hz,?_,?_⟩
  · rw [ct]; decide
  · rw [ca]; decide
  · rw [cb]; decide
  · rw [cx]; decide
  · intro he
    apply (R.compare true z 4).2.mpr
    rw [cz,he]; decide
  · intro he
    have hN := W.band_cmp true z 5
    dsimp only at hN
    rw [cz,sz,he] at hN
    refine ⟨hN.1.mpr (by decide),(R.compare true z 4).1.mpr ?_,
      (R.compare true z 5).2.mpr ?_⟩
    all_goals rw [cz,he]; decide

end
end SPR.N8.Back
