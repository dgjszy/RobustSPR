import SPR.N8.Chord44.Pair

/-!
# Root placement for the five-row comparisons

The five rows are read in the direct orientation.
-/

namespace SPR.N8.Chord44

open General View



/-- Same lower corner at the last two contacts, or a change to the upper even end. -/
def Pattern (k : PhaseChart) (p q : ℕ) (changeEnd : Bool) (t a b x z : Fin k.rows) :=
  k.offset = 0 ∧ k.dropTop = 0 ∧ t < a ∧ a < b ∧ b < x ∧ x < z ∧
  cell k p q false t = 0 ∧ cell k p q false a = 1 ∧ cell k p q false b = 1 ∧
  cell k p q false x = 4 ∧ cell k p q false z = (if changeEnd then 5 else 4) ∧
  source k p q false t = 1 ∧ source k p q false a = 0 ∧ source k p q false b = 2 ∧
  source k p q false x = 3 ∧ source k p q false z = (if changeEnd then 6 else 5)

instance (k : PhaseChart) (p q : ℕ) (c : Bool) (t a b x z : Fin k.rows) :
    Decidable (Pattern k p q c t a b x z) := by unfold Pattern; infer_instance

noncomputable section

variable {K : Box 8} (W : Witness K) {sw : Bool} {t a b x z : Fin W.chart.rows}

/-- Place all roots without a comparison between the weak and actual
second even roots. -/
def placement (R : W.Regular) (h : Pattern W.chart W.left W.right sw t a b x z) :
    Back.Layout := by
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
  let g := R.root false
  let B := W.band false
  let v := W.atNode false
  have ht := W.band_cmp false t 0
  have ha := W.band_cmp false a 0
  have hb := W.band_cmp false b 1
  have hx := W.band_cmp false x 3
  dsimp only at ht ha hb hx
  rw [ct,st] at ht
  rw [ca,sa] at ha
  rw [cb,sb] at hb
  rw [cx,sx] at hx
  have hz : B 4 false < v z := by
    have hz := W.band_cmp false z 4
    dsimp only at hz
    rw [cz,sz] at hz
    cases sw
    · exact hz.1.mpr (by decide)
    · exact lt_trans (W.band_lt false (by decide : rootIndex 4 false < rootIndex 4 true))
        (hz.1.mpr (by decide))
  refine ⟨sw,v t,v a,v b,v x,v z,g 0,g 1,g 2,g 3,g 4,g 5,g 6,
    B 0 false,B 2 false,B 4 false,B 6 false,B 0 true,B 2 true,B 4 true,B 6 true,
    B 1 false,B 3 false,B 5 false,W.band_pos _ _ _,ht.1.mpr (by decide),
    (R.compare false t 0).2.mpr ?_,(R.compare false a 0).1.mpr ?_,ha.2.mpr (by decide),
    W.band_lt false (by decide),hb.1.mpr (by decide),(R.compare false b 1).2.mpr ?_,
    R.root_mono _ (by decide),R.root_mono _ (by decide),R.le_band _ _ rfl,
    W.band_lt false (by decide),R.band_le _ _ rfl,(R.compare false x 3).1.mpr ?_,
    hx.2.mpr (by decide),W.band_lt false (by decide),R.band_le _ _ rfl,
    W.band_lt false (by decide),R.band_le _ _ rfl,R.root_mono _ (by decide),
    R.le_band _ _ rfl,W.band_lt false (by decide),W.band_lt false (by decide),
    R.band_le _ _ rfl,R.root_mono _ (by decide),hz,?_,?_⟩
  · rw [ct]; decide
  · rw [ca]; decide
  · rw [cb]; decide
  · rw [cx]; decide
  · intro he
    apply (R.compare false z 4).2.mpr
    rw [cz,he]; decide
  · intro he
    have hN := W.band_cmp false z 5
    dsimp only at hN
    rw [cz,sz,he] at hN
    refine ⟨hN.1.mpr (by decide),(R.compare false z 4).1.mpr ?_,
      (R.compare false z 5).2.mpr ?_⟩
    all_goals rw [cz,he]; decide

end
end SPR.N8.Chord44
