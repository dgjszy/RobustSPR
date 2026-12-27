import SPR.N8.Reverse567.Layout
import SPR.N8.Five.Pattern
import SPR.N8.Orientation.Adjacent
import SPR.N8.Lower44.Actual

/-!
# All nine oriented labels of the last negative word
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

/-- A test on the chart and cuts alone. -/
def Pattern (k : PhaseChart) (i j : ℕ) (z a b u v x y p q : Fin k.rows) : Prop :=
  k.offset = 0 ∧ k.dropTop = 0 ∧
  cell k i j true z = 0 ∧ cell k i j true a = 1 ∧ cell k i j true b = 2 ∧
  cell k i j true u = 3 ∧ cell k i j true v = 3 ∧ cell k i j true x = 4 ∧
  cell k i j true y = 5 ∧ cell k i j true p = 6 ∧ cell k i j true q = 6 ∧
  source k i j true z = 1 ∧ source k i j true a = 0 ∧ source k i j true b = 3 ∧
  source k i j true u = 2 ∧ source k i j true v = 4 ∧ source k i j true x = 3 ∧
  source k i j true y = 6 ∧ source k i j true p = 5 ∧ source k i j true q = 7

instance (k : PhaseChart) (i j : ℕ) (z a b u v x y p q : Fin k.rows) :
    Decidable (Pattern k i j z a b u v x y p q) := by
  unfold Pattern
  infer_instance

def test (k : PhaseChart) (c : ℕ × ℕ) :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7) (i 8))

theorem negative : test .negative (3,7) = true := by decide +kernel

variable {K : Box 8} {W : Witness K}
  {z a b u v x y p q : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right z a b u v x y p q)

/-- Locate every contact relative to the correct selected true endpoints. -/
def place : Layout := by
  let f := W.atNode true
  let g := R.root true
  let B := W.band true
  have cz := h.2.2.1
  have ca := h.2.2.2.1
  have cb := h.2.2.2.2.1
  have cu := h.2.2.2.2.2.1
  have cv := h.2.2.2.2.2.2.1
  have cx := h.2.2.2.2.2.2.2.1
  have cy := h.2.2.2.2.2.2.2.2.1
  have cp := h.2.2.2.2.2.2.2.2.2.1
  have cq := h.2.2.2.2.2.2.2.2.2.2.1
  have sz := h.2.2.2.2.2.2.2.2.2.2.2.1
  have sa := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have su := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sv := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sx := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sy := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sq := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hz := W.band_cmp true z 0
  dsimp only at hz
  rw [cz,sz] at hz
  have ha := W.band_cmp true a 0
  dsimp only at ha
  rw [ca,sa] at ha
  have hb := W.band_cmp true b 2
  dsimp only at hb
  rw [cb,sb] at hb
  have hu := W.band_cmp true u 2
  dsimp only at hu
  rw [cu,su] at hu
  have hv := W.band_cmp true v 3
  dsimp only at hv
  rw [cv,sv] at hv
  have hx := W.band_cmp true x 3
  dsimp only at hx
  rw [cx,sx] at hx
  have hy := W.band_cmp true y 5
  dsimp only at hy
  rw [cy,sy] at hy
  have hp := W.band_cmp true p 5
  dsimp only at hp
  rw [cp,sp] at hp
  have hq := W.band_cmp true q 6
  dsimp only at hq
  rw [cq,sq] at hq
  exact ⟨B 0 false,f z,g 0,f a,B 0 true,B 1 false,B 1 true,B 2 true,f b,g 2,
    f u,B 2 false,B 3 true,f v,g 3,f x,B 3 false,B 4 false,B 4 true,B 5 false,f y,
    g 5,f p,B 5 true,B 6 true,f q,g 6,g 1,g 4,B 6 false,
    W.band_pos _ _ _,
    hz.1.mpr (by decide),
    (R.compare true z 0).2.mpr (by rw [cz]; decide),
    (R.compare true a 0).1.mpr (by rw [ca]; decide),
    ha.2.mpr (by decide),
    W.band_lt true (by decide),
    W.band_lt true (by decide),
    W.band_lt true (by decide),
    hb.1.mpr (by decide),
    (R.compare true b 2).2.mpr (by rw [cb]; decide),
    (R.compare true u 2).1.mpr (by rw [cu]; decide),
    hu.2.mpr (by decide),
    W.band_lt true (by decide),
    hv.1.mpr (by decide),
    (R.compare true v 3).2.mpr (by rw [cv]; decide),
    (R.compare true x 3).1.mpr (by rw [cx]; decide),
    hx.2.mpr (by decide),
    W.band_lt true (by decide),
    W.band_lt true (by decide),
    W.band_lt true (by decide),
    hy.1.mpr (by decide),
    (R.compare true y 5).2.mpr (by rw [cy]; decide),
    (R.compare true p 5).1.mpr (by rw [cp]; decide),
    hp.2.mpr (by decide),
    W.band_lt true (by decide),
    hq.1.mpr (by decide),
    (R.compare true q 6).2.mpr (by rw [cq]; decide),
    R.band_le _ _ rfl,
    R.le_band _ _ rfl,
    R.band_le _ _ rfl,
    R.le_band _ _ rfl,
    W.band_lt true (by decide)⟩

end
end SPR.N8.Reverse567
