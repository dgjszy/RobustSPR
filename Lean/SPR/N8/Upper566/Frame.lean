import SPR.N8.Chord44.Placement
import SPR.N8.Five.Residual
import SPR.N8.Lower44.Actual

/-!
# The forward 011234566 witness and its physical order
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

/-- The fifth position in the chord layout is the selected cell 5 contact.
Use w for the cell 2 contact, v for the cell 3 contact and p,q for cell 6. -/
def Pattern (k : PhaseChart) (i j : ℕ) (t a b w v x m p q : Fin k.rows) :=
  Chord44.Pattern k i j true t a b x m ∧
    cell k i j false w = 2 ∧ source k i j false w = 1 ∧
    cell k i j false v = 3 ∧ source k i j false v = 4 ∧
    cell k i j false p = 6 ∧ source k i j false p = 5 ∧
    cell k i j false q = 6 ∧ source k i j false q = 7

instance (k : PhaseChart) (i j : ℕ) (t a b w v x m p q : Fin k.rows) :
    Decidable (Pattern k i j t a b w v x m p q) := by unfold Pattern; infer_instance

def test (k : PhaseChart) (c : ℕ × ℕ) : Bool :=
  let i := Early.position k
  decide (Pattern k c.1 c.2 (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7) (i 8))

theorem target : test .positive (4,6) = true := by decide +kernel

/-- β and N are the last two lower odd roots, k and n the last two
lower even roots. The inherited z denotes the third upper contact. -/
structure Frame extends toBands : Back.Layout where
  w : ℝ
  v : ℝ
  p : ℝ
  q : ℝ
  ξ : ℝ
  A : ℝ
  B : ℝ
  turn : switched = true
  cw : c < w
  ws : w < s
  wi : w < ξ
  ifr : ξ < f
  is : ξ ≤ s
  iA : i < A
  Av : A < v
  sv : s < v
  vd : v < d
  jp : j < p
  pB : p < B
  Bd : B < δ
  dq : δ < q
  ql : q < l


variable {K : Box 8} {W : Witness K} {t a b w v x m p q : Fin W.chart.rows}
  (R : W.Regular) (H : Pattern W.chart W.left W.right t a b w v x m p q)

/-- All order relations are read before doing any translation. -/
def place : Frame := by
  let f := W.atNode false
  let B := W.band false
  let L := Chord44.placement W R H.1
  have hw := W.band_cmp false w 1
  have hv := W.band_cmp false v 3
  have hp := W.band_cmp false p 5
  have hq := W.band_cmp false q 6
  have cw := H.2.1
  have sw := H.2.2.1
  have cv := H.2.2.2.1
  have sv := H.2.2.2.2.1
  have cp := H.2.2.2.2.2.1
  have sp := H.2.2.2.2.2.2.1
  have cq := H.2.2.2.2.2.2.2.1
  have sq := H.2.2.2.2.2.2.2.2
  rw [cw, sw] at hw
  rw [cv, sv] at hv
  rw [cp, sp] at hp
  rw [cq, sq] at hq
  refine ⟨L, f w, f v, f p, f q, B 1 true, B 3 true, B 5 true, rfl,
    (R.compare false w 1).1.mpr ?_, (R.compare false w 2).2.mpr ?_,
    hw.2.mpr (by decide), W.band_lt false (by decide), R.band_le _ _ rfl,
    W.band_lt false (by decide), hv.1.mpr (by decide),
    (R.compare false v 2).1.mpr ?_, (R.compare false v 3).2.mpr ?_,
    (R.compare false p 5).1.mpr ?_, hp.2.mpr (by decide), W.band_lt false (by decide),
    hq.1.mpr (by decide), (R.compare false q 6).2.mpr ?_⟩
  all_goals first | rw [cw]; decide | rw [cv]; decide | rw [cp]; decide | rw [cq]; decide

end
end SPR.N8.Upper566
