import SPR.N8.Bridge112.Width
import SPR.N8.Bridge112.Physical

/-!
# The two upper even readings force the first strict width bound
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

open General General.RadiusBound View Lower44

variable {K : Box 8} {W : Witness K} {e : Bool}
    {t a b u v x y m p : Fin W.chart.rows}
    (R : W.Regular) (h : Pattern W.chart W.left W.right e t a b u v x y m p)
    (N : Normal W false (place R h.2))

theorem raw_low (z : ℝ) :
    -(E K false false).eval z = (E K false false).leadingCoeff * (pos R h N).low z := by
  let L := pos R h N
  rw [value W]
  change -(_ * quartic L.α L.i L.k L.n z) = _ * L.low z
  unfold Positions.low quartic
  ring

theorem price : 1 < (data R h N).price := by
  let L := pos R h N
  have hm := (W.even_width false).mono L.ap.le L.ab.le
  have ha : 0 < (E K false true).eval L.a := by
    have hh := W.actual_even false a
    obtain ⟨_,_,_,_,_,_,_,ca,_,_,_,_,sa,_⟩ := h.1
    rw [ca,sa] at hh
    exact hh
  have hb : (E K false true).eval L.b < 0 := by
    have hh := W.actual_even false b
    obtain ⟨_,_,_,_,_,_,_,_,cb,_,_,_,_,sb,_⟩ := h.1
    rw [cb,sb] at hh
    exact hh
  have hl := ((W.even_four false false).top (E_zero W.stable _ _)
    (W.band_pos _ _ _)).1
  apply L.first_ratio
  apply lt_of_mul_lt_mul_left _ hl.le
  rw [← raw_low R h N L.a,← raw_low R h N L.b]
  rw [← even_gap,eval_sub,eval_sub] at hm
  linarith only [ha,hb,hm]

/-- Chord separation, the lower width price and the joint odd estimate. -/
theorem bounds :
    let P := data R h N
    P.a + P.b < P.r + P.s ∧ 1 < P.price ∧
      P.gain P.b * ((P.w - P.b) / (P.w - P.a)) < (P.c - P.b) / (P.c - P.a) ∧
      (P.w - P.η) * (P.c - P.a) * P.gain P.w / ((P.w - P.c) * (P.w - P.a)) < P.alpha :=
  ⟨Chord44.separation R h.1,price R h N,early R h N⟩

end
end SPR.N8.Bridge112
