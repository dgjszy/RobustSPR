import SPR.N9.Windows.Forward
import SPR.N9.Windows.Reverse
import SPR.N9.Windows.Model
import SPR.N9.Tangent.Close
import SPR.N8.Infinity.Exclusion

/-!
# All nonic double-end cases are impossible

The two middle layouts feed the degree-four version of the same
real-variable theorem. The cut calculation then shows that no
physical realization has both endpoints present.
-/

namespace SPR.N9.Windows

open Polynomial SPR.General SPR.General.Loss Bands

theorem empty {D : Data} {L : SPR.N8.Infinity.Layout} (h : D.Valid) (f : D.Fits L) :
    False := by
  obtain ⟨P⟩ := Data.physical f h
  obtain ⟨M⟩ := P.model
  exact SPR.N8.Infinity.Tests.empty M

def direct : Exclusion where
  test d := d.chart.zero && d.chart.top && d.marked 1 true && d.twice 2 &&
    d.marked 3 false && d.marked 4 true && d.twice 5
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,ha⟩,hx⟩,hu⟩,hv⟩,hm⟩ := h
    obtain ⟨f,hf⟩ := axes R hz ht
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨⟨x⟩,⟨y⟩⟩ := R.twice hx
    obtain ⟨u⟩ := R.marked hu
    obtain ⟨v⟩ := R.marked hv
    obtain ⟨⟨m⟩,⟨n⟩⟩ := R.twice hm
    obtain ⟨_,H⟩ := forward hf a x y u v m n
    exact empty hf.valid H

def reverse : Exclusion where
  test d := d.chart.zero && d.chart.top && d.twice 3 && d.marked 4 false &&
    d.marked 5 true && d.twice 6 && d.marked 7 false
  reject := by
    intro K b d R h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,ht⟩,hm⟩,hv⟩,hu⟩,hx⟩,ha⟩ := h
    obtain ⟨f,hf⟩ := axes R hz ht
    obtain ⟨a⟩ := R.marked ha
    obtain ⟨⟨y⟩,⟨x⟩⟩ := R.twice hx
    obtain ⟨u⟩ := R.marked hu
    obtain ⟨v⟩ := R.marked hv
    obtain ⟨⟨n⟩,⟨m⟩⟩ := R.twice hm
    obtain ⟨_,H⟩ := backward hf n m v u y x a
    exact empty (reverse_valid hf) H

def exclusion : Exclusion := Tangent.exclusion.merge (direct.merge reverse)

set_option maxHeartbeats 5000000 in
-- Both tests run over the same list of admissible cut triples.
theorem count : exclusion.remaining.length = 125 ∧
    exclusion.remaining.all (fun d ↦ !(d.chart.zero && d.chart.top)) = true := by
  decide +kernel

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

theorem no_both (R : Realization K b d) (hz : b.coeff 0 = 0) (ht : b.coeff 9 = 0) :
    False := by
  have hh := List.all_eq_true.mp count.2 d (exclusion.mem R)
  simp [R.missing_zero.mpr hz,R.missing_top.mpr ht] at hh

/-- A nontrivial weak solution missing both endpoints suffices for
strict synthesis on this same box. No coefficient width is assumed positive. -/
theorem strict (hs : K.Stable) (hn : b ≠ 0) (hd : b.natDegree ≤ 9)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    (hz : b.coeff 0 = 0) (ht : b.coeff 9 = 0) : K.HasSPR := by
  by_contra hf
  obtain ⟨_,⟨R⟩⟩ := (same_box_iff hs hn hd hw).mp hf
  exact no_both R hz ht

end SPR.N9.Windows
