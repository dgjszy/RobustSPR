import SPR.N9.Delayed.Paid
import SPR.N9.Shift.Origin
import SPR.N9.Shift.Reverse

/-!
# Return to the two unmodified single-end lists
-/
namespace SPR.N9.Delayed
noncomputable section

open Polynomial Bands Ratio Shift
open SPR.N9.Terminal

namespace Chart
variable (C : Chart)

open SecPair PairWidth

def loss := (-C.S C.l)*const C.scale

theorem decline : Down C.loss ∧ val C.loss true < val C.loss false := by
  have h := C.B.finalFactor C.ql
  have k := Down.constant C.scale_pos
  exact ⟨h.mul k,h.strict_mul k (C.B.finalStrict C.l)⟩

theorem restore :
    C.S C.δ * (C.loss*C.head)*C.pack.det =
      const C.leadL * (C.S C.first*C.S C.last) * jet C.B C.prior := by
  calc
    _ = C.full := by
      rw [C.tension,C.determinant,evenW,C.jetX,topF,C.jetF]
      unfold loss head scale
      rw [const_mul,const_mul,const_mul]
      change _ = _*(const (C.focus true)*(C.evenCore*C.S C.δ))*_
      ring
    _ = _ := by rw [C.by_roots]; ring

include C in
/-- No layout with the nine designated pin types exists. -/
theorem impossible : False := by
  exact Reprice.impossible C.pack rfl rfl rfl C.newFee C.forD C.forE
    C.prior_pos C.decline.1 C.decline.2 C.restore

end Chart

open Polynomial Bands Ratio Shift

open SPR.General
def direct (d : Pattern) := d.chart.zero && !d.chart.top && d.marked 1 true &&
  d.twice 2 && d.marked 3 false && d.marked 4 true && d.marked 5 false &&
  d.marked 6 true && d.twice 7

def reciprocal (d : Pattern) := !d.chart.zero && d.chart.top && d.marked 7 false &&
  d.twice 6 && d.marked 5 true && d.marked 4 false && d.marked 3 true &&
  d.marked 2 false && d.twice 1

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
include R

theorem direct_chart (h : direct d) : Nonempty Chart := by
  simp only [direct,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hc⟩,ha⟩,hb⟩,hu⟩,hx⟩,hy⟩,hp⟩ := h
  obtain ⟨f,hf⟩ := Shift.cancel R hz ht
  obtain ⟨z⟩ := R.marked hc
  obtain ⟨⟨a⟩,⟨b⟩⟩ := R.twice ha
  obtain ⟨u⟩ := R.marked hb
  obtain ⟨v⟩ := R.marked hu
  obtain ⟨x⟩ := R.marked hx
  obtain ⟨y⟩ := R.marked hy
  obtain ⟨⟨p⟩,⟨q⟩⟩ := R.twice hp
  exact ⟨⟨_,hf.valid,hf.pin z,hf.pin a,hf.pin b,hf.pin u,hf.pin v,hf.pin x,hf.pin y,
    hf.pin p,hf.pin q⟩⟩

theorem reciprocal_chart (h : reciprocal d) : Nonempty Chart := by
  simp only [reciprocal,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz,ht⟩,hc⟩,ha⟩,hb⟩,hu⟩,hx⟩,hy⟩,hp⟩ := h
  obtain ⟨z⟩ := R.marked hc
  obtain ⟨⟨b⟩,⟨a⟩⟩ := R.twice ha
  obtain ⟨u⟩ := R.marked hb
  obtain ⟨v⟩ := R.marked hu
  obtain ⟨x⟩ := R.marked hx
  obtain ⟨y⟩ := R.marked hy
  obtain ⟨⟨q⟩,⟨p⟩⟩ := R.twice hp
  exact ⟨⟨_,invert_valid R hz ht,
    Shift.reverse hz ht (by decide) (by decide) z,
    Shift.reverse hz ht (by decide) (by decide) a,
    Shift.reverse hz ht (by decide) (by decide) b,
    Shift.reverse hz ht (by decide) (by decide) u,
    Shift.reverse hz ht (by decide) (by decide) v,
    Shift.reverse hz ht (by decide) (by decide) x,
    Shift.reverse hz ht (by decide) (by decide) y,
    Shift.reverse hz ht (by decide) (by decide) p,
    Shift.reverse hz ht (by decide) (by decide) q⟩⟩

end
end SPR.N9.Delayed
