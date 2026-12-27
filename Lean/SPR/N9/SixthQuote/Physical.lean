import SPR.N9.SixthQuote.Quadratic
import SPR.N9.HarmonicGap.Physical

/-!
# Feeding the late harmonic gap into the sixth contact

The two families both have the unmoved interpolation. Only the
single family uses a third lower contact to remove h-x.
-/
namespace SPR.N9
noncomputable section
open SPR.N8 SixthQuote

namespace Twelve.Frame
variable {D : Frame}

/-- Conditions on the same frame and fifth observation. -/
structure Paid (F : D.Fifth) : Prop where
  sixth : D.rateX * (D.d - D.τ) < D.funds * (D.x - D.d)
  together : (D.x - F.v) * F.rateV + (F.v - D.τ) * D.rateX < (D.x - F.v) * D.funds
  cut : D.mass ≤ F.headFloor →
    Demand F.excess F.foot (F.v - D.i) (D.h - D.x) F.start

theorem Live.paid (h : D.Live) (F : D.Fifth) (b : F.Budget) : Paid F :=
  ⟨h.true_sixth,F.joint_charge b h,F.quadratic b h⟩

end Twelve.Frame

theorem FreePin.Layout.sixth_paid (M : FreePin.Layout) {L : Twin.Pair}
    (h : (M.moved L).Live) : Twelve.Frame.Paid (M.realFifth L) :=
  h.paid (M.realFifth L) (Room115.odd_free M L).first_budget

namespace Pole44.Chart
variable (C : Chart)

theorem sixth_paid (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live) :
    Twelve.Frame.Paid (C.realFifth hs L) :=
  h.paid (C.realFifth hs L) (Room115.odd_single C hs L).first_budget

def savedGap (b : ℝ) :=
  let A := (C.h - C.c) * (C.l - C.x)
  let B := (C.h - C.τ) * (C.l - C.γ)
  A * b / (A + B)

theorem gap_floor (hs : C.row = 6) (L : Twin.Pair) :
    C.savedGap (C.capture hs L).pairGap < C.h - C.x := by
  have he : C.k + (C.capture hs L).pairGap < C.γ := (C.single_matches hs L).split.2
  have ha := mul_pos (sub_pos.mpr (C.cd.trans C.dh)) (sub_pos.mpr (C.xh.trans C.hl))
  have hb := mul_pos (sub_pos.mpr C.τh) (sub_pos.mpr (C.γj.trans C.jl))
  unfold savedGap
  rw [div_lt_iff₀ (add_pos ha hb)]
  linarith only [C.harmonic_gap hs, mul_lt_mul_of_pos_left
    ((add_lt_add_left (C.xβ.trans C.βk) (C.capture hs L).pairGap).trans he) ha]

theorem gap_demand (hs : C.row = 6) {L : Twin.Pair} (h : (C.capture hs L).Live)
    (hk : (C.capture hs L).mass ≤ (C.realFifth hs L).headFloor) :
    let F := C.realFifth hs L
    Demand F.excess F.foot (C.v - C.i) (C.savedGap (C.capture hs L).pairGap) F.start := by
  let F := C.realFifth hs L
  exact ((C.sixth_paid hs h).cut hk).weaken
    (mul_nonneg (sub_nonneg.mpr hk) (sub_pos.mpr (C.capture hs L).τi).le)
    F.foot_pos (sub_pos.mpr (C.iu.trans C.uv)) (C.gap_floor hs L).le

end Pole44.Chart
end
end SPR.N9
