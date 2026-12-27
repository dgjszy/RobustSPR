import SPR.N9.FifthSpan.Span
import SPR.N9.FifthSpan.Paid
import SPR.N9.LinePrice.Joint

/-!
# One common upper bound for the three lower tests

Two of the tests come from the upper-spectrum prices at r and s.
The third needs the true even width and both measured upper rates.
-/
namespace SPR.N9.FifthSpan
noncomputable section

variable {A B T M J L : ℝ}

theorem leg (ha : 0 < A) (ht : 0 < T) (hm : T < M) (hj : 0 < J)
    (hp : A * M < B * (M - T)) (hb : J * M < L) :
    J * B * T < (B - A) * L := by
  have hu := ht.trans hm
  have hh : A < B := lt_of_mul_lt_mul_right
    ((mul_lt_mul_of_pos_left (sub_lt_self M ht) ha).trans hp) (sub_pos.mpr hm).le
  apply lt_trans _ (mul_lt_mul_of_pos_left hb (sub_pos.mpr hh))
  linarith only [mul_lt_mul_of_pos_left hp hj]

end
end SPR.N9.FifthSpan

namespace SPR.N9.Twelve.Frame
noncomputable section

def frontPrice (D : Frame) (t : ℝ) := 2 * ((D.a - t) * (D.b - t))

/-- Only the early configuration and the chosen lower costs occur here. -/
structure ThreeBounds (D : Frame) (K J : ℝ) : Prop where
  gain : 0 < D.shortGain
  even : J * D.shortProduct < (K - J) * (D.fifthMax - D.τ) * D.shortGain
  early : J * D.frontPrice D.r * (D.r - D.τ) <
    (D.frontPrice D.r - (D.a - D.τ) * (D.b - D.τ)) * (K * (D.fifthMax - D.τ))
  late : J * D.frontPrice D.s * (D.s - D.τ) <
    (D.frontPrice D.s - (D.a - D.τ) * (D.b - D.τ)) * (K * (D.fifthMax - D.τ))

end
end SPR.N9.Twelve.Frame

namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 FifthSpan
variable (C : Chart)

theorem three_bounds (hs : C.row = 6) {L : Twin.Pair} (hv : (C.capture hs L).Live)
    {K Q J : ℝ} (hk : 0 < K) (hq : 0 < Q) (hu₁ : K ≤ (C.realFifth hs L).headFloor)
    (hu₂ : Q ≤ (C.realFifth hs L).sideFloor)
    (hj : 0 < J) (ht : permits K Q (C.capture hs L).mass J) :
    (C.capture hs L).ThreeBounds K J := by
  let D := C.capture hs L
  let F := C.realFifth hs L
  obtain ⟨hu,he⟩ := C.early_rates hs hv
  have hm := C.single_matches hs L
  have hg := C.span_bound hs hv hq hu₁ hu₂ hj.le ht
  have hx := D.short_gain he hu
  have hr : J * (C.m - C.τ) < K * (D.fifthMax - C.τ) :=
    ((mul_lt_mul_of_pos_left (sub_lt_sub_right (C.mγ hs) _) hj).trans hg).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hu _) hk)
  have hp : 0 < (C.a - C.τ) * (C.b - C.τ) :=
    mul_pos (sub_pos.mpr D.τa) (sub_pos.mpr D.τb)
  obtain ⟨h₁,h₂⟩ := C.two_prices hs
  rw [← mul_assoc 2,show C.m - C.r = C.m - C.τ - (C.r - C.τ) by ring] at h₁
  rw [← mul_assoc 2,show C.m - C.s = C.m - C.τ - (C.s - C.τ) by ring] at h₂
  have hh := C.sd.trans (C.dx.trans (C.xy.trans (C.yh.trans C.hm)))
  have ha := C.ra.trans (C.ab.trans (C.bc.trans (C.cd.trans (C.dx.trans (C.xy.trans
    (C.yh.trans C.hm))))))
  exact ⟨(hm.at_fifth F).1.trans hx,F.advance_bill hm he hu hj hg,
    leg hp (sub_pos.mpr C.τr) (sub_lt_sub_right ha _) hj h₁ hr,
    leg hp (sub_pos.mpr C.τs) (sub_lt_sub_right hh _) hj h₂ hr⟩

end
end SPR.N9.Pole44.Chart
