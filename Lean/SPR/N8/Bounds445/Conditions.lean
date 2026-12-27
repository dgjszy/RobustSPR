import SPR.N8.Bounds445.Orders
import SPR.N8.Limits445.Ratio

/-!
# Real constraints supplied by an actual reading of the branch
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445


open Window445 Lower445 Hermite445

/-- Product at either of the two early roots. -/
def shrink (P : Profile) (x : ℝ) :=
  (x + (1-x)*P.G.t) * (x + (1-x)*P.G.J)

/-- The source data used in the transfer, with one and the same profile
for the five sampling positions, both prices, and the terminal comparison. -/
structure Conditions (P : Profile) : Prop where
  threshold : 1/1000 < P.G.i
  enclosure : P.χ ≤ 200
  mass : P.V ≤ 25
  first : ε * P.lam₀ ≤ 1
  cut_i : ε * P.lam₀ * (2-shrink P P.G.i) ≤ shrink P P.G.i
  cut_w : ε * P.r * (2-shrink P P.G.w) ≤ shrink P P.G.w
  limit : (P.G.z+ε*P.r)*Chord445.span P.G ≤ 1
  lower : (P.G.a*P.G.b*P.G.Δ)^2 * P.σ ≤ P.V
  price : P.σ * P.G.a * (1-P.G.w+ε*P.r) * (1-P.κ)^2 ≤
    (P.G.a+P.G.z*P.κ)^2*(1+P.χ)*(P.Q.f (-P.G.a)*P.V)*((1-P.M)*(1-P.n))
  trace : Nonempty (Terminal445.Trace P)
  touch : P.Touch
  sample : ∀ X : Window445.Sample P, X.Valid

theorem shrink_range (P : Profile) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 ≤ shrink P x ∧ shrink P x ≤ 1 := by
  have hu : 0 < 1-x := sub_pos.mpr hx'
  have ht := P.G.tpos
  have hj := P.G.Jpos
  exact ⟨mul_nonneg (by positivity) (by positivity),
    mul_le_one₀ (Limits445.mix_lt hx' (P.G.tj.trans P.G.J1)).le (by positivity)
      (Limits445.mix_lt hx' P.G.J1).le⟩

/-- In both cuts the coefficient of the actual shift is positive.
Only the first cut needs normalization by the distance 1-i. -/
theorem from_origin {B : Reading} (H : Origin B count) (A : Physical.Valid B) (L : End B) :
    Conditions B.profile := by
  have he : ε * B.profile.lam₀ * (1-B.G.i) ≤ B.ρ := by
    rw [mul_assoc,show B.profile.lam₀ * (1-B.G.i) = B.profile.r from Fits.lam B.profile]
    exact near H
  refine ⟨Limits445.threshold H A L, Limits445.enclosure H A L, Limits445.boundV H L,
    ?_, ?_, ?_, Chord445.limit H, Physical.normalized B A, Chord445.price H L,
    ⟨L.trace⟩, B.touch, Window445.Sample.apply_origin H⟩
  · exact le_of_mul_le_mul_right (by rw [one_mul]; exact he.trans (Limits445.small_ρ H).le)
      (sub_pos.mpr B.G.i1)
  · have hh : B.shrink B.G.i ≤ 1 := (Limits445.shrink_lt B).le
    have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ 2-B.shrink B.G.i by linarith)
    change ε * B.profile.lam₀ * (2-B.shrink B.G.i) ≤ B.shrink B.G.i
    apply le_of_mul_le_mul_right _ (sub_pos.mpr B.G.i1)
    linarith only [ht,Reading.cut_i H]
  · have hh : 0 ≤ B.shrink B.G.w ∧ B.shrink B.G.w ≤ 1 :=
      shrink_range B.profile B.G.wp B.G.w1
    have ht := mul_le_mul_of_nonneg_right (near H)
      (show 0 ≤ 2-B.shrink B.G.w by linarith [hh.2])
    change ε * B.profile.r * (2-B.shrink B.G.w) ≤ B.shrink B.G.w
    linarith only [ht, Reading.cut_w H, mul_nonneg B.G.wp.le hh.1]

end
end SPR.N8.Bounds445
