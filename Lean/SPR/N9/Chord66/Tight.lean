import SPR.N9.Chord66.Refine

/-!
# A sharper lower bound that also keeps the remote pole
-/
namespace SPR.N9.Chord66
noncomputable section

open Polynomial Quartet
variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)

def reduced :=
  L.V L.v * epsilon R * (1+(L.u-I.β)/(R.b-L.u))

theorem eps_pos : 0 < epsilon R := by
  have hh := R.apply_chord.toll
  unfold epsilon
  linarith only [hh,R.chord.cost]

theorem tight (K : Remainder P) {q : ℝ[X]}
    (hq : ∀ t, L.Q.eval t = L.U t ^ 2 * q.eval t) :
    radius I * (radius I - reduced R) * I.Y L.v ≤ (L.v-I.β)^2 * q.eval L.v := by
  have h := refined R K
  have h₀ := divide K hq
  rw [width_v (I := I),Plot.a] at h₀
  have hd := sub_pos.mpr (L.vp.trans I.pW)
  have he : I.b L.v = -(radius I*(I.W-L.v)) := by
    rw [radius,div_mul_cancel₀ _ hd.ne',neg_neg]
  unfold top at h
  rw [he] at h₀ h
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  unfold reduced
  linarith only [h₀,mul_le_mul_of_nonneg_left h (mul_pos hd (L.leftV L.vx)).le]

end
end SPR.N9.Chord66
