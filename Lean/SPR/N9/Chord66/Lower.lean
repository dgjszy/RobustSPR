import SPR.N9.Chord66.Quotient

/-!
# A lower bound retaining the true early ratio
-/
namespace SPR.N9.Chord66
noncomputable section

open Polynomial Quartet
variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)

def radius (I : Plot L) := -I.b L.v / (I.W-L.v)

def correction (I : Plot L) :=
  L.V L.v * (1/(L.l-L.v)) * (1 + (L.u-I.β)/(2*(L.l-L.v)))

theorem radius_pos : 0 < radius I :=
  div_pos (neg_pos.mpr I.bv) (sub_pos.mpr (L.vp.trans I.pW))

theorem width_v : L.W.eval L.v = I.a L.v * L.V L.v := by
  rw [I.difference,Plot.A,Plot.B,show L.U L.v = 0 by simp [Frame.U],mul_zero,sub_zero]

private theorem combine {b d V x y z C r k : ℝ}
    (hd : 0 < d) (hv : 0 < V)
    (he : (b*d)^2*z = x^2*y + b*d*V*C)
    (hr : -x = r*d)
    (h : x*y*k < b*C) : r*(r-V*k)*y < b^2*z := by
  rw [show x = -(r*d) by linarith only [hr]] at he h
  apply lt_of_mul_lt_mul_left _ (pow_pos hd 2).le
  linarith only [he,mul_lt_mul_of_pos_left h (mul_pos hd hv)]

theorem lower (K : Remainder P) {q : ℝ[X]}
    (hq : ∀ t, L.Q.eval t = L.U t ^ 2 * q.eval t) :
    radius I * (radius I - correction I) * I.Y L.v < (L.v-I.β)^2 * q.eval L.v := by
  obtain ⟨R⟩ := P.roots
  have h := loss R K
  have h₀ := divide K hq
  rw [width_v (I := I),Plot.a] at h₀
  have hd := sub_pos.mpr (L.vp.trans I.pW)
  unfold correction
  rw [mul_assoc (L.V L.v)]
  apply combine hd (L.leftV L.vx) h₀ (div_mul_cancel₀ _ hd.ne').symm
  unfold top at h
  linarith only [h]

end
end SPR.N9.Chord66
