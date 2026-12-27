import SPR.N5.FixedFourth.Source
import SPR.N5.FixedFourth.Interior

/-!
# Applying the transformed rectangle to each actual member

The shear is performed on values only. No virtual endpoint is assumed
to represent a polynomial in the original box.
-/

namespace SPR.N5.FixedFourth

open Polynomial General General.WideBoxes General.RadiusBound Proper

noncomputable section

variable {K : RawBox 5} (S : Cuts K) (fixed : K.lower 4 = K.upper 4)

theorem even_inside {a : ℝ[X]} (ha : K.Contains a) {u : ℝ} (hu : 0 < u) :
    let t := u / S.l
    let A := (source S fixed).band
    let e := (evenAxis a).eval u / (K.lower 4 * S.l^2)
    A.F t < e ∧ e < A.E t := by
  have h₁ := S.hl
  have h₂ := S.hr
  have h₃ := K.positive 4
  have hm := mul_pos h₃ (sq_pos_of_pos h₁)
  have hl : (source S fixed).band.F (u / S.l) * (K.lower 4 * S.l^2) =
      el K u - u / S.r * el K S.r := by
    simp only [Band.F, Ends.band, source, el, edge]
    field_simp
    ring
  have hh : (source S fixed).band.E (u / S.l) * (K.lower 4 * S.l^2) =
      eu K u - u / S.l * eu K S.l := by
    simp only [Band.E, Ends.band, source, eu, edge, ← fixed]
    field_simp
    ring
  dsimp only
  rw [lt_div_iff₀ hm, div_lt_iff₀ hm, hl, hh]
  exact ⟨(sub_lt_self _ (mul_pos (div_pos hu h₂) S.el_pos)).trans_le
    (even_range ha hu.le).1, (even_range ha hu.le).2.trans_lt
      (by linarith only [mul_neg_of_pos_of_neg (div_pos hu h₁) S.eu_neg])⟩

private theorem upper (A : Ends) (t : ℝ) :
    A.band.V t + A.band.J * A.band.F t = (1 + A.J) * ((t - A.c) * (t - A.z)) := by
  simp only [Band.V, Band.F, Ends.band]
  linear_combination (t - A.z) * A.line

theorem odd_inside {a : ℝ[X]} (ha : K.Contains a) {u : ℝ} (hu : 0 < u) :
    let t := u / S.l
    let A := (source S fixed).band
    let o := (1 + A.J) * (oddAxis a).eval u / (K.upper 5 * S.l^2)
    A.O t < o ∧ o < A.V t + A.J * A.F t := by
  let A := source S fixed
  have h₁ := S.hl
  have h₂ := S.hr
  have h₃ := K.positive 5
  have h₄ := upper_pos K 5
  have hm := mul_pos h₄ (sq_pos_of_pos h₁)
  have hj : 0 < 1 + A.J := add_pos_of_pos_of_nonneg zero_lt_one A.gain
  have hb : A.b = (1 + A.J) / (K.upper 5 / K.lower 5) := rfl
  have hl : A.band.O (u / S.l) * (K.upper 5 * S.l^2) =
      (1 + A.J) * (jl K u - u / S.l * jl K S.l) := by
    simp only [Band.O, Ends.band, hb, jl, edge]
    rw [show A.q = K.lower 1 / (K.lower 5 * S.l^2) from rfl]
    field_simp
    ring
  have hh : (A.band.V (u / S.l) + A.band.J * A.band.F (u / S.l)) * (K.upper 5 * S.l^2) =
      (1 + A.J) * (ju K u - u / S.r * ju K S.r) := by
    rw [upper, show A.c = K.upper 1 / (K.upper 5 * S.l * S.r) from rfl,
      show A.z = S.r / S.l from rfl]
    unfold ju edge
    field_simp
    ring
  dsimp only
  rw [lt_div_iff₀ hm, div_lt_iff₀ hm, hl, hh]
  exact ⟨mul_lt_mul_of_pos_left ((sub_lt_self _ (mul_pos (div_pos hu h₁) S.jl_pos)).trans_le
    (odd_range ha hu.le).1) hj, mul_lt_mul_of_pos_left ((odd_range ha hu.le).2.trans_lt
      (by linarith only [mul_neg_of_pos_of_neg (div_pos hu h₂) S.ju_neg])) hj⟩

end
end SPR.N5.FixedFourth
