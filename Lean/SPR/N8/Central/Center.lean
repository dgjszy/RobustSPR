import SPR.N8.Central.Mass

/-!
# Even-product comparison at the middle odd root

Assuming the late distance product is no smaller, the two strict
placements x < k and y < h supply the strict inequality.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

def spread (A : Layout) :=
  (A.d - A.u) * (A.d - A.v) ≤ (A.x - A.d) * (A.y - A.d)

theorem center_bound :
    A.d * A.g A.d * ((A.N - A.d) * (A.n - A.d) * (A.d - A.v) ^ 2 * (A.d - A.u) ^ 2) ≥
      (A.d - A.e) * (A.d - A.p) * (A.d - A.s) * (A.d - A.i) * ((A.h - A.d) * (A.k - A.d))*
        (A.l - A.d) * (A.n - A.d) := by
  have ht := A.center
  rw [A.g_eq A.dp A.dN,evenProduct,← neg_sub A.d A.r,← neg_sub A.d A.s,
    ← neg_sub A.d A.α,← neg_sub A.d A.i,← neg_sub A.d A.v,← neg_sub A.d A.u] at ht
  simp only [neg_mul,mul_neg,neg_neg,neg_sq] at ht
  have he := A.extrema (fun x => A.d-x)
  rw [← he]
  apply le_of_mul_le_mul_left _ A.pos
  refine le_trans ?_ (ht.le.trans_eq ?_)
  · exact le_of_eq (by ring)
  generalize A.d-A.i = t, A.d-A.r = t', A.d-A.s = w, A.d-A.α = w'
  ring

theorem center_lower (hs : spread A.toLayout) :
    A.part A.p A.i < A.d * A.g A.d := by
  have h₁ := sub_pos.mpr A.ud
  have h₂ := sub_pos.mpr A.vd
  have h₃ := sub_pos.mpr A.dN
  have h₄ := sub_pos.mpr (A.dN.trans A.Nn)
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr A.ed)
    (sub_pos.mpr (A.pe.trans_lt A.ed))) (sub_pos.mpr A.sd)) (sub_pos.mpr A.id')
  apply lt_of_mul_lt_mul_right _
    (show 0 ≤ (A.N-A.d)*(A.n-A.d)*(A.d-A.v)^2*(A.d-A.u)^2 by positivity)
  refine lt_of_lt_of_le ?_ A.center_bound
  have hh : (A.d-A.u)*(A.d-A.v) < (A.h-A.d)*(A.k-A.d) := by
    rw [mul_comm (A.h-A.d)]
    exact lt_of_le_of_lt hs
      (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (sub_lt_sub_right A.xk A.d)
        (sub_le_sub_right A.yh.le A.d) (sub_pos.mpr (A.dx.trans A.xy)) (sub_pos.mpr A.dk).le)
  have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (mul_lt_mul_of_pos_left hh hp) (sub_le_sub_right A.Nl A.d) h₃
    (mul_pos hp (mul_pos (sub_pos.mpr A.dh) (sub_pos.mpr A.dk))).le) h₄
  refine lt_of_eq_of_lt ?_ ht
  unfold Layout.part
  field_simp

end Data

end
end SPR.N8.Central
