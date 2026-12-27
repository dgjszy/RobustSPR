import SPR.N8.Twin.Mass

/-!
# One width scale for all of the right anchors

In the measured units W multiplies the gap c−b. The product with
both late roots is retained separately for the moving centre.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

def W := ((P.c-P.a)+(P.c-P.b))*((P.u-P.c)*(P.v-P.c))/((P.c-P.b)*(P.h-P.c))

theorem total :
    P.W * (P.c - P.b) * (P.h - P.c) =
      ((P.c - P.a) + (P.c - P.b)) * ((P.u - P.c) * (P.v - P.c)) := by
  rw [W,mul_assoc,div_mul_cancel₀ _ (mul_pos (sub_pos.mpr P.bc) (sub_pos.mpr P.ch)).ne']

theorem spent :
    (P.c - P.α) * (P.g - P.c) * (P.l - P.c) * (P.δ - P.c) < P.W * (P.c - P.b) * P.B.val P.c := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr P.ch.le)
  have hh := P.mass
  rw [← P.total] at hh
  generalize P.c-P.α = a, P.g-P.c = g, P.h-P.c = h, P.l-P.c = l, P.δ-P.c = d,
    P.W = w, P.B.val P.c = t, P.c-P.b = b at hh ⊢
  linarith only [hh]

theorem wp : 0 < P.W :=
  div_pos (mul_pos (add_pos (sub_pos.mpr P.ac) (sub_pos.mpr P.bc))
    (mul_pos (sub_pos.mpr P.cu) (sub_pos.mpr P.cv)))
    (mul_pos (sub_pos.mpr P.bc) (sub_pos.mpr P.ch))

theorem width :
    (P.c - P.α) * (P.l - P.c) < P.W * (P.c - P.b) ∧
      (P.c - P.α) * (P.δ - P.c) < P.W * (P.c - P.b) := by
  have ha := sub_pos.mpr P.αc
  have hg := sub_pos.mpr P.cg
  have hj := sub_pos.mpr P.cj
  have hl := sub_pos.mpr P.cl
  have hd := sub_pos.mpr P.cδ
  have ht := P.spent.trans (mul_lt_mul_of_pos_left P.Bc (mul_pos P.wp (sub_pos.mpr P.bc)))
  have hp := mul_pos hg hj
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [ht,mul_le_mul_of_nonneg_left (sub_le_sub_right P.jδ P.c)
      (mul_pos (mul_pos ha hg) hl).le]
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [ht,mul_le_mul_of_nonneg_left (sub_le_sub_right P.jl.le P.c)
      (mul_pos (mul_pos ha hg) hd).le]

theorem WL : P.l - P.c < P.W := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr P.bc.le)
  linarith only [P.width.1,mul_pos (sub_pos.mpr P.αb) (sub_pos.mpr P.cl)]

theorem WJ : P.j - P.c < P.W := by linarith only [P.WL,P.jl]
theorem WN : P.n - P.c < P.W := by linarith only [P.WL,P.nl]
theorem WK : P.k - P.c < P.W := by linarith only [P.WN,P.kn]

theorem retained :
    (P.g - P.c) * (P.j - P.c) * (P.n - P.c) < P.W * P.B.val P.c := by
  have ht := mul_le_mul (sub_le_sub_right P.jl.le P.c) (sub_le_sub_right P.nδ.le P.c)
    (sub_nonneg.mpr P.cn.le) (sub_nonneg.mpr P.cl.le)
  have hu := mul_le_mul (show P.c-P.b ≤ P.c-P.α by linarith only [P.αb]) ht
    (mul_nonneg (sub_nonneg.mpr P.cj.le) (sub_nonneg.mpr P.cn.le)) (sub_nonneg.mpr P.αc.le)
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr P.bc.le)
  have hv := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr P.cg.le)
  have hh := P.spent
  generalize P.c-P.α = a, P.g-P.c = g, P.j-P.c = j, P.l-P.c = l, P.δ-P.c = d,
    P.n-P.c = n, P.W = w, P.B.val P.c = t, P.c-P.b = b at hh hv ⊢
  linarith only [hh,hv]

end Data

end
end SPR.N8.Twin
