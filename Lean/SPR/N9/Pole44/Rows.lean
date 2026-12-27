import SPR.N8.Bridge112.Reciprocal
import SPR.N8.Scale44.Transport

/-!
# Three upper-even readings allowing a simple pole at the origin
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Bridge112

/-- Only the product of frequency squared and the odd width has to increase.
The derivative is taken at the actual fourth positive node. -/
structure Rows extends Positions where
  D : ℝ → ℝ
  e : ℝ
  diff : HasDerivAt D e w
  ep : 0 ≤ D w + w * e
  firstEq : toPositions.E a = toPositions.T a * toPositions.H a
  secondEq : toPositions.E b = toPositions.T b * toPositions.H b
  thirdEq : toPositions.E w = toPositions.T w * (toPositions.H w + D w)
  nonneg : ∀ t, 0 < t → 0 ≤ toPositions.E t - toPositions.T t * (toPositions.H t + D t)

namespace Rows
variable (P : Rows)

theorem shape_a_eq : P.shape P.a * (P.ρ - P.a) = (P.c - P.a) * (P.η - P.a) := by
  have hh := P.firstEq
  unfold Positions.E Positions.T Positions.H at hh
  rw [Positions.shape,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (P.posB P.ap P.aw.le) (P.posM P.aw.le)).ne']
  linear_combination -hh

theorem shape_b_eq : P.shape P.b * (P.b - P.ρ) = (P.c - P.b) * (P.b - P.η) := by
  have hh := P.secondEq
  unfold Positions.E Positions.T Positions.H at hh
  rw [Positions.shape,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (P.posB P.bp P.bw.le) (P.posM P.bw.le)).ne']
  linear_combination hh

def U := (P.H P.w + P.D P.w) / P.M P.w

theorem shape_w_eq : P.shape P.w * (P.w - P.ρ) = (P.w - P.c) * P.U := by
  have hh := P.thirdEq
  unfold Positions.E Positions.T at hh
  rw [Positions.shape,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (P.posB P.wp le_rfl) P.Mw).ne',U]
  have h := P.Mw
  field_simp
  linear_combination hh

theorem Upos : 0 < P.U := by
  unfold U
  have h := P.thirdEq.symm.trans_gt P.Ew
  exact div_pos (pos_of_mul_pos_right h P.Tw.le) P.Mw

theorem shape_a_gt : P.c - P.a < P.shape P.a := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr P.ar).le
  rw [P.shape_a_eq]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right P.re _) (sub_pos.mpr (P.ab.trans P.bc))

theorem shape_b_lt : P.shape P.b < P.c - P.b := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (P.re.trans P.eb)).le
  rw [P.shape_b_eq]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left P.re _) (sub_pos.mpr P.bc)

theorem ratio_lt : (P.w - P.b) / (P.w - P.a) < P.ratio P.b := by
  rw [Positions.ratio,div_lt_div_iff₀ (sub_pos.mpr P.aw) (sub_pos.mpr (P.aw.trans P.wf))]
  linarith only [mul_pos (sub_pos.mpr P.ab) (sub_pos.mpr P.wf)]

private theorem product {a b c d : ℝ} (h : a < b) (k : c < d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c < b * d :=
  (mul_le_mul_of_nonneg_right h.le hc).trans_lt (mul_lt_mul_of_pos_left k (ha.trans_lt h))

/-- Two readings of the same upper even root. -/
theorem chord :
    P.gain P.b * ((P.w - P.b) / (P.w - P.a)) < (P.c - P.b) / (P.c - P.a) := by
  rw [lt_div_iff₀ (sub_pos.mpr (P.ab.trans P.bc)),mul_comm _ (P.c-P.a)]
  refine lt_trans ?_ ((P.factor P.ab.le P.bw.le).trans_lt P.shape_b_lt)
  exact product P.shape_a_gt
    (mul_lt_mul_of_pos_left P.ratio_lt (P.gain_pos P.ab.le P.bw.le))
    (sub_pos.mpr (P.ab.trans P.bc)).le
    (mul_pos (P.gain_pos P.ab.le P.bw.le)
      (div_pos (sub_pos.mpr P.bw) (sub_pos.mpr P.aw))).le

/-- Reading at w with the very same second upper root. -/
theorem toll :
    (P.w - P.η) * (P.c - P.a) * P.gain P.w / ((P.w - P.c) * (P.w - P.a)) <
    P.U * (1 / (P.f - P.w) + 1 / (P.w - P.a)) := by
  have ha := sub_pos.mpr P.aw
  have hf := sub_pos.mpr P.wf
  have hc := sub_pos.mpr P.cw
  have he := sub_pos.mpr P.ew
  have hg := P.gain_pos P.aw.le le_rfl
  have hd := sub_pos.mpr (P.aw.trans P.wf)
  have h : (P.w-P.η)*((P.c-P.a)*(P.gain P.w*P.ratio P.w)) < (P.w-P.c)*P.U := by
    rw [← P.shape_w_eq,mul_comm (P.shape _)]
    exact product (sub_lt_sub_left P.re _)
      ((mul_lt_mul_of_pos_right P.shape_a_gt
        (mul_pos hg (P.ratio_pos le_rfl))).trans_le (P.factor P.aw.le le_rfl))
      he.le (mul_pos (sub_pos.mpr (P.ab.trans P.bc)) (mul_pos hg (P.ratio_pos le_rfl))).le
  unfold Positions.ratio at h
  field_simp at h ⊢
  linarith only [h]

end Rows
end
end SPR.N9.Pole44
