import SPR.N9.Seven.Stage

/-!
# An increasing correction for the two extra odd factors
-/

namespace SPR.N9.Seven

noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Bridge112

namespace Stage

variable (B : Stage)

def size (t : ℝ) := (B.z - t) * (B.o - t)

def shape (t : ℝ) := B.P.shape t / B.size t

theorem size_pos {t : ℝ} (ht : t ≤ B.P.w) : 0 < B.size t :=
  mul_pos (sub_pos.mpr (ht.trans_lt B.wz)) (sub_pos.mpr (ht.trans_lt B.wo))

theorem factor {t : ℝ} (ha : B.P.a ≤ t) (hw : t ≤ B.P.w) :
    B.shape B.P.a * (B.P.gain t * B.P.ratio t) ≤ B.shape t := by
  have hp := B.size_pos hw
  have hh : B.size t ≤ B.size B.P.a :=
    mul_le_mul (sub_le_sub_left ha _) (sub_le_sub_left ha _)
      (sub_pos.mpr (hw.trans_lt B.wo)).le (sub_pos.mpr (B.P.aw.trans B.wz)).le
  have hz := mul_pos B.P.shape_a (mul_pos (B.P.gain_pos ha hw) (B.P.ratio_pos hw))
  rw [shape,shape,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left hz.le hp hh).trans
    (div_le_div_of_nonneg_right (B.P.factor ha hw) hp.le)

variable (A : B.Source)
def U := (B.H B.P.w + A.D B.P.w) / (B.P.M B.P.w * (B.o - B.P.w))

include A

theorem shape_a_eq : B.shape B.P.a * (B.P.ρ - B.P.a) = (B.P.c - B.P.a) * (B.P.η - B.P.a) := by
  have hh := A.firstEq
  unfold Positions.E T H Positions.T Positions.H at hh
  rw [shape,Positions.shape,div_div,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (mul_pos (B.P.posB B.P.ap B.P.aw.le) (B.P.posM B.P.aw.le))
      (B.size_pos B.P.aw.le)).ne']
  unfold size
  linear_combination -hh

theorem shape_b_eq : B.shape B.P.b * (B.P.b - B.P.ρ) = (B.P.c - B.P.b) * (B.P.b - B.P.η) := by
  have hh := A.secondEq
  unfold Positions.E T H Positions.T Positions.H at hh
  rw [shape,Positions.shape,div_div,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (mul_pos (B.P.posB B.P.bp B.P.bw.le) (B.P.posM B.P.bw.le))
      (B.size_pos B.P.bw.le)).ne']
  unfold size
  linear_combination hh

theorem shape_w_eq : B.shape B.P.w * (B.P.w - B.P.ρ) = (B.P.w - B.P.c) * B.U A := by
  have hh := A.thirdEq
  unfold Positions.E T Positions.T at hh
  rw [shape,Positions.shape,div_div,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (mul_pos (B.P.posB B.P.wp le_rfl) B.P.Mw) (B.size_pos le_rfl)).ne',U]
  have h := B.P.Mw
  have h₁ := sub_pos.mpr B.wo
  unfold size
  field_simp
  linear_combination hh

theorem Upos : 0 < B.U A := div_pos
  (pos_of_mul_pos_right (A.thirdEq.symm.trans_gt B.P.Ew) B.Tw.le)
  (mul_pos B.P.Mw (sub_pos.mpr B.wo))

end Stage

end
end SPR.N9.Seven

