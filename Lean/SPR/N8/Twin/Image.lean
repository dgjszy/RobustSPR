import SPR.N8.Twin.Rescale

/-!
# Putting the measured lengths into the domain of the comparison
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

namespace Budget

variable (B : Budget)

theorem small : 8 * (B.T / (B.K + B.T)) * B.scale < 1 := by
  have hd := B.dp
  have hf := B.fp
  unfold scale
  field_simp
  exact B.span

theorem area' :
    B.scale * (B.T / (B.K + B.T) + B.U / B.T * (B.V / (B.K + B.T))) < 1 := by
  have hd := B.dp
  have hf := B.fp
  have ht := B.tp
  unfold scale
  field_simp
  linarith only [B.area]

theorem size_eq : B.T / (B.K + B.T) = B.X ^ 2 / (1 + B.U / B.T) := by
  rw [B.sq]
  have ht := B.tp
  have hd := B.dp
  have hu := B.ip
  rw [show 1+B.U/B.T = (B.U+B.T)/B.T by field_simp; ring]
  field_simp

/-- The point of the closed cover, using the measured value of W. -/
def image : Region where
  x := B.X
  s := B.scale
  u := B.U/B.T
  v := B.V/(B.K+B.T)
  w := B.W/(B.A+B.T)
  e := B.E/(B.A+B.T)
  q := B.T/(B.K+B.T)
  p := B.U/(B.K+B.T)
  xp := B.xp
  xl := by
    have h : B.X^2 < 1 := by rw [B.sq,div_lt_one B.dp]; linarith only [B.uv,B.vk]
    nlinarith only [h,sq_nonneg (B.X-1)]
  sp := B.sp
  sl := (div_lt_one B.fp).mpr B.narrow
  up := div_pos B.up B.tp
  ul := B.size
  qp := div_pos B.tp B.dp
  pp := div_pos B.up B.dp
  pv := div_lt_div_of_pos_right B.uv B.dp
  vl := by rw [B.second,div_lt_one B.dp]; linarith only [B.vk]
  eq := B.size_eq
  ep := by have := B.tp; field_simp
  small := B.small
  area := B.area'
  wide := B.room'
  limit := B.bound
  en := div_nonneg B.ep B.fp.le
  first := B.first
  deeper := by
    intro he
    have ht := (div_pos_iff_of_pos_right B.fp).mp he
    refine ⟨B.refined,?_,B.next ht⟩
    rw [B.height_eq]
    have := B.fp
    field_simp
    linarith only [(B.extra ht).1]

end Budget

end
end SPR.N8.Twin
