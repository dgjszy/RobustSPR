import SPR.N9.Span.Payment
import SPR.N9.Shrink.Bound

/-!
# A single homogeneous contradiction for the shifted head
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

private theorem scale {A B P U V K H N : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hp : B < P) (hp' : P < A)
    (hu : 0 < U) (hv : V < K) (hh : K < H) (hn : H < N)
    (hk : A - P + U < K) (hm : U * V < B * A)
    (hr : P * H * N < (1 + 4 * (B / A)) * A * U * V) :
    (A+3*(H+B))*(H-U)*(H-K)*(N-H) < A*(B+U)*(B+K)*N := by
  have hm' : U/A*(V/A) < B/A := by field_simp; linarith only [hm]
  have hk' : 1-P/A+U/A < K/A := by field_simp; linarith only [hk]
  have hr' : P/A*(H/A)*(N/A) < (1+4*(B/A))*(U/A)*(V/A) := by
    field_simp at hr ⊢
    linarith only [hr]
  have he := Shrink.bound (div_pos hb ha) (div_lt_div_of_pos_right hp ha)
    ((div_lt_one ha).mpr hp') (div_pos hu ha) (div_lt_div_of_pos_right hv ha)
    (div_lt_div_of_pos_right hh ha) (div_lt_div_of_pos_right hn ha) hk' hm' hr'
  field_simp at he
  linarith only [he]


theorem large :
    (1+4*(L.B))*(L.c-L.a)*(L.u-L.c)*(L.v-L.c) ≤
    (L.c-L.α)*(L.x-L.c)*(L.n-L.c) := by
  by_contra! he
  rw [L.B_eq] at he
  have hs := scale (sub_pos.mpr L.ac) (sub_pos.mpr L.bc)
    (sub_lt_sub_left L.αb L.c) (sub_lt_sub_left L.aα L.c) (sub_pos.mpr L.cu)
    (sub_lt_sub_right L.vk L.c) (sub_lt_sub_right L.kx L.c)
    (sub_lt_sub_right L.xn L.c) L.gap L.small he
  rw [add_comm (L.c-L.b) (L.u-L.c),add_comm (L.c-L.b) (L.k-L.c)] at hs
  simp only [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hs
  exact L.width_floor.not_ge (hs.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left L.bc L.n)
    (mul_pos (mul_pos (sub_pos.mpr L.ac) (sub_pos.mpr L.bu))
      (sub_pos.mpr (L.bv.trans L.vk))))).le

end
end SPR.N9.Span.Layout

