import SPR.N9.Head.First
import SPR.N9.Head.Width
import SPR.N9.Shrink.Bound

/-!
# Conflict at the upper root

All scalar variables use the same unit. The lower bound from the
ordinary width is stronger than the estimate needed for the contradiction.
-/

namespace SPR.N9.Head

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

/-- Either direction of the seven contacts is impossible. -/
theorem Layout.false (L : Layout) : False := by
  obtain ⟨p,h⟩ := L.extract
  have hp := h.product
  rw [L.B_eq] at hp
  have hs := scale (sub_pos.mpr L.ac) (sub_pos.mpr L.bc)
    (sub_lt_sub_left L.αb L.c) (sub_lt_sub_left L.aα L.c)
    (sub_pos.mpr L.cu) (sub_lt_sub_right L.vk L.c)
    (sub_lt_sub_right L.kk₀ L.c) (sub_lt_sub_right L.k₀n L.c)
    L.gap L.small hp
  have hh := hs.trans (show _ < (L.c-L.a)*(L.u-L.b)*(L.k-L.b)*(L.n-L.b) by
    have hb := L.bc
    have ha := L.ac
    have hu := L.bu
    have hk := L.bv.trans L.vk
    rw [show L.c-L.b+(L.u-L.c) = L.u-L.b by ring,
      show L.c-L.b+(L.k-L.c) = L.k-L.b by ring]
    gcongr)
  rw [show L.k₀-L.c+(L.c-L.b) = L.k₀-L.b by ring,
    show L.k₀-L.c-(L.u-L.c) = L.k₀-L.u by ring,
    show L.k₀-L.c-(L.k-L.c) = L.k₀-L.k by ring,
    show L.n-L.c-(L.k₀-L.c) = L.n-L.k₀ by ring] at hh
  exact L.width_floor.not_ge hh.le

end SPR.N9.Head

