import SPR.N8.Raw12.Far
import SPR.N8.Head12.Frame

/-!
# Translation to the first contact with common length i minus η
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)
def normZ (t : ℝ) := (t - B.z) / B.unitᵢ
def normE (t : ℝ) := (t - B.η) / B.unitᵢ

/-- The price, the ratio of even products and the first three readings
are all measured on the same limiting box. -/
def head : Head12.Frame where
  q := B.normZ B.a
  r := B.normZ B.r
  d := B.normZ B.η
  ρ := B.normZ B.ρ
  π := B.normZ B.π
  b := B.normZ B.b
  c := B.normZ B.c
  s := B.normZ B.s
  e := B.normE B.ξ
  Y := B.normE B.Y
  k := B.normE B.k
  h := B.normE B.h
  n := B.normE B.n
  p := B.price B.η
  R₀ := B.far B.z
  Rq := B.far B.a
  Rb := B.far B.b

end Frame

theorem Frame.head_t (B : Frame) : B.head.t = B.normZ B.ξ := by
  simp [Head12.Frame.t, Frame.head, Frame.normE, Frame.normZ, ← add_div]

theorem Frame.head_late (B : Frame) (x : ℝ) :
    B.normE x + B.normZ B.η = B.normZ x := by
  rw [Frame.normE, Frame.normZ, Frame.normZ, ← add_div, sub_add_sub_cancel]

namespace Valid

variable {B : Frame} (H : Valid B)
include H

theorem normE_i : B.normE B.i = 1 := div_self H.unitᵢ_pos.ne'

theorem head_i : B.head.i = B.normZ B.i := by
  change 1 + B.normZ B.η = _
  rw [← H.normE_i, B.head_late]

theorem normZ_lt {u t : ℝ} (h : u < t) : B.normZ u < B.normZ t :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) H.unitᵢ_pos

theorem normE_lt {u t : ℝ} (h : u < t) : B.normE u < B.normE t :=
  div_lt_div_of_pos_right (sub_lt_sub_right h _) H.unitᵢ_pos

theorem head_order (h : Second B) : Head12.Order B.head := by
  refine ⟨div_pos (sub_pos.mpr H.zr) H.unitᵢ_pos, H.normZ_lt H.ra, H.normZ_lt H.ar,
    H.normZ_lt H.re, div_pos H.shift_pos H.unitᵢ_pos, B.head_t.trans_lt (H.normZ_lt H.xp),
    H.normZ_lt h.pb, H.normZ_lt H.bs, (H.normZ_lt H.si).trans_eq H.head_i.symm,
    H.normZ_lt H.rc, H.normZ_lt H.cp, ?_, ?_, H.normE_lt H.kY, H.normE_lt H.kh,
    H.normE_lt H.hn, H.normE_lt (H.Yg.trans H.gn), H.far_pos H.zi, H.far_pos H.ai, H.far_pos H.bi⟩
  · rw [H.head_i]
    simp only [Frame.head, Frame.normZ, ← add_div]
    exact div_lt_div_of_pos_right (by linarith only [H.sum_lt, H.z0]) H.unitᵢ_pos
  · rw [← H.normE_i]
    simp only [Frame.head, Frame.normE, ← add_div]
    have h₀ := H.ik_shift
    unfold Frame.shift at h₀
    exact div_lt_div_of_pos_right (by linarith only [h₀]) H.unitᵢ_pos

end Valid

end
end SPR.N8.Data33
