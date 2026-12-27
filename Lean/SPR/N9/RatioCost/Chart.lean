import SPR.N9.RatioCost.Linear

/-!
# Finite convex triples in the physical affine chart
-/
namespace SPR.N9.RatioCost
noncomputable section

/-- b and p are the affine coordinates of the two actual roots. -/
structure Chart where
  b : ℝ
  p : ℝ
  δ : ℝ
  bp : 0 < b
  lt : b < p
  p1 : p < 1
  dp : 0 < δ

namespace Chart
variable (C : Chart)
def d := C.p - C.b
def rise (x : ℝ) := 1 + C.δ * x
def line (k x : ℝ) := 1 - k * x
def prod (k t x : ℝ) := (1 - x) * line k x * line t x
def term (k t : ℝ) (j : ℕ) (x : ℝ) := C.rise x ^ j / prod k t x
def model (B H : ℝ) := C.term B H 4

theorem dd : 0 < C.d := sub_pos.mpr C.lt
theorem pp : 0 < C.p := C.bp.trans C.lt
theorem b1 : C.b < 1 := C.lt.trans C.p1
theorem rpos {x : ℝ} (h : 0 < x) : 0 < C.rise x := add_pos one_pos (mul_pos C.dp h)
theorem pos {k x : ℝ} (h : k ≤ 1) (hx : 0 < x) (hx' : x < 1) : 0 < line k x :=
  sub_pos.mpr ((mul_le_of_le_one_left hx.le h).trans_lt hx')
theorem pos_prod {k t x : ℝ} (hk : k ≤ 1) (ht : t ≤ 1) (hx : 0 < x) (hx' : x < 1) :
    0 < prod k t x :=
  mul_pos (mul_pos (sub_pos.mpr hx') (pos hk hx hx')) (pos ht hx hx')

theorem affine : Rising C.b C.d 1 (C.rise C.b) (C.rise C.p) := by
  refine ⟨one_pos,le_add_of_nonneg_right (mul_pos C.dp C.bp).le,
    add_le_add_right (mul_le_mul_of_nonneg_left C.lt.le C.dp.le) _,?_⟩
  unfold d rise
  exact le_of_eq (by ring)

theorem down {k : ℝ} (h : 0 ≤ k) (h' : k ≤ 1) :
    Rising C.d C.b (line k C.p) (line k C.b) 1 := by
  refine ⟨pos h' C.pp C.p1,sub_le_sub_left (mul_le_mul_of_nonneg_left C.lt.le h) _,
    sub_le_self _ (mul_nonneg h C.bp.le),?_⟩
  unfold line d
  exact le_of_eq (by ring)

theorem quot {k B : ℝ} (hk : 0 ≤ k) (h : k ≤ B) (hu : B ≤ 1) :
    Rising C.b C.d 1 (line k C.b / line B C.b) (line k C.p / line B C.p) := by
  have hb := pos hu C.bp C.b1
  have hp := pos hu C.pp C.p1
  have hf (x : ℝ) (hx : 0 < line B x) :
      line k x / line B x = 1 + (B - k) * x / line B x := by
    field_simp
    unfold line
    ring
  rw [hf _ hb,hf _ hp]
  have hn := sub_nonneg.mpr h
  have hd := C.dd
  have h₁ : (B - k) * C.p / line B C.p - (B - k) * C.b / line B C.b =
      (B - k) * C.d / (line B C.b * line B C.p) := by
    field_simp
    unfold line d
    ring
  refine ⟨one_pos,le_add_of_nonneg_right (div_nonneg (mul_nonneg hn C.bp.le) hb.le),
    add_le_add_right (sub_nonneg.mp (h₁.symm ▸
      div_nonneg (mul_nonneg hn hd.le) (mul_pos hb hp).le)) _,?_⟩
  rw [add_sub_cancel_left,add_sub_add_left_eq_sub,h₁]
  have hl := (C.down (hk.trans h) hu).xy.trans (C.down (hk.trans h) hu).yz
  field_simp
  exact mul_le_of_le_one_right (mul_nonneg hn C.bp.le) hl

end Chart

end
end SPR.N9.RatioCost
