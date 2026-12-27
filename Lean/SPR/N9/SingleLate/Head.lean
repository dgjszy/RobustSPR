import SPR.N9.SingleLate.Volume
import SPR.N9.SingleLate.Gap

/-!
# Monotonicity of the paired estimate

The coefficient is bounded from below using the reciprocal of h.
A vanishing computed lower bound does not imply a vanishing width.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout} {v : State} {f : Early} {p : Volume}
variable {r : ℕ}

theorem head_eq (t : Layout) :
    t.head = (1 - t.c * (1 / t.h)) * (1 - t.η * (1 / t.h)) := by
  have hp := t.hp
  rw [Layout.head]
  field_simp

theorem head_one (t : Layout) : t.head ≤ 1 := by
  rw [Layout.head]
  apply mul_le_one₀
  · exact (div_le_one t.hp).mpr (sub_le_self _ t.cp.le)
  · exact (div_pos (sub_pos.mpr (t.ew.trans (t.xw.trans t.xh))) t.hp).le
  exact (div_le_one t.hp).mpr (sub_le_self _ t.ep.le)

theorem head_le (a : Fits v t) (h : First f t) (hr : val r ≤ t.H) :
    val (SingleCalc.head v f r) ≤ t.head := by
  have hy := prod_upper h.X (diff_upper unit.ge hr) (sub_pos.mpr (H1 t)).le
  rw [H_eq] at hy
  have hu {x : ℝ} (hx : x ≤ 1) : x * (1 / t.h) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one t.hp).mpr (hx.trans (t.xw.trans t.xh).le)
  rw [head_eq]
  have hp := (one_div_pos.mpr t.hp).le
  exact prod_lower (diff_lower unit.le (prod_upper h.C hy hp) (hu t.cw.le))
    (diff_lower unit.le (prod_upper a.E hy hp) (hu t.ew.le))

theorem dist_bound (a b : ℕ) :
    (val a - val b)^2 ≤ val (sqU (a - b + (b - a))) := by
  have he : |val a - val b| ≤ val (a - b + (b - a)) := by
    rw [sum,sub,sub,abs_le]
    constructor <;> linarith only [le_max_left 0 (val a - val b),le_max_right 0 (val a - val b),
      le_max_left 0 (val b - val a),le_max_right 0 (val b - val a)]
  exact (sq_abs _).symm.trans_le (sqH he (abs_nonneg _))

theorem rounded_delta (b : Late p t) (hp : 0 < val r) :
    delta (val p.j) (val p.m) (val r) ≤
      val (sqU (p.j - p.m + (p.m - p.j)) + divU (4 * mulU (mulU p.j p.m)
        (mulU (scale - p.j) (scale - p.m))) r) := by
  have hj := sub_pos.mpr (b.j.trans_lt t.J1)
  have hm := sub_pos.mpr (b.m.trans_lt t.M1)
  have hh := prod_upper (diff_upper unit.ge (le_refl (val p.j)))
    (diff_upper unit.ge (le_refl (val p.m))) hm.le
  have he := prod_upper (mul_upper p.j p.m) hh (mul_pos hj hm).le
  apply addU (dist_bound _ _)
  refine ratio_upper ?_ le_rfl hp
  rw [times]
  norm_num
  exact he

end SPR.N9.SingleLate
end
