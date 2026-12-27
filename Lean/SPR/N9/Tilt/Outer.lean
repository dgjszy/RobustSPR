import SPR.N9.Tilt.Quadratic
import SPR.N9.Pole.Far

/-!
# One outer reading suffices for the large third-root gap
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



variable {a b t u v w y z : ℝ}

private structure Extra (t f e : ℝ) : Prop where
  above : 1 < f
  lower : e < t * (f - 1)

private theorem Extra.prod {f g e k : ℝ} (h : Extra t f e) (j : Extra t g k)
    (hp : 0 < t) : Extra t (f * g) (e + k) := by
  refine ⟨one_lt_mul_of_lt_of_le h.above j.above.le,?_⟩
  linarith only [h.lower,j.lower,
    mul_pos hp (mul_pos (sub_pos.mpr h.above) (sub_pos.mpr j.above))]

private theorem quad_bound (A : Pair) (ha : 0 < a) (hm : A.m < a) (ht : a < t) :
    Extra t (A.val t / (t-a)^2) (2*(a-A.m)) := by
  have hd := sub_pos.mpr ht
  have h₁ := sub_pos.mpr hm
  have h₂ := A.nn ha.le
  have h₃ : A.val t / (t-a)^2 = 1+2*(a-A.m)/(t-a)+A.val a/(t-a)^2 := by
    unfold Pair.val quad
    field_simp
    ring
  rw [h₃]
  constructor
  · exact (lt_add_of_pos_right _ (by positivity : 0 < 2*(a-A.m)/(t-a))).trans_le
      (le_add_of_nonneg_right (by positivity))
  rw [add_right_comm,add_assoc,add_sub_cancel_left,mul_add]
  have hx : 2*(a-A.m) < t * (2*(a-A.m)/(t-a)) := by
    rw [← mul_div_assoc,lt_div_iff₀ hd]
    linarith only [mul_pos ha h₁]
  exact lt_add_of_nonneg_of_lt (mul_nonneg (ha.trans ht).le (by positivity)) hx

private theorem move_bound (hb : 0 < b) (hu : b < u) (hv : u < v) (hw : v < w)
    (ht : w < t) (hs : u + v < b + w) :
    Extra t ((t-u)*(t-v)/((t-b)*(t-w))) (b+w-u-v) := by
  have he := hu.trans (hv.trans hw)
  rw [Pole.fee_eq he ht]
  refine ⟨lt_add_of_pos_right _ (Pole.fee_pos hs hu hv hw ht),?_⟩
  rw [add_sub_cancel_left,Pole.fee,mul_add]
  have h₁ := sub_pos.mpr (he.trans ht)
  have h₂ := sub_pos.mpr (hv.trans hw)
  have h₃ := sub_pos.mpr hw
  have h₄ := sub_pos.mpr ht
  have h₅ := hb.trans (he.trans ht)
  have hp : 0 < b+w-u-v := by linarith only [hs]
  refine lt_add_of_lt_of_nonneg ?_ (by positivity)
  rw [← mul_div_assoc,lt_div_iff₀ h₁]
  linarith only [mul_pos hb hp]

theorem Split.outer {p : ℝ[X]} (S : Split p) (ha : 0 < a) (hb : a < b)
    (hu : b < u) (hv : u < v) (hw : v < w) (hy : w < y) (hz : y < z)
    (hs : u + v < b + w) (hl : S.A.m < a) (hr : S.B.m < y) :
    p.coeff 5 * z + p.coeff 4 + 2 * p.coeff 5 * (a+b+w+y-u-v) <
      ((z-u)*(z-v))^2 * p.eval z / ((z-a)*(z-b)*(z-w)*(z-y))^2 := by
  have h₁ := hb.trans (hu.trans (hv.trans (hw.trans hy)))
  have h₂ := ha.trans h₁
  have h₃ := h₂.trans hz
  have H := move_bound (ha.trans hb) hu hv hw (hy.trans hz) hs
  have he := ((quad_bound S.A ha hl (h₁.trans hz)).prod
    (quad_bound S.B h₂ hr hz) h₃).prod (H.prod H h₃) h₃
  have hj := sub_pos.mpr (h₁.trans hz)
  have hk := sub_pos.mpr (hu.trans (hv.trans (hw.trans (hy.trans hz))))
  have hn := sub_pos.mpr (hy.trans hz)
  have ho := sub_pos.mpr hz
  rw [S.fourth,S.equation,show ((z-u)*(z-v))^2 * (p.coeff 5*(z+S.θ)*S.A.val z*S.B.val z) /
      ((z-a)*(z-b)*(z-w)*(z-y))^2 = p.coeff 5*(z+S.θ) * (S.A.val z / (z-a)^2 *
      (S.B.val z / (z-y)^2) * (((z-u)*(z-v)/((z-b)*(z-w)))*((z-u)*(z-v)/((z-b)*(z-w))))) by
    field_simp]
  linarith only [mul_lt_mul_of_pos_left he.lower S.qp,
    mul_lt_mul_of_pos_left he.above (mul_pos S.qp S.tp)]

end
end SPR.N9.Tilt

