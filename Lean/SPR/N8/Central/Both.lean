import SPR.N8.Central.Actual
import SPR.N8.Central.Separation

/-!
# Reconciling the two readings of the same eight rows

The central root is its own index under reversal. The two pairs switch
places, and division by the root products makes the incompatibility strict.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General View

private theorem inverse_pair {u v d x y : ℝ} (hu : 0 < u) (hv : u < v) (hd : v < d)
    (hx : d < x) (hy : x < y) (hf : (x - d) * (y - d) < (d - u) * (d - v))
    (hr : (v⁻¹ - d⁻¹) * (u⁻¹ - d⁻¹) < (d⁻¹ - y⁻¹) * (d⁻¹ - x⁻¹)) : False := by
  have h₁ := hu.trans hv
  have h₂ := h₁.trans hd
  have h₃ := h₂.trans hx
  have h₄ := h₃.trans hy
  have hm := mul_le_mul (hv.trans (hd.trans hx)).le (hd.trans (hx.trans hy)).le h₁.le h₃.le
  have ht := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hf hm (mul_pos hu h₁)
    (mul_pos (sub_pos.mpr (hv.trans hd)) (sub_pos.mpr hd)).le
  field_simp at hr
  linarith only [ht,hr]

variable {K : Box 8} (W : Witness K)

theorem distance {o : Bool} {a b u v x y : Fin W.chart.rows} (R : W.Regular)
    (h : Pattern W.chart W.left W.right o a b u v x y) :
    let d := R.root o 3
    let f := W.atNode o
    (f x - d) * (f y - d) < (d - f u) * (d - f v) := by
  obtain ⟨A,ha⟩ := actual W R h
  have hh := A.separation
  rw [ha] at hh
  exact hh

/-- A block of four pairs, with the prescribed actual heights, is impossible. -/
theorem no_four (a b u v x y z w : Fin W.chart.rows)
    (hf : Pattern W.chart W.left W.right false a b u v x y)
    (hr : Pattern W.chart W.left W.right true w.rev z.rev y.rev x.rev v.rev u.rev) : False := by
  have R : W.Regular := ⟨hf.1,hf.2.1⟩
  let A := place W R hf
  have h := distance W R hr
  simp only [Witness.atNode,idx,↓reduceIte,Fin.rev_rev] at h
  exact inverse_pair A.up A.uv A.vd A.dx A.xy (distance W R hf) h

end
end SPR.N8.Central
