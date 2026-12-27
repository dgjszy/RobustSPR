import SPR.N8.AngularTables33.RayRead
import SPR.N8.AngularTables33.Quadratic

/-!
# The unreduced secant margin on the entire closed short interval
-/

namespace SPR.N8.AngularTables33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


theorem ray_nonneg (a : Bool) {C u w m : ℝ} (hc : 0 < C) (hc' : C < 1)
    (hu : 0 < u) (hu' : u < 1) (hw : 0 < w) (hw' : w < 1) (hm : 0 < m) (hm' : m < 1) :
    0 ≤ ray a C u (24 * w) m := by
  let x := 1 - u
  let d := 12 * x + 13 * x ^ 2 - x ^ 3
  have hx : 0 < x := sub_pos.mpr hu'
  have h₁ : x < 1 := sub_lt_self _ hu
  have h₂ : 0 < d := by
    unfold d
    linarith only [hx, sq_pos_of_pos hx, mul_pos (sq_pos_of_pos hx) (sub_pos.mpr h₁)]
  have h₃ : 0 < 24 - d := by
    have h₄ : 0 < 24 + 12 * x - x ^ 2 := by linarith only [hx, mul_pos hx (sub_pos.mpr h₁)]
    unfold d
    linarith only [mul_pos (sub_pos.mpr h₁) h₄]
  rcases lt_or_ge (24 * w) d with ht|ht
  · have hr := (div_lt_one h₂).mpr ht
    have he := formula_nonneg a .low hc hc' hu hu' (by positivity) hr hm hm'
    change 0 ≤ ray a C u (d * (24 * w / d)) m at he
    rwa [mul_div_cancel₀ _ h₂.ne'] at he
  · have hr : (24 * w - d) / (24 - d) < 1 := (div_lt_one h₃).mpr (by linarith only [hw'])
    have he := formula_nonneg a .high hc hc' hu hu'
      (div_nonneg (sub_nonneg.mpr ht) h₃.le) hr hm hm'
    change 0 ≤ ray a C u (d + (2 * 12 - d) * ((24 * w - d) / (24 - d))) m at he
    rwa [show (2:ℝ) * 12=24 by norm_num, mul_div_cancel₀ _ h₃.ne', add_sub_cancel] at he

theorem ray_eq (a : Bool) (C u w m : ℝ) :
    ray a C u (24 * w) m =
      24 * 576 ^ 2 * Small33.excess C u w m (2 + 2 * w) (w * (2 + w))
        (Small33.prices a (1 + C * u) m).1 (Small33.prices a (1 + C * u) m).2 := by
  simp only [ray, Small33.excess]
  generalize Small33.prices a (1 + C * u) m = p
  generalize (1 + C * u) * ((1 + C * u) * ((1 + C * u) + m) + m) * (C * u + m) = f
  generalize ((1 + C * u + m) ^ 2 - m) = g
  generalize u * (1 + C) * p.2 = b
  generalize C * u = z
  ring

theorem excess_nonneg (a : Bool) {C u w m : ℝ} (hc : 0 < C) (hc' : C ≤ 1)
    (hu : 0 < u) (hu' : u < 1) (hw : 0 < w) (hw' : w < 1) (hm : 0 < m) (hm' : m < 1) :
    0 ≤ Small33.excess C u w m (2 + 2 * w) (w * (2 + w))
      (Small33.prices a (1 + C * u) m).1 (Small33.prices a (1 + C * u) m).2 := by
  have hf : Continuous (fun x => ray a x u (24 * w) m) := by
    cases a <;> simp only [ray, Small33.prices, if_true, Bool.false_eq_true, if_false] <;>
      fun_prop
  have hs : Set.Ioo 0 1 ⊆ {x | 0 ≤ ray a x u (24 * w) m} :=
    fun _ hx => ray_nonneg a hx.1 hx.2 hu hu' hw hw' hm hm'
  have he := closure_minimal hs (isClosed_le continuous_const hf)
  rw [closure_Ioo zero_ne_one] at he
  have ht : 0 ≤ ray a C u (24 * w) m := he ⟨hc.le, hc'⟩
  rw [ray_eq] at ht
  exact nonneg_of_mul_nonneg_right ht (by norm_num)

end
end SPR.N8.AngularTables33
