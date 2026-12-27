import SPR.N9.Quartic115.Outside

/-!
# Polynomial forms in a single scale
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

private theorem four_lines (a b c d : ℝ) :
    Form 4 1 (fun t => (t-a)*(t-b)*(t-c)*(t-d)) := by
  simpa only [one_mul] using (((Form.linear a).mul
    (Form.linear b)).mul (Form.linear c)).mul (Form.linear d)

theorem weak_form : Form 4 1 (M.moved L).weak := four_lines _ _ _ _
theorem low_form : Form 4 1 (M.moved L).low := four_lines _ _ _ _
theorem high_form : Form 4 1 (M.moved L).high := four_lines _ _ _ _

theorem width_form (P : SPR.N8.Twin.Pair) : Form 4 (1-M.factor) M.even := by
  rw [funext (M.split_even P)]
  simpa only [mul_one] using (M.high_form P).sub ((M.low_form P).times M.factor)

theorem pair_form : Form 2 1 L.val := by
  refine ⟨X^2-Polynomial.C (2*L.m)*X+Polynomial.C L.p,by compute_degree,?_,?_⟩
  · simp [coeff_X_pow]
  simp [Twin.Pair.val,Twin.quad]

theorem norm_form (hv : (M.moved L).Live) : Form 8 M.factor (M.lowerCost L) := by
  let D := M.moved L
  have ht := ((Form.linear D.a).mul (Form.linear D.b)).mul (Form.linear D.m)
  have he : Form 8 1 D.P := by
    have hh := ((ht.mul ht).mul (pair_form L))
    simp only [one_mul] at hh
    convert hh using 1
    ext t
    change L.val t*(t-D.a)^2*(t-D.b)^2*(t-D.m)^2 = _
    simp only [pow_two,mul_assoc,mul_left_comm,mul_comm]
  rw [funext (M.lower_exact L hv)]
  simpa only [one_mul,sub_sub_cancel] using
    he.sub ((M.weak_form L).mul (M.width_form L))

end
end SPR.N9.FreePin.Layout
