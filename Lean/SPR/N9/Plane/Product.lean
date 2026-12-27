import SPR.N9.Plane.Data

/-!
# Expand the fourth secant as a positive sum of nested products
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def κ := 1 / P.μ
def ratio (i x : ℝ) := (P.κ + x) / (x + i)
def parts (x : ℝ) := P.ratio 0 x * P.ratio P.b x * P.ratio P.h x
def debt (x : ℝ) := (P.κ + x) ^ 4 / P.pi x - (x + P.r)

theorem kappa : 1 < P.κ := (one_lt_div P.mp).mpr P.m1
theorem kap : 0 < P.κ := one_pos.trans P.kappa
theorem ratio_pos {i x : ℝ} (hi : 0 ≤ i) (hx : 0 < x) :
    0 < P.ratio i x := div_pos (add_pos P.kap hx) (add_pos_of_pos_of_nonneg hx hi)

theorem ratio_gt {i : ℝ} (hi : 0 ≤ i) (hi' : i < 1) :
    P.ratio i P.q < P.ratio i P.p := by
  rw [ratio,ratio,div_lt_div_iff₀ (add_pos_of_pos_of_nonneg P.qp hi)
    (add_pos_of_pos_of_nonneg P.pp hi)]
  linarith only [mul_pos (sub_pos.mpr (hi'.trans P.kappa)) (sub_pos.mpr P.pq)]

theorem parts_pos {x : ℝ} (hx : 0 < x) : 0 < P.parts x :=
  mul_pos (mul_pos (P.ratio_pos le_rfl hx) (P.ratio_pos P.bp.le hx)) (P.ratio_pos P.hp.le hx)

theorem telescope {i x : ℝ} (hi : 0 ≤ i) (hx : 0 < x) :
    (P.κ + x) * (P.ratio i x - 1) = (P.κ - i) * P.ratio i x := by
  have ht := add_pos_of_pos_of_nonneg hx hi
  rw [ratio]
  field_simp
  ring

theorem product {x : ℝ} (_hx : 0 < x) :
    P.parts x = (P.κ + x) ^ 3 / P.pi x := by
  rw [parts,ratio,ratio,ratio,add_zero,div_mul_div_comm,div_mul_div_comm,pi,pow_succ,sq]

theorem expand {x : ℝ} (hx : 0 < x) :
    P.debt x = (P.κ - P.r) + P.κ * P.ratio 0 x +
      (P.κ - P.b) * (P.ratio 0 x * P.ratio P.b x) + (P.κ - P.h) * P.parts x := by
  have he : P.debt x = (P.κ + x) * P.parts x - (x + P.r) := by
    rw [debt,P.product hx,pow_succ',mul_div_assoc]
  rw [he,parts]
  have ha := P.telescope le_rfl hx
  have hb := congrArg (fun a => a * P.ratio 0 x) (P.telescope P.bp.le hx)
  have hh := congrArg (fun a => a * P.ratio 0 x * P.ratio P.b x) (P.telescope P.hp.le hx)
  linarith only [ha,hb,hh]

end Data

end
end SPR.N9.Plane
