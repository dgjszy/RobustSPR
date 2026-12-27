import SPR.N9.Plane.Square

/-!
# Replace the same factor in both strict readings
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

theorem base_pos {x : ℝ} (hx : P.a < x) (hu : x < 1) :
    0 < P.base x := by
  have hp := P.ap.trans hx
  exact mul_pos (div_pos (single hp hu P.m1.le) (P.double hp hu P.mp.le P.m1.le))
    (sub_pos.mpr ((div_lt_one hp).mpr hx))

theorem price_pos {m x : ℝ} (h : P.Range m) (hx : P.a < x) (hu : x < 1) :
    0 < P.price m x := by
  rw [h.change (P.ap.trans hx) hu]
  exact mul_pos (h.tilt_pos (P.ap.trans hx) hu) (P.base_pos hx hu)

theorem lift {m : ℝ} (g : P.Tests) (h : P.Range m) (f : ℝ → ℝ) (hf : 0 < f P.b)
    (hl : P.falls fun x => P.base x * f x) :
    P.falls fun x => P.R m x * f x := by
  have hl' : P.falls fun x => P.price m x * f x := by
    apply P.swap hl (mul_pos (P.base_pos P.ab P.b1) hf) h.turn (h.tilt_pos P.tp P.t1)
    · rw [h.change P.bp P.b1,mul_assoc]
    rw [h.change P.tp P.t1,mul_assoc]
  apply P.swap hl' (mul_pos (P.price_pos h P.ab P.b1) hf)
    (P.sign g h) (h.factor_pos g P.at' P.t1)
  · rw [h.factor_eq g P.ab P.b1,mul_assoc]
  rw [h.factor_eq g P.at' P.t1,mul_assoc]

def adjust (x : ℝ) := 1 / ((1 - P.ρ ^ 2 * x) * (1 - P.a / x))
theorem root_base (g : P.Tests) {x : ℝ} (hx : P.a < x) (hu : x < 1) :
    0 < (1 - P.ρ ^ 2 * x) * (1 - P.a / x) := by
  have hp := P.ap.trans hx
  exact mul_pos (single hp hu (g.rho_k.trans P.k1).le)
    (sub_pos.mpr ((div_lt_one hp).mpr hx))

theorem adjusted (g : P.Tests) : P.good P.adjust := by
  apply P.good_of_cross (f := fun _ => 1)
    (g := fun x => (1 - P.ρ ^ 2 * x) * (1 - P.a / x))
    (P.root_base g P.ab P.b1) (P.root_base g P.at' P.t1)
  have hb := P.bp
  have ht := P.tp
  field_simp
  have ha := mul_lt_of_lt_one_left P.ap P.k1
  rw [← P.relation] at ha
  linarith only [mul_nonneg (sq_nonneg (P.t - P.b)) (sub_pos.mpr ha).le]

end Data

end
end SPR.N9.Plane
