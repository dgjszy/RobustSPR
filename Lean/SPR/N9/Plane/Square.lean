import SPR.N9.Plane.Turn

/-!
# A factored cross product for the parameter replacement
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

theorem sign {m : ℝ} (g : P.Tests) (h : P.Range m) : P.good (P.factor m) := by
  have hd (x : ℝ) (hx : P.a < x) (hu : x < 1) :=
    mul_pos (sub_pos.mpr hx) (pow_pos (h.root g (P.ap.trans hx) hu) 2)
  apply P.good_of_cross (f := fun x => x * (1 - P.k * m ^ 2 * x))
    (g := fun x => (x - P.a) * (1 - m * P.ρ * x) ^ 2)
    (hd _ P.ab P.b1) (hd _ P.at' P.t1)
  have ht := (mul_le_of_le_one_right (mul_pos P.kp P.ap).le h.sq1).trans_lt
    ((mul_le_of_le_one_left P.ap.le P.k1.le).trans_lt P.a1)
  have hi : 0 < 1 - P.b * P.t * P.ρ ^ 2 * m ^ 2 := by
    rw [P.relation]
    exact sub_pos.mpr ht
  apply le_of_mul_le_mul_left _ P.kp
  have he : P.k * (P.t * (1 - P.k * m ^ 2 * P.t) *
      ((P.b - P.a) * (1 - m * P.ρ * P.b) ^ 2) -
      P.b * (1 - P.k * m ^ 2 * P.b) * ((P.t - P.a) * (1 - m * P.ρ * P.t) ^ 2)) =
      -(P.t - P.b) * (P.b * P.t) * (P.k * m - P.ρ) ^ 2 *
        (1 - P.b * P.t * P.ρ ^ 2 * m ^ 2) := by
    have eq : P.a = P.b * P.t * P.ρ ^ 2 / P.k := by
      rw [P.relation,mul_div_cancel_left₀ _ P.kp.ne']
    rw [eq]
    have hk := P.kp
    field_simp
    ring
  rw [mul_left_comm P.k,he]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (P.t - P.b))
    (mul_pos P.bp P.tp).le) (sq_nonneg (P.k * m - P.ρ))) hi.le]

end Data

end
end SPR.N9.Plane
