import SPR.N9.Pole.Divide

/-!
# Resolve the remaining quadratic in the basis of the two poles
-/

namespace SPR.N9.Pole

open Polynomial

noncomputable section


structure Expansion (p : ℝ[X]) (a y e n v : ℝ) : Prop where
  first : e * a ^ 2 * y ^ 2 = p.eval 0
  last : n * (y - a) ^ 2 * y = p.eval y
  read : ∀ t, p.eval t = (value p y a + slope p y a*(t-a) + p.coeff 5*(t-a)^2) *
    (t*(y-t)^2) + (t-a)^2 * (e*(y-t)^2 + n*t + v*t*(y-t))

variable {p : ℝ[X]} {a y e n v t : ℝ}

private theorem base {s : ℝ[X]} (hs : s.natDegree ≤ 2) (hy : 0 < y) :
    ∃ e n v : ℝ, ∀ t, s.eval t = e*(y-t)^2 + n*t + v*t*(y-t) := by
  have h (t : ℝ) : s.eval t = s.coeff 0 + s.coeff 1*t + s.coeff 2*t^2 := by
    rw [eval_eq_sum_range' (show s.natDegree < 3 from Nat.lt_succ_of_le hs)]
    simp [Finset.sum_range_succ]
  refine ⟨s.coeff 0/y^2,s.eval y/y,s.coeff 0/y^2-s.coeff 2,fun t ↦ ?_⟩
  rw [h t,h y]
  field_simp
  ring

theorem expand (hd : p.natDegree ≤ 5) (ha : 0 < a) (hy : a < y) :
    ∃ e n v : ℝ, Expansion p a y e n v := by
  obtain ⟨s,hs,he⟩ := divide hd ha hy
  obtain ⟨e,n,v,h⟩ := base hs (ha.trans hy)
  have hh (t : ℝ) : p.eval t = (value p y a + slope p y a*(t-a) + p.coeff 5*(t-a)^2) *
      (t*(y-t)^2) + (t-a)^2 * (e*(y-t)^2+n*t+v*t*(y-t)) := by
    conv => lhs; rw [sub_eq_iff_eq_add'.mp he]
    rw [eval_add,eval_mul,eval_model,eval_poles,eval_mul,
      eval_pow,eval_sub,eval_X,eval_C,h]
  exact ⟨e,n,v,by rw [hh 0]; ring,by rw [hh y]; ring,hh⟩

namespace Expansion

variable (h : Expansion p a y e n v)
include h

theorem nn (hp : 0 ≤ p.eval y) (ha : 0 < a) (hy : a < y) : 0 ≤ n :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left (h.last.trans_ge hp) (ha.trans hy))
    (sq_pos_of_pos (sub_pos.mpr hy))

theorem ep (hp : 0 < p.eval 0) : 0 < e :=
  pos_of_mul_pos_left (pos_of_mul_pos_left (h.first.trans_gt hp)
    (sq_nonneg _)) (sq_nonneg _)

theorem inside (ht : 0 < t) (hy : t < y) :
    value p y t = value p y a + slope p y a*(t-a) +
      (t-a)^2 * (p.coeff 5 + e/t + n/(y-t)^2 + v/(y-t)) := by
  have hh := sub_pos.mpr hy
  rw [value,h.read,eval_poles]
  field_simp
  ring

theorem outside (ha : a < y) (ht : y < t) :
    p.eval t / ((t-a)^2 * (t-y)^2) =
      p.coeff 5*t + (e + value p y a*(t/(t-a)^2) + slope p y a*(t/(t-a)) +
        n*(t/(t-y)^2) + (-v)*(t/(t-y))) := by
  have hm := sub_pos.mpr (ha.trans ht)
  have hn := sub_pos.mpr ht
  rw [h.read,← neg_sub t y]
  field_simp
  ring

end Expansion

end
end SPR.N9.Pole

