import SPR.N9.PeakCone.Choice

/-!
# A pointwise upper bound for the second derivative at the reflected distance
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Peak
variable (P : Peak)

theorem bend_le {j : ℕ} (hm : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)
    (he : P.e < j) : bend j P.a P.e ≤ bend 4 P.a P.e ∧ slope j P.e ≤ slope 4 P.e := by
  rcases hm with rfl | rfl | rfl | rfl <;> norm_num [bend,slope,N] at he ⊢ <;>
    linarith

theorem higher {i : Fin 5} (he : P.e < m i) :
    P.V i ≤ bend 4 P.a P.e ∧ P.D i ≤ slope 4 P.e := by
  have hm : m i = 1 ∨ m i = 2 ∨ m i = 3 ∨ m i = 4 := by
    have : 0 < m i := by exact_mod_cast (P.ep.trans he)
    unfold m at *; omega
  have hb := P.bend_le hm he
  have ht := P.term he
  exact ⟨ht.1.trans hb.1,ht.2.trans hb.2⟩

theorem tail_term {x c : ℝ} (hx : x*P.l = 2) (hc : 1 ≤ c)
    (ht : x^2*c*total 4 P.a P.e P.l ≤ 1+x*slope 4 P.e) (i : Fin 5) :
    x^2*c*P.T i P.l ≤ 1+x*P.D i := by
  have hp := pos_of_mul_pos_left (show 0 < x*P.l by linarith) P.lp.le
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have h1 : 0 ≤ x^2*c := by positivity
  have h2 : 0 ≤ x^2*c*P.l-x := by
    rw [show x^2*c*P.l-x = x*(2*c-1) by linear_combination x*c*hx]
    exact mul_nonneg hp.le (by linarith)
  unfold T
  rcases le_or_gt (m i : ℝ) P.e with he | he
  · obtain ⟨h,h'⟩ := P.tiny he
    linarith only [mul_nonpos_of_nonneg_of_nonpos h1 h,mul_nonpos_of_nonneg_of_nonpos h2 h']
  · obtain ⟨h,h'⟩ := P.higher he
    unfold total at ht
    linarith only [ht,mul_le_mul_of_nonneg_left h h1,mul_le_mul_of_nonneg_left h' h2]

/-- A right-hand probe with a remainder at most c times the excess curvature. -/
def Probe (x c : ℝ) :=
  0 ≤ P.v-x*(P.l*P.v + ∑ i, P.r i * P.D i) +
    x^2*(P.Q+(c-1)*(P.U-P.a^2))

theorem bad_probe (h : P.AtPeak) {x c : ℝ} (hx : x*P.l = 2) (hc : 1 ≤ c)
    (ht : x^2*c*total 4 P.a P.e P.l ≤ 1+x*slope 4 P.e) (hu : P.U ≤ P.Q) :
    ¬ P.Probe x c := by
  have hq : P.Q+(c-1)*(P.U-P.a^2) ≤ c*P.Q := by
    linarith only [mul_nonneg (sub_nonneg.mpr hc)
      (sub_nonneg.mpr (show P.U-P.a^2 ≤ P.Q by linarith [sq_nonneg P.a]))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (P.tail_term hx hc ht i) (P.r0 i)
  simp only [mul_add,mul_one,mul_left_comm (P.r _) (x^2*c),mul_left_comm (P.r _) x,
    Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hz := mul_le_mul_of_nonneg_left
    (hq.trans (mul_le_mul_of_nonneg_left h.second (zero_le_one.trans hc))) (sq_nonneg x)
  unfold Probe
  linarith only [hs,hz,h.value,congrArg (· * P.v) hx]

end Peak

end
end SPR.N9.PeakCone
