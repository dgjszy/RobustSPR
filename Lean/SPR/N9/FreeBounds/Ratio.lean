import SPR.N9.FreeBounds.First
import SPR.N9.FreeBounds.Mono

/-!
# Preserving the common summand in a ratio of the early lengths
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range}

theorem linked {x y u z : ℕ} {a b d r : ℝ}
    (hx : val x ≤ a) (hy : val y ≤ b) (hu : d ≤ val u) (hz : r ≤ val z)
    (hr : 0 < r) (hd : 0 < d) :
    val (divD (mulD x y) (mulU u (z + y))) ≤ a * b / (d * (r + b)) := by
  have h₁ := ratio_lower (prod_lower (le_refl (val x)) (le_refl (val y)))
    (prod_upper hu (addU hz (le_refl (val y))) (add_pos_of_pos_of_nonneg hr (nn y)).le)
    (mul_pos hd (add_pos_of_pos_of_nonneg hr (nn y)))
  refine h₁.trans ?_
  rw [← div_mul_div_comm,← div_mul_div_comm]
  have h₂ := upfrac hy (nn _) hr
  exact mul_le_mul (div_le_div_of_nonneg_right hx hd.le) h₂
    (div_nonneg (nn _) (add_pos_of_pos_of_nonneg hr (nn _)).le)
    (div_nonneg ((nn _).trans hx) hd.le)

theorem br_left (h : Fits v t) (r : First f t) :
    val (divD (mulD f.t f.n) (mulU (scale - f.w) (scale + v.Q + f.e))) ≤
      t.T * t.n / ((1 - t.w) * (t.q + t.E)) := by
  have hd := diff_upper unit.ge r.w
  have he := linked r.t0 r.n hd h.Q t.Qp (sub_pos.mpr t.wo)
  rw [FreeCalc.Range.n,show v.Q + (scale + f.e) = scale + v.Q + f.e by omega] at he
  rwa [show t.Q + t.n = t.q + t.E by rw [t.n_eq,t.q_eq]; ring] at he

theorem br_right (h : Fits v t) (r : First f t) :
    val (divD (mulD (f.e + f.a) f.n)
      (mulU (mulU (scale - f.w) v.Q) (scale + v.Q + f.e + f.a))) ≤
    (t.E + t.a) * t.n / ((1 - t.w) * t.Q * (t.q + t.E + t.a)) := by
  have hd := prod_upper (diff_upper unit.ge r.w) h.Q t.Qp.le
  have he := linked r.n (addL r.e r.a.le) hd (t.q_eq.trans_le (addU unit.ge h.Q))
    t.qp (mul_pos (sub_pos.mpr t.wo) t.Qp)
  rw [mulD, Nat.mul_comm f.n,← Nat.add_assoc (scale + v.Q),mul_comm t.n,← add_assoc t.q] at he
  exact he


end SPR.N9.FreeBounds
end
