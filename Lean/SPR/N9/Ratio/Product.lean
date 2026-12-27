import SPR.N9.Ratio.Log
import SPR.General.RadiusBound.PartialFractions

/-!
# Growth from ordered linear factors

These formulas use only the roots in the displayed product. In particular
the weak leading coefficient need not be normalized to one.
-/

namespace SPR.N9.Ratio

open Polynomial SPR.General.RadiusBound

variable {k : ℕ} {r : Fin k → ℝ} {p q : ℝ[X]} {x y : ℝ}

theorem nodes_ne {x : ℝ} (h : ∀ i, x ≠ r i) : (nodeProduct r).eval x ≠ 0 := by
  rw [eval_nodeProduct]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (h i)

theorem node_growth (hx : ∀ i, x ≠ r i) (hy : ∀ i, y ≠ r i) :
    growth x y (nodeProduct r) = ∑ i, step x y (r i) := by
  rw [growth,changeLog,eval_nodeProduct,eval_nodeProduct,
    Real.log_prod (fun i _ ↦ sub_ne_zero.mpr (hy i)),
    Real.log_prod (fun i _ ↦ sub_ne_zero.mpr (hx i)),← Finset.sum_sub_distrib]
  rfl

theorem quotient_degree {m : ℕ} (hd : p.natDegree ≤ k + m)
    (hf : p = nodeProduct r * q) : q.natDegree ≤ m := by
  by_cases hq : q = 0
  · simp [hq]
  rw [hf,natDegree_mul (nodeProduct_monic r).ne_zero hq,nodeProduct_degree,
    Fintype.card_fin] at hd
  omega

theorem factor_growth (hr : Function.Injective r) (hd : p.natDegree ≤ k)
    (hz : ∀ i, p.eval (r i) = 0) (hx : p.eval x ≠ 0) (hy : p.eval y ≠ 0) :
    growth x y p = ∑ i, step x y (r i) := by
  have h (t : ℝ) (ht : p.eval t ≠ 0) (i) : t ≠ r i := fun he ↦ ht (he ▸ hz i)
  obtain ⟨q,hq⟩ := nodeProduct_dvd hr hz
  have hc := eq_C_of_natDegree_le_zero (quotient_degree hd hq)
  have hn := (mul_ne_zero_iff.mp (show (nodeProduct r).eval x * q.eval x ≠ 0 by
    rwa [← eval_mul,← hq])).2
  have hu : q.eval y = q.eval x := by rw [hc,eval_C,eval_C]
  rw [hq,growth_mul (nodes_ne (h x hx)) (nodes_ne (h y hy)) hn (hu ▸ hn),
    node_growth (h x hx) (h y hy)]
  simp [growth,changeLog,hu]

theorem quartet {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    StrictMono ![a,b,c,d] := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact hab
  · exact hbc
  · exact hcd

theorem four_growth {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : p.natDegree ≤ 4) (ha : p.eval a = 0) (hb : p.eval b = 0)
    (hc : p.eval c = 0) (he : p.eval d = 0) (hx : p.eval x ≠ 0) (hy : p.eval y ≠ 0) :
    growth x y p = step x y a + step x y b + step x y c + step x y d := by
  have hz : ∀ i : Fin 4, p.eval (![a,b,c,d] i) = 0 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
  rw [factor_growth (quartet hab hbc hcd).injective hd hz hx hy,Fin.sum_univ_four]
  rfl

end SPR.N9.Ratio

