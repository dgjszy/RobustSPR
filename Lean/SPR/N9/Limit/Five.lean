import SPR.N9.Limit.Order

/-!
# Five alternating evaluations locate all four ordered roots
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- Both outside endpoints are included in the test, never in a root interval. -/
theorem locate {p : ℝ[X]} {x : Fin 4 → ℝ} {y : Fin 5 → ℝ} {a : ℝ}
    (hd : p.natDegree ≤ 4) (ha : 0 < a) (hx : StrictMono x)
    (hf : p = C a * ∏ i, (X - C (x i))) (hy : StrictMono y)
    (hs : ∀ i, Signed (i.val % 2 == 0) (p.eval (y i))) :
    ∀ i : Fin 4, y i.castSucc < x i ∧ x i < y i.succ := by
  have step (i : Fin 4) : ∃ z ∈ Ioo (y i.castSucc) (y i.succ), p.eval z = 0 := by
    have hl := hy (Fin.castSucc_lt_succ (i := i))
    have h₁ := hs i.castSucc
    have h₂ := hs i.succ
    have hflip : (i.succ.val % 2 == 0) = !(i.castSucc.val % 2 == 0) := by
      fin_cases i <;> decide
    rw [hflip] at h₂
    cases h : (i.castSucc.val % 2 == 0) <;> rw [h] at h₁ h₂
    · exact intermediate_value_Ioo hl.le p.continuous.continuousOn
        (show 0 ∈ Ioo (p.eval (y i.castSucc)) (p.eval (y i.succ)) from ⟨h₁,h₂⟩)
    exact intermediate_value_Ioo' hl.le p.continuous.continuousOn
      (show 0 ∈ Ioo (p.eval (y i.succ)) (p.eval (y i.castSucc)) from ⟨h₂,h₁⟩)
  choose z hz he using step
  have hm : StrictMono z := by
    intro i j hij
    exact (hz i).2.trans_le ((hy.monotone (show i.succ ≤ j.castSucc from hij)).trans (hz j).1.le)
  have hn : p ≠ 0 := by
    intro hp
    have hv := (hs 0).ne
    simp [hp] at hv
  have hg := factor_of_distinct_roots hn hd z hm.injective he
  have heq : z = x := by
    apply (hm.range_inj hx).mp
    ext t
    have hs' {r : Fin 4 → ℝ} {c : ℝ} (hc : c ≠ 0)
        (h : p = C c * ∏ j, (X - C (r j))) : p.eval t = 0 ↔ t ∈ Set.range r := by
      rw [h,eval_C_mul,eval_prod,mul_eq_zero,or_iff_right hc,Finset.prod_eq_zero_iff]
      simp only [eval_sub,eval_X,eval_C,Finset.mem_univ,true_and,Set.mem_range,sub_eq_zero]
      exact exists_congr (fun _ ↦ eq_comm)
    rw [← hs' (leadingCoeff_ne_zero.mpr hn) hg,hs' ha.ne' hf]
  rw [← heq]
  exact hz
end
end SPR.N9.Limit

