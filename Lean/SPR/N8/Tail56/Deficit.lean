import SPR.N8.Tail56.Mean
import SPR.N8.Five.Velocity

/-!
# The left derivative is controlled by the average degree at p
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

open Filter Topology

theorem debit :
    ∃ d, HasDerivAt (fun t => B.D.eval t / (I.ω * B.U t)) d B.m ∧
      B.m * d ≤ (mean B.D B.p - 2) * (B.D.eval B.m / (I.ω * B.U B.m)) := by
  have ht := B.pm'
  have hd := B.dw.pos _ ht
  have hu := B.Ulate B.vm
  have hw := I.wp
  have he (a : ℝ) : HasDerivAt (fun t => t-a) 1 B.m :=
    (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' B.m)
  have hf : HasDerivAt B.U ((B.m-B.v)+(B.m-B.u)) B.m := by
    simpa only [one_mul,mul_one] using! (he B.u).mul (he B.v)
  refine ⟨_,(B.D.hasDerivAt B.m).fun_div (hf.const_mul I.ω) (mul_pos hw hu).ne',?_⟩
  have h₁ : 2*B.U B.m < B.m*((B.m-B.v)+(B.m-B.u)) := by
    unfold Layout.U
    linarith only [mul_pos B.upos (sub_pos.mpr B.vm),mul_pos B.vpos
      (sub_pos.mpr (um (B := B)))]
  have h₂ := mean_mono B.dw B.dd ht B.mp
  apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_right h₂ 2)
    (div_pos hd (mul_pos hw hu)).le)
  unfold mean
  field_simp
  linarith only [mul_lt_mul_of_pos_right h₁ hd]

theorem pay :
    ∃ d, HasDerivAt I.Zend d B.m ∧
      B.m * (d - I.ζ) ≤ (mean B.D B.p - 2) * (I.Zend B.m - I.ζ * (B.m - I.Ω)) := by
  obtain ⟨d,hd,he⟩ := debit I
  have hz := (I.simple B.m).add hd
  refine ⟨_,hz.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds B.vm] with t ht
    exact I.delta ht
  rw [I.delta B.vm,Aend]
  linear_combination he

end
end SPR.N8.Tail56
