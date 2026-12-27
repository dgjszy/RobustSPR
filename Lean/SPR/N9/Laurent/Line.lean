import SPR.N9.Laurent.Functions

/-!
# The line and the derivative of the simple-pole error term
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


open Tail56 (mean)
open Filter Topology

theorem simple (t : ℝ) : HasDerivAt F.line F.I.ζ t := by
  have h : HasDerivAt (fun z => z - F.o) 1 t :=
    (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' t)
  simpa only [mul_one] using! h.const_mul F.I.ζ

theorem delta {t : ℝ} (ht : F.A.v < t) :
    F.Z t = F.line t + F.D.eval t / t / (F.I.ω * F.A.U t) := by
  have hu := F.Upos ht
  have hp := F.A.vpos.trans ht
  have hw := F.I.wp
  have he := F.I.gap (t - F.I.ρ)
  rw [← F.evalD,← F.U,← F.V,sub_add_cancel,show t - F.I.ρ - F.I.β = t - F.β by
    unfold β; ring,show t - F.I.ρ - F.I.Ω = t - F.o by unfold o; ring] at he
  unfold Z line
  field_simp
  linarith only [he]

theorem debit :
    ∃ d, HasDerivAt (fun t => F.D.eval t / t / (F.I.ω * F.A.U t)) d F.A.m ∧
      F.A.m * d ≤ (F.n - 2) * (F.D.eval F.A.m / F.A.m / (F.I.ω * F.A.U F.A.m)) := by
  have ht := F.A.pm'
  have hd := F.dw.pos _ ht
  have hu := F.Upos F.A.vm
  have hw := F.I.wp
  have he (a : ℝ) : HasDerivAt (fun t => t - a) 1 F.A.m :=
    (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' F.A.m)
  have hf : HasDerivAt F.A.U ((F.A.m - F.A.v) + (F.A.m - F.A.u)) F.A.m := by
    simpa only [one_mul,mul_one] using! (he F.A.u).mul (he F.A.v)
  have h₀ := (F.D.hasDerivAt F.A.m).fun_div (hasDerivAt_id' F.A.m) ht.ne'
  refine ⟨_,h₀.fun_div (hf.const_mul F.I.ω) (mul_pos hw hu).ne',?_⟩
  have h₁ : 2 * F.A.U F.A.m < F.A.m * ((F.A.m - F.A.v) + (F.A.m - F.A.u)) := by
    unfold Layout.U
    linarith only [mul_pos F.A.upos (sub_pos.mpr F.A.vm),mul_pos F.A.vpos
      (sub_pos.mpr F.um)]
  have h₂ := monotone F.dw ht F.A.mp
  apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_right (sub_le_sub_right h₂ 1) 2)
    (div_pos (div_pos hd ht) (mul_pos hw hu)).le)
  unfold mean
  field_simp
  linarith only [mul_lt_mul_of_pos_right h₁ hd]

theorem pay :
    ∃ d, HasDerivAt F.Z d F.A.m ∧
      F.A.m * (d - F.I.ζ) ≤ (F.n - 2) * (F.Z F.A.m - F.I.ζ * (F.A.m - F.o)) := by
  obtain ⟨d,hd,he⟩ := F.debit
  have hz := (F.simple F.A.m).add hd
  refine ⟨_,hz.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds F.A.vm] with t ht
    exact F.delta ht
  rw [F.delta F.A.vm,line]
  linear_combination he

end Frame

end
end SPR.N9.Laurent

