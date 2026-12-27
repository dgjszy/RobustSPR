import SPR.N8.Five.Deficit
import SPR.N8.Five.Comparison

/-!
# Strict derivative inequality from the two endpoint signs
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open Twin Middle

namespace Interp

variable {B : Data} (I : Interp B)

open Filter Topology

theorem simple (t : ℝ) : HasDerivAt I.Aend I.ζ t := by
  have h : HasDerivAt (fun z => z-I.Ω) 1 t :=
    (hasDerivAt_sub_const_iff _).mpr (hasDerivAt_id' t)
  simpa only [mul_one] using! h.const_mul I.ζ

theorem speed (hm : 0 < B.H.eval B.m) :
    ∃ d, HasDerivAt I.Zend d B.m ∧ I.Zend B.m * d < I.Aend B.p * I.ζ := by
  obtain ⟨d,hd,he⟩ := I.deficit
  have hz := (I.simple B.m).add hd
  refine ⟨_,hz.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds B.vm] with t ht
    exact I.delta ht
  have ha := I.small hm
  rw [I.delta B.vm,Aend,Aend] at ha
  have hh : I.ζ+d < I.ζ*B.p/B.m := by
    rw [lt_div_iff₀ B.pm']
    linarith only [ha,he]
  have hh' := (I.bound hm).trans
    (mul_lt_mul_of_pos_right (χz B) I.Aa)
  apply (mul_lt_mul_of_pos_left hh I.Za).trans
  apply (mul_lt_mul_of_pos_right hh' (div_pos (mul_pos I.zp B.ppos) B.pm')).trans_eq
  have := B.ppos
  have := B.pm'
  field_simp

end Interp

end
end SPR.N8.Five
