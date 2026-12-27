import SPR.N8.Tail56.Functions

/-!
# The right derivative of the residual term retains the mean degree
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem dpart (b : Bool) : ∃ j, HasDerivAt (fun t => B.D.eval t / shift b t) j B.p ∧
    (meter I b).N * (B.D.eval B.p / shift b B.p) / B.p = j := by
  have ht := B.ppos
  have hw := B.dw.pos _ ht
  cases b
  · simp only [shift,Bool.false_eq_true,if_false,div_one]
    refine ⟨_,B.D.hasDerivAt _,?_⟩
    change mean B.D B.p*_/_ = _
    unfold mean
    field_simp
  · refine ⟨_,(B.D.hasDerivAt B.p).fun_div (hasDerivAt_id' B.p) ht.ne',?_⟩
    change (mean B.D B.p-1)*(B.D.eval B.p/B.p)/B.p = _
    simp only [mean,shift,if_true]
    field_simp

theorem extra (b : Bool) {C : ℝ → ℝ} (R : Form.Rising C (1 + I.ζ) 0 B.τ I.β I.Ω) :
    ∃ j, HasDerivAt (J I b C) j B.p ∧ (meter I b).N * J I b C B.p / B.p ≤ j := by
  obtain ⟨_,c,hc,hp⟩ :=
    ((upConst (inv_pos.mpr I.wp) B.p).mul (I.upC R)).mul I.mainFactor.up
  obtain ⟨d,hd,he⟩ := dpart I b
  have hs : 0 < shift b B.p := by
    unfold shift
    split
    · exact B.ppos
    · norm_num
  refine ⟨_,hc.mul hd,?_⟩
  apply le_add_of_nonneg_of_le (mul_nonneg hp (div_pos (B.dw.pos _ B.ppos) hs).le)
  rw [← he]
  unfold J
  exact le_of_eq (by ring)

end
end SPR.N8.Tail56
