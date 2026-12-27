import SPR.N9.Laurent.Up

/-!
# The residual uses the same mean exponent at p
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


open Tail56 (shift mean)
open Five.Interp (upConst)

theorem dpart (b : Bool) : ∃ j, HasDerivAt (fun t => F.D.eval t / t / shift b t) j F.A.p ∧
    (F.meter b).N * (F.D.eval F.A.p / F.A.p / shift b F.A.p) / F.A.p = j := by
  have ht := F.A.ppos
  have hw := F.dw.pos _ ht
  have he := (F.D.hasDerivAt F.A.p).fun_div (hasDerivAt_id' F.A.p) ht.ne'
  cases b
  · simp only [shift,Bool.false_eq_true,if_false,div_one]
    refine ⟨_,he,?_⟩
    change (mean F.D F.A.p - 1)*_/_ = _
    unfold mean
    field_simp
  · simp only [shift,if_true]
    refine ⟨_,he.fun_div (hasDerivAt_id' F.A.p) ht.ne',?_⟩
    change (mean F.D F.A.p - 1 - 1) * (F.D.eval F.A.p / F.A.p / F.A.p) / F.A.p = _
    unfold mean
    field_simp

theorem extra (b : Bool) (H : F.Factor) :
    0 < F.J b H.C H.σ F.A.p ∧
    ∃ j, HasDerivAt (F.J b H.C H.σ) j F.A.p ∧
      (F.meter b).N * F.J b H.C H.σ F.A.p / F.A.p ≤ j := by
  obtain ⟨h,c,hc,hp⟩ :=
    ((upConst (inv_pos.mpr F.I.wp) F.A.p).mul (F.upKernel H)).mul F.upMain
  obtain ⟨d,hd,he⟩ := F.dpart b
  have hs : 0 < shift b F.A.p := by
    unfold shift
    split
    · exact F.A.ppos
    · norm_num
  have hv := div_pos (div_pos (F.dw.pos _ F.A.ppos) F.A.ppos) hs
  refine ⟨mul_pos h hv,_,hc.mul hd,?_⟩
  apply le_add_of_nonneg_of_le (mul_nonneg hp hv.le)
  rw [← he]
  unfold J
  exact le_of_eq (by ring)

end Frame

end
end SPR.N9.Laurent

