import SPR.N8.Tail56.Order
import SPR.N8.Tail56.Extra
import SPR.N8.Tail56.Factors
import SPR.N8.Tail56.Deficit
import SPR.N8.Tail56.Decompose
import SPR.N8.Five.Cubic
import SPR.N8.Five.TouchSlope

/-!
# Both contact values and derivatives on the actual width
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem compare (h : Touch B false) {b : Bool} (hb : b = fast B)
    (hc : 0 < (meter I b).c) {u v : ℝ}
    (hu : HasDerivAt (test B b) u B.m) (hv : HasDerivAt (test B b) v B.p) :
    let T := meter I b
    T.c * u - T.d * test B b B.m / B.m < v - T.N * test B b B.p / B.p := by
  have hm : 0 < B.H.eval B.m ∧ B.S B.L B.m+B.δ*B.X B.m*B.E.eval B.m = 0 := h
  obtain ⟨P⟩ := I.projection
  obtain ⟨C,⟨R⟩,he⟩ := P.cubic
  have hd : I.ζ*(B.m-I.Ω) < I.Zend B.m := by
    rw [I.delta B.vm]
    exact lt_add_of_pos_right _ (div_pos (B.dw.pos _ B.pm') (mul_pos I.wp (B.Ulate B.vm)))
  obtain ⟨a,d,ha,hd,hh⟩ := (meter I b).order (A := I.Aend) hc
    (common I hb hc) I.zp I.Za (I.bound hm.1) hd (pay I) (I.simple _) rfl (extra I b R)
  have h₁ := B.slope_eq B.ym ha hu (fun _ => divPos (b := b))
    (fun _ => first I b) (testEq B b) B.left hm.2
  have h₂ := B.slope_eq B.yp hd hv (fun _ => divPos (b := b))
    (fun _ => secondReading I b he) (testEq B b) B.right B.end_at
  have hx : G I b B.m*I.Zend B.m^2 = test B b B.m := by
    apply mul_left_cancel₀ (divPos (b := b) B.ym).ne'
    rw [first I b B.ym,testEq B b _ B.ym]
    linarith only [hm.2]
  have hy : G I b B.p*I.Aend B.p^2+J I b C B.p = test B b B.p := by
    apply mul_left_cancel₀ (divPos (b := b) B.yp).ne'
    rw [secondReading I b he B.yp,testEq B b _ B.yp,Data.q]
    linarith only [B.end_at]
  rw [← hx,← hy,← h₁,← h₂]
  exact hh

end
end SPR.N8.Tail56
