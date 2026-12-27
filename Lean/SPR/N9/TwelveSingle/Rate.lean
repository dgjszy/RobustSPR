import SPR.N9.TwelveSingle.Cancel

/-!
# Matching the two logarithmic derivatives at the first zero
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

open Fourth Filter Topology
variable {hs : C.row = 6} {L : Twin.Pair}

theorem center_pos (hu : C.Upper hs L) : 0 < L.val C.τ :=
  (mul_pos (mul_pos C.earlyPos (sub_pos.mpr C.τh')) (sub_pos.mpr C.τm')).trans
    (C.radius_cancel hu)

def initialSlope (L : Twin.Pair) := 2*(C.τ-L.m)/L.val C.τ

theorem upperRate (hu : C.Upper hs L) :
    Rate C.τ (fun t => (C.S true true).eval t)
      (C.initialSlope L+2*(1/(C.τ-C.a))+2*(1/(C.τ-C.b))+2*(1/(C.τ-C.m))) := by
  have hl : Rate C.τ L.val (C.initialSlope L) := by
    unfold Rate initialSlope
    rw [mul_div_cancel₀ _ (C.center_pos hu).ne']
    exact L.deriv _
  have hd := (Rate.constant (t := C.τ) (C.scale true)).mul (((hl.mul
    (Rate.linear C.τa.ne).square).mul (Rate.linear C.τb.ne).square).mul
      (Rate.linear C.τm'.ne).square)
  rw [zero_add] at hd
  simp_rw [show ∀ t, (C.S true true).eval t = C.scale true *
    (L.val t*(C.a-t)^2*(C.b-t)^2*(C.m-t)^2) from fun t => by
      rw [hu,sub_sq_comm C.a t,sub_sq_comm C.b t,sub_sq_comm C.m t]
      rfl]
  exact hd

theorem widthRate :
    Rate C.τ (fun t => -(C.P.eval t*C.E.eval t))
      (1/(C.τ-C.r)+1/(C.τ-C.s)+1/(C.τ-C.h)+1/(C.τ-C.l)+Middle.slope C.E C.τ) := by
  have hd : Rate C.τ (fun t => C.E.eval t) (Middle.slope C.E C.τ) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (show 0 < C.E.eval C.τ from (C.width true).pos _ C.τp).ne']
    exact C.E.hasDerivAt _
  have hx := ((Rate.constant (t := C.τ) (-C.hi)).mul ((((Rate.linear C.τr.ne).mul
    (Rate.linear C.τs.ne)).mul (Rate.linear C.τh'.ne)).mul (Rate.linear C.τl.ne))).mul hd
  rw [zero_add] at hx
  simp_rw [C.high,← neg_mul]
  exact hx

end
end SPR.N9.Pole44.Chart
