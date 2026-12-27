import SPR.N9.TripleLine.Dual

/-!
# Uniqueness from the true data alone

The difference between two normalized candidates for either column
has degree at most two in both entries. Its determinant with either
column still vanishes at the six Hermite conditions. This bypasses
a six-by-six determinant expansion.
-/
namespace SPR.N9.TripleLine
noncomputable section
open Polynomial SPR.General.RadiusBound

variable {a : Fin 3 → ℝ} {H F U W P B X₀ V : ℝ[X]}

def fits (a : Fin 3 → ℝ) (F H U W : ℝ[X]) : Prop := square a ∣ U * F - W * H

theorem fits.sub {U' W' : ℝ[X]} (f : fits a F H U W) (g : fits a F H U' W') :
    fits a F H (U-U') (W-W') := by
  unfold fits
  rw [show (U-U')*F-(W-W')*H = (U*F-W*H)-(U'*F-W'*H) by ring]
  exact dvd_sub f g

theorem zero_det (hi : Function.Injective a) (hh : ∀ i, H.eval (a i) ≠ 0)
    (pd : P.natDegree ≤ 3) (bd : B.natDegree ≤ 3)
    (hu : U.natDegree ≤ 2) (hw : W.natDegree ≤ 2)
    (f : fits a F H P B) (g : fits a F H U W) : P * W - B * U = 0 := by
  have hd : square a ∣ P*W-B*U := by
    apply cancel_square hi hh
    rw [show H*(P*W-B*U) = U*(P*F-B*H)-P*(U*F-W*H) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_right g _)
  have hl : (P*W-B*U).natDegree ≤ 3+2 :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add pd hw))
      (natDegree_mul_le.trans (Nat.add_le_add bd hu)))
  by_contra hn
  have hk := (natDegree_le_of_dvd hd hn).trans hl
  rw [square_deg] at hk
  exact (by decide : ¬ 6 ≤ 3+2) hk

structure Basis (a : Fin 3 → ℝ) (F H P B R D : ℝ[X]) : Prop where
  lp : P.natDegree ≤ 3
  lb : B.natDegree ≤ 2
  rr : R.natDegree ≤ 2
  rd : D.natDegree ≤ 3
  pl : P.coeff 3 = 1
  dl : D.coeff 3 = 1
  left : fits a F H P B
  right : fits a F H R D
  det : P*D-B*R = square a

namespace Basis
variable {R D : ℝ[X]} (M : Basis a F H P B R D)
include M

theorem no_quadratic (hi : Function.Injective a) (hh : ∀ i, H.eval (a i) ≠ 0)
    (hu : U.natDegree ≤ 2) (hw : W.natDegree ≤ 2) (g : fits a F H U W) :
    U = 0 ∧ W = 0 := by
  have l := zero_det hi hh M.lp (M.lb.trans (by decide)) hu hw M.left g
  have r := zero_det hi hh (M.rr.trans (by decide)) M.rd hu hw M.right g
  have hn : square a ≠ 0 := pow_ne_zero _ (nodeProduct_monic a).ne_zero
  constructor
  · apply (mul_eq_zero.mp (show square a * U = 0 by
      linear_combination R * l - P * r - U * M.det)).resolve_left hn
  · apply (mul_eq_zero.mp (show square a * W = 0 by
      linear_combination D * l - B * r - W * M.det)).resolve_left hn

theorem unique (hi : Function.Injective a) (hh : ∀ i, H.eval (a i) ≠ 0)
    {P' B' R' D' : ℝ[X]} (N : Basis a F H P' B' R' D') :
    P = P' ∧ B = B' ∧ R = R' ∧ D = D' := by
  have hp : (P-P').natDegree ≤ 2 := lower_deg
    ((natDegree_sub_le _ _).trans (max_le M.lp N.lp)) (by rw [coeff_sub,M.pl,N.pl,sub_self])
  have hd : (D-D').natDegree ≤ 2 := lower_deg
    ((natDegree_sub_le _ _).trans (max_le M.rd N.rd)) (by rw [coeff_sub,M.dl,N.dl,sub_self])
  have l := M.no_quadratic hi hh hp ((natDegree_sub_le _ _).trans (max_le M.lb N.lb))
    (M.left.sub N.left)
  have r := M.no_quadratic hi hh ((natDegree_sub_le _ _).trans (max_le M.rr N.rr)) hd
    (M.right.sub N.right)
  exact ⟨sub_eq_zero.mp l.1,sub_eq_zero.mp l.2,sub_eq_zero.mp r.1,sub_eq_zero.mp r.2⟩

end Basis
end
end SPR.N9.TripleLine
