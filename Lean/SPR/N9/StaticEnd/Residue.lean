import SPR.N9.StaticEnd.Principal

/-!
# Diagonalization at the four actual roots

For any real root r of the retained quartic, its quotient by X−r
represents evaluation at r under the same Hankel form. No matrix
factorization or normalization of the true endpoints is involved.
-/
namespace SPR.N9.StaticEnd.Grid
noncomputable section
open Polynomial SPR.General
variable {L : Grid} {F G U V : ℝ[X]} {r s : ℝ}

def nodal (L : Grid) (r : ℝ) := ∏ i, (r - L.t i)

private theorem interpolate (p : ℝ[X]) (hd : p.natDegree ≤ 8) (hn : ∀ i, r ≠ L.t i) :
    p.eval r = L.nodal r * ∑ i, (L.den i)⁻¹ * (r - L.t i)⁻¹ * p.eval (L.t i) := by
  have he : p.degree < (Finset.univ : Finset (Fin 10)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < 10 by omega))
  have hh := congrArg (eval r) (Lagrange.eq_interpolate L.ordered.injective.injOn he)
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => hn i), Lagrange.eval_nodal] at hh
  simp only [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal] at hh
  exact hh

namespace Fits
variable (H : L.Fits F G)
include H

theorem off (hr : G = (X - C r) * U) (i : Fin 10) : r ≠ L.t i := by
  intro he
  apply (H.regular i).2
  rw [hr, he, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

private theorem factor_term (hr : G = (X - C r) * U) (i : Fin 10) (p : ℝ[X]) :
    (L.den i)⁻¹ * (r - L.t i)⁻¹ * (F * p).eval (L.t i) =
      L.mass U i * L.b i * p.eval (L.t i) := by
  have h := H.eq i
  rw [hr, eval_mul, eval_sub, eval_X, eval_C] at h
  have hn := sub_ne_zero.mpr (H.off hr i)
  have ha := (H.regular i).1
  have hd := L.nz i
  rw [eval_mul, mass]
  field_simp
  linear_combination p.eval (L.t i) * h

theorem represent (hr : G = (X - C r) * U) {p : ℝ[X]} (hd : p.natDegree ≤ 4) :
    L.nodal r * L.form U p = F.eval r * p.eval r := by
  have h := interpolate (F * p) (natDegree_mul_le.trans (Nat.add_le_add H.degreeF hd))
    (H.off hr)
  simp_rw [H.factor_term hr] at h
  rw [eval_mul] at h
  exact h.symm

theorem orthogonal (hr : G = (X - C r) * U) (hs : G = (X - C s) * V)
    (hne : r ≠ s) (hd : V.natDegree ≤ 4) : L.form U V = 0 := by
  have h := congrArg (eval r) (hr.symm.trans hs)
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at h
  have hv := (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hne)
  have hm := H.represent hr hd
  rw [hv, mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (H.off hr i))

theorem diagonal (hr : G = (X - C r) * U) (hd : U.natDegree ≤ 4) :
    L.nodal r * L.form U U = F.eval r * G.derivative.eval r := by
  have he : G.derivative.eval r = U.eval r := by
    rw [hr]
    simp
  rw [he]
  exact H.represent hr hd

end Fits
end
end SPR.N9.StaticEnd.Grid
