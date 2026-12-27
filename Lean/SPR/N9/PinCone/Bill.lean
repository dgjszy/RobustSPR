import SPR.N9.PinCone.Strict
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# The bill of an arbitrary ordinary width belongs to the strict cone

The larger weak root lies beyond both terminal contacts. Split its
factor against the later contact. A single positive pole remains.
-/
namespace SPR.N9.PinCone
noncomputable section
open Set Polynomial

variable {r s p q l k : ℝ} {E : ℝ[X]}

theorem monomial (hs : 0 ≤ s) (i : ℕ) : Cone s p (fun t => t^i) := by
  induction i with
  | zero => simpa using (Cone.constant (s := s) (p := p) 1 zero_le_one)
  | succ i ih =>
    have ht : Cone s p (fun t => t) := by simpa using (Cone.linear (p := p) 0 hs)
    simpa only [pow_succ] using ih.mul ht

theorem ordinary (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ E.coeff i) :
    Cone s p (fun t => E.eval t) := by
  have hh (n : ℕ) : Cone s p (fun t => ∑ i ∈ Finset.range n, E.coeff i * t^i) := by
    induction n with
    | zero => simpa using (Cone.constant (s := s) (p := p) 0 le_rfl)
    | succ n ih =>
      simpa only [Finset.sum_range_succ] using
        ih.add ((Cone.constant _ (hc n)).mul (monomial hs n))
  simp_rw [eval_eq_sum_range]
  exact hh _

def bill (k r s l p q : ℝ) (E : ℝ[X]) (t : ℝ) :=
  k*(t-r)*(t-s)*(l-t)*E.eval t / ((p-t)*(q-t))^2

theorem strong (hs : 0 ≤ s) (hr : r ≤ s) (hk : 0 < k)
    (hpq : p ≤ q) (hql : q ≤ l) (hc : ∀ i, 0 ≤ E.coeff i)
    (he : ∀ t, 0 < t → 0 < E.eval t) :
    Strong s p (bill k r s l p q E) := by
  have u := (Cone.pole (s := s) q hpq)
  have a := ((Cone.constant (s := s) (p := p) 1 zero_le_one).add
    ((Cone.constant _ (sub_nonneg.mpr hql)).mul u))
  have b := (((Cone.constant (s := s) (p := p) k hk.le).mul
    (.linear r hr)).mul (.linear s le_rfl)).mul (ordinary hs hc)
  refine ⟨_,((b.mul a).mul u).mul (.pole p le_rfl),?_⟩
  intro t ht
  have h₁ := sub_pos.mpr (hr.trans_lt ht.1)
  have h₂ := sub_pos.mpr ht.1
  have h₃ := sub_pos.mpr ht.2
  have h₄ := sub_pos.mpr (ht.2.trans_le hpq)
  have h₅ := sub_nonneg.mpr hql
  have h₆ := he t (hs.trans_lt ht.1)
  constructor
  · positivity
  · unfold bill
    field_simp
    ring

end
end SPR.N9.PinCone
