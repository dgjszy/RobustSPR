import SPR.N9.NewtonBound.Class
import SPR.N9.PinCone.Early

/-!
# Input with four ordinary powers and two repeated poles
-/
namespace SPR.N9.NewtonBound
noncomputable section
open Set Polynomial PinCone
variable {p q l k : ℝ} {E : ℝ[X]}

/-- Logarithmic cost of the two squared denominators. -/
def poles (p q t : ℝ) := 2 / (p - t) + 2 / (q - t)

theorem power (n : ℕ) : Form p n (fun _ => 0) (fun t => t ^ n) := by
  induction n with
  | zero => simpa using (Form.const (p := p) 1 zero_le_one)
  | succ n ih => simpa only [pow_succ'] using ih.times

theorem ordinary (hd : E.natDegree ≤ 4) (he : ∀ n, 0 ≤ E.coeff n) :
    Form p 4 (fun _ => 0) (fun t => E.eval t) := by
  have h (n : ℕ) (hn : n ≤ 5) :
      Form p 4 (fun _ => 0) (fun t => ∑ i ∈ Finset.range n, E.coeff i * t ^ i) := by
    induction n with
    | zero =>
      simpa using ((Form.const (p := p) 0 le_rfl).relax (m := 4) (by decide)
        (fun _ _ => le_rfl))
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih (by omega)).add (((power n).scale _ (he n)).relax (by omega)
        (fun _ _ => le_rfl))
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  exact h _ le_rfl

theorem prepare (hd : E.natDegree ≤ 4) (he : ∀ n, 0 ≤ E.coeff n)
    (hk : 0 < k) (hpq : p < q) (hql : q < l) :
    ∃ f, Form p 4 (poles p q) f ∧ ∀ t ∈ Ioo 0 p, f t = plain k l p q E t := by
  have h := (ordinary (p := p) hd he).scale _ hk.le
  have u := h.pole q hpq.le
  have v := h.relax le_rfl (u := fun t => 0 + 1 / (q - t)) (fun t ht =>
    le_add_of_nonneg_right (one_div_pos.mpr (sub_pos.mpr (ht.2.trans hpq))).le)
  have w := (((v.add (u.scale _ (sub_nonneg.mpr hql.le))).pole q hpq.le).pole p le_rfl).pole
    p le_rfl
  refine ⟨_, w.relax le_rfl ?_, ?_⟩
  · intro t _
    unfold poles
    exact le_of_eq (by ring)
  intro t ht
  have h₁ := sub_pos.mpr ht.2
  have h₂ := sub_pos.mpr (ht.2.trans hpq)
  unfold plain
  field_simp
  ring

end
end SPR.N9.NewtonBound
