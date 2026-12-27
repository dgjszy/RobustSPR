import SPR.N9.Bend.Origin

/-!
# Using the normalized third-region square and the first two contacts simultaneously
-/

namespace SPR.N9.Bend

noncomputable section



namespace Shape

variable (P : Shape)


theorem block (q : ℝ) (e f : Fin 5 → ℝ) (hp : 0 < q)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i)
    (hz : ∀ t, t = 0 ∨ t = P.y →
      q * P.A t - ((∑ i, e i * P.E i t) + ∑ i, f i * P.F i t) = 0)
    (hw : IsLocalMin (fun t => q * P.A t - ((∑ i, e i * P.E i t) + ∑ i, f i * P.F i t)) 0)
    (hx : (∑ i, e i * P.E i (-P.x)) ≤ q * P.A (-P.x)) : False := by
  have h₀ : (∑ i, e i) + ∑ i, f i = q := by
    have h := (sub_eq_zero.mp (hz 0 (.inl rfl))).symm
    simpa only [P.unit_A.value,(P.unit_E _).value,(P.unit_F _).value,mul_one] using h
  have hu : HasDerivAt (fun t => ∑ i, e i * P.E i t) (∑ i, e i * P.e₁ i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (P.unit_E _).slope.const_mul (e i))
  have hv : HasDerivAt (fun t => ∑ i, f i * P.F i t) (∑ i, f i * P.f₁ i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (P.unit_F _).slope.const_mul (f i))
  have hs := hw.hasDerivAt_eq_zero ((P.unit_A.slope.const_mul q).sub (hu.add hv))
  exact Tickets.impossible (P := P) (q := q) (e := e) (f := f)
    ⟨hp,he,hf,h₀,(sub_eq_zero.mp hs).symm,(sub_eq_zero.mp (hz _ (.inr rfl))).symm,hx⟩

end Shape

end
end SPR.N9.Bend

