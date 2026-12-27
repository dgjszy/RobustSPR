import SPR.General.Interface.Reflect

/-!
# An exact upper bound in arbitrary positive degree

Independence is used just once, to choose the minimum constant
and the maximum linear coefficient on the same denominator.
-/

namespace SPR.General.Interface

noncomputable section

open Polynomial WideBoxes RadiusBound

variable {n : ℕ} {K : RawBox n} {a d f : ℝ[X]}

/-- The paired extreme coefficients occur on one actual source. -/
theorem corner (K : RawBox n) (hn : 0 < n) :
    ∃ a : ℝ[X], K.Contains a ∧ a.coeff 0 = K.lower 0 ∧
      a.coeff 1 = K.upper ⟨1, by omega⟩ := by
  let v : Fin (n + 1) → ℝ := fun i ↦ if i.val = 0 then K.lower i else K.upper i
  have hv (i) : K.lower i ≤ v i ∧ v i ≤ K.upper i := by
    unfold v
    split <;> exact (by constructor <;> first | exact K.ordered i | exact le_rfl)
  refine ⟨_, K.contains_polynomial v hv, ?_, ?_⟩
  · simpa [v] using polynomial_coeff v (0 : Fin (n + 1))
  · simpa [v] using! polynomial_coeff v (⟨1, by omega⟩ : Fin (n + 1))

/-- Every extra-degree strict numerator satisfies the shared ratio bound. -/
theorem bound (hn : 0 < n) (hd : f.natDegree ≤ n + 1)
    (hf : ∀ b, K.flip.Contains b → ∀ w : ℝ, 0 < ratioRe b f w) :
    f.coeff (n + 1) * K.upper ⟨1, by omega⟩ ≤ f.coeff n * K.lower 0 := by
  obtain ⟨a, ha, h₀, h₁⟩ := corner K hn
  have h := zero_bound (a := a) (fun _ hw ↦ read hd hf ha hw)
  rwa [coeff_divX, coeff_reflect, revAt_le (by omega : 0 + 1 ≤ n + 1),
    show n + 1 - (0 + 1) = n by omega, h₀, h₁] at h

theorem inverted (hd : f.natDegree ≤ n + 1)
    (hf : ∀ b, K.flip.Contains b → ∀ w : ℝ, 0 < ratioRe b f w) :
    ∃ g : ℝ[X], g.natDegree = n ∧ 0 < g.coeff n ∧ g.coeff 0 = f.coeff n ∧
      ∀ a, K.Contains a → ∀ w : ℝ, w ≠ 0 → 0 < adjusted a g (f.coeff (n + 1)) w := by
  have ha := K.flip.contains_polynomial K.flip.lower (fun i ↦ ⟨le_rfl, K.flip.ordered i⟩)
  have hp := RawBox.zero_pos ha (hf _ ha 0)
  have hx : (reflect (n + 1) f).natDegree = n + 1 := RawBox.reflected_degree hd hp.ne'
  refine ⟨(reflect (n + 1) f).divX, ?_, ?_, ?_, fun _ ha _ hw ↦ read hd hf ha hw⟩
  · rw [natDegree_divX_eq_natDegree_tsub_one, hx, Nat.add_sub_cancel]
  · rw [coeff_divX, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact hp
  · rw [coeff_divX, coeff_reflect, revAt_le (by omega : 0 + 1 ≤ n + 1),
      show n + 1 - (0 + 1) = n by omega]

/-- The zero-frequency inequality alone bounds the strictly usable ratio. -/
theorem strict_bound (hn : 0 < n) (hd : d.coeff 0 = 1) {r : ℝ}
    (hf : ∀ a, K.Contains a → ∀ w : ℝ, 0 < adjusted a d r w) :
    r * K.upper ⟨1, by omega⟩ < K.lower 0 := by
  obtain ⟨a, ha, h₀, h₁⟩ := corner K hn
  have h := hf a ha 0
  rwa [at_zero, hd, one_mul, h₀, h₁, sub_pos] at h

end
end SPR.General.Interface
