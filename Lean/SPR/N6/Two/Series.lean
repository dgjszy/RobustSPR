import SPR.N6.Two.Certificate
import SPR.General.Constant.Margin
import SPR.General.Constant.Persistence

/-!
# A single sequence of solvable boxes with forced numerator bounds
-/

namespace SPR.N6.Two

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

open General.Constant

/-- Restrictions on all the higher coefficients can be fixed before choosing
the first extension. No signs are assumed of the weak numerator. -/
theorem series (hg : box.Solved) :
    ∃ R : ℝ, 0 < R ∧ ∀ u v : ℕ → ℝ, (∀ j, 0 < u j) → (∀ j, 0 < v j) →
      ∃ J : ∀ m : ℕ, RawBox (6 + m), J 0 = box ∧
       (∀ m, (J m).Stable ∧ (J m).Solved ∧
        (∀ i, (J m).lower i < (J m).upper i ↔ i.val = 1 ∨ i.val = 4) ∧
        ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ 6 + m →
          (∀ a, (J m).Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) →
          0 < b.coeff 0 ∧ ∀ i, b.coeff i < (if i ≤ 7 then R else u i) * b.coeff 0) ∧
       ∀ m, ∃ δ : ℝ, ∃ hd : 0 < δ, δ < v m ∧ J (m + 1) = (J m).extend δ hd := by
  obtain ⟨R,hr,he⟩ := impose rejects
  refine ⟨R,hr,fun u v hu hv ↦ ?_⟩
  obtain ⟨J,h₀,hp,hf⟩ := sequence stable hg (he u hu) hv
  have ht := General.Constant.positions (D := fun i ↦ i = 1 ∨ i = 4)
    (by intros; omega) h₀ positions (fun m ↦ by
      obtain ⟨δ,hd,_,hx⟩ := hf m
      exact ⟨δ,hd,hx⟩)
  refine ⟨J,h₀,fun m ↦ ?_,hf⟩
  obtain ⟨hs,hw,hn⟩ := hp m
  exact ⟨hs,hw,ht m,fun _ ↦ bounds hn hs⟩

end
end SPR.N6.Two
