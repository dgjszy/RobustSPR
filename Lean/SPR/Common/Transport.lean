import SPR.General.Boxes

/-!
# Transport of monic coefficient boxes

An order-specific representation may list coefficients in descending order.
Once its range, polynomial and interval predicates are identified, both stability
and the single all-frequency numerator transfer along the same map.
-/

namespace SPR.General

open Polynomial

/-- Transfer a synthesis proof for a concrete encoding of one independent box.
The encoding need not be injective, and no interval needs positive width. -/
theorem transport_monic {n : ℕ} {α : Type*} (K : Box n) (hs : K.Stable)
    (encode : (Fin n → ℝ) → α) (poly : α → ℝ[X]) (mem : α → Prop)
    (onto : Function.Surjective encode)
    (repr_poly : ∀ c, poly (encode c) = monicPoly c)
    (repr_mem : ∀ c, mem (encode c) ↔ ∀ i, K.lower i ≤ c i ∧ c i ≤ K.upper i)
    (solve : (∀ x, mem x → IsHurwitz (poly x)) →
      ∃ b : ℝ[X], b.natDegree = n ∧ ∀ x, mem x → ∀ w : ℝ,
        0 < (eval (Complex.I * (w : ℂ)) (b.map (algebraMap ℝ ℂ)) /
          eval (Complex.I * (w : ℂ)) ((poly x).map (algebraMap ℝ ℂ))).re) :
    ∃ b : ℝ[X], b.natDegree = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  have stable : ∀ x, mem x → IsHurwitz (poly x) := by
    intro x hx
    obtain ⟨c, rfl⟩ := onto x
    rw [repr_poly]
    exact hs _ (K.contains_monicPoly c ((repr_mem c).mp hx))
  obtain ⟨b, hd, hb⟩ := solve stable
  refine ⟨b, hd, fun a ha w ↦ ?_⟩
  have hp := hb _ ((repr_mem (fun i ↦ a.coeff i)).mpr ha.2.2) w
  rw [repr_poly, ← eq_monicPoly_of_monic ha.1 ha.2.1, eval_map, eval_map] at hp
  exact hp

end SPR.General
