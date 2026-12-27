import SPR.N8.Infinity.PositiveCover
import SPR.N8.Infinity.NegativeCover
import SPR.N8.Infinity.Signs
import SPR.N8.Infinity.RightCubic

/-!
# Exclusion of the two octic infinity words

In each sign of the quadratic center, a verified subdivision supplies
one label with all tests nonnegative. The same physical model forces
a negative value at that label. This includes the zero-center case.
-/

namespace SPR.N8

open Polynomial SPR.General

namespace Infinity.Tests

theorem impossible (M : Model) {neg : Bool} (t : Tree)
    (hp : t.pass neg domain = true) (hf : ∀ l, Fails M.chart neg l) : False := by
  obtain ⟨l,h⟩ := Tree.covers hp (in_domain M)
  obtain ⟨e,he,hn⟩ := hf l
  exact hn.not_ge (h e he)

theorem empty (M : Model) : False := by
  rcases le_total 0 M.n with hn | hn
  · apply impossible M positiveTree positive_checked
    rintro (_ | _ | _ | _ | _ | _ | _ | _)
    · exact nonnegative_C M hn
    · exact nonnegative_D M hn
    · exact nonnegative_L M
    · exact fixed_left M false
    · exact fixed_pair M false
    · exact probe_eight M false
    · exact probe_four M false
    · exact moving_R M false
  · apply impossible M negativeTree negative_checked
    rintro (_ | _ | _ | _ | _ | _ | _ | _)
    · exact nonpositive_C M
    · exact nonpositive_D M hn
    · exact nonpositive_L M hn
    · exact fixed_left M true
    · exact fixed_pair M true
    · exact probe_eight M true
    · exact probe_four M true
    · exact moving_R M true

end Infinity.Tests

/-- Both orientations and every allowed cut pair are impossible. -/
theorem no_infinity {K : Box 8} {b : ℝ[X]} {p q : ℕ}
    (S : FiniteSystem K b .infinity p q) : False := by
  obtain ⟨P⟩ := Infinity.physical_data S
  obtain ⟨M⟩ := P.model
  exact Infinity.Tests.empty M

/-- Remove the infinity branch directly on the witness of the initial reduction. -/
theorem no_infinity_witness {K : Box 8} (hw : ∀ j, K.lower j < K.upper j)
    (W : Witness K) (he : W.chart = .infinity) (hc : W.cuts ∈ infinityCuts) : False := by
  have S := FiniteSystem.of_witness W hw (.inr (.inl ⟨he,hw 0,hc⟩))
  rw [he] at S
  exact no_infinity S

end SPR.N8
