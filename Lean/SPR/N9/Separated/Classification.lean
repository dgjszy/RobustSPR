import SPR.N9.Separated.Negative
import SPR.N9.Separated.Certificate
import SPR.N9.Separated.Outer
import SPR.N9.Separated.Sandwich
import SPR.General.Witness.Frontier

/-!
# Exact support classification for separated nonic boxes
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

/-- With the endpoints fixed, physical failure at arbitrarily small scales. -/
def Recurs (K : RawBox 9) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ h : ℝ, ∃ hp : 0 < h, h < δ ∧
    (family K hp).Stable ∧ ¬ (family K hp).Solved

/-- A template which excludes all weak directions at all small scales. -/
def Persists (K : RawBox 9) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ∀ hp : 0 < h, h < δ →
    (family K hp).Stable ∧ (family K hp).NegativeTests

theorem Persists.recurs (h : Persists K) : Recurs K := by
  obtain ⟨δ,hδ,hf⟩ := h
  intro ε hε
  obtain ⟨r,hr,ht⟩ := exists_between (lt_min hδ hε)
  obtain ⟨hs,hn⟩ := hf r hr (lt_min_iff.mp ht).1
  exact ⟨r,hr,(lt_min_iff.mp ht).2,hs,fun hg ↦ Witness.not_tests hs hg hn⟩

theorem realizes {S : Finset (Fin 10)} (hs : core ⊆ S) :
    support (sample S) = S ∧ (low (sample S)).Stable ∧ (high (sample S)).Stable ∧
      Persists (sample S) := by
  have hl := (left_between S).stable safe
  have hh : (high (sample S)).Stable := by
    have he := (right_between S).stable safe
    rw [flip_low] at he
    simpa using RawBox.stable_flip he
  refine ⟨sample_support hs,hl,hh,?_⟩
  obtain ⟨δ,hδ,hd⟩ := stable hl hh
  obtain ⟨ε,hε,he⟩ := strong ((left_between S).hard hard) ((right_between S).hard hard)
  exact ⟨min δ ε,lt_min hδ hε,fun h hp ht ↦
    ⟨hd h hp (lt_min_iff.mp ht).1,he h hp (lt_min_iff.mp ht).2⟩⟩

/-- Even failures along a sequence tending to zero require all six positions. -/
theorem required (hv : ∀ L : RawBox 5, L.Stable → L.Solved)
    (hl : (low K).Stable) (hh : (high K).Stable) (hf : Recurs K) : core ⊆ support K := by
  by_contra hm
  obtain ⟨δ,hδ,hg⟩ := missing hv hl hh hm
  obtain ⟨h,hp,ht,_,hn⟩ := hf δ hδ
  exact hn (hg h hp ht)

end
end SPR.N9.Separated
