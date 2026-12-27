import SPR.N9.FreeDomain.Extent

/-!
# The four sufficient distance alternatives, with strict open upper faces
-/

noncomputable section
namespace SPR.N9.FreeDomain

open FreeTable

/-- Use the next interval at a common endpoint. -/
def Band (C a : ℝ) : Zone → Prop
  | .small => 1 ≤ C ∧ C < 9 / 4
  | .large => 9 / 4 ≤ C
  | .short => 13 / 20 ≤ C ∧ C < 6 / 5 ∧ a < 1 / 8
  | .middle => (6 / 5 ≤ C ∧ C < 3 / 2 ∧ a < 1 / 4) ∨
    (3 / 2 ≤ C ∧ C < 9 / 4 ∧ a < 1 / 3)

theorem AllPages.locate {s : Tier} {C a : ℝ} {q : Zone} (h : AllPages s)
    (ha : 0 < a) (hu : a < 1) (hb : Band C a q) :
    Located s q C a := by
  cases q with
  | small =>
    obtain ⟨h₁,h₂⟩ := hb
    refine ⟨small,rfl,h.sm,?_⟩
    constructor <;> norm_num [small] <;> linarith
  | large =>
    change 9 / 4 ≤ C at hb
    rcases lt_or_ge C 4 with h₁ | h₁
    · refine ⟨large,rfl,h.lg,?_⟩
      constructor <;> norm_num [large] <;> linarith
    exact h.infinity h₁ ha.le hu
  | short =>
    obtain ⟨h₁,h₂,h₃⟩ := hb
    refine ⟨short,rfl,h.sh,?_⟩
    constructor <;> norm_num [short] <;> linarith
  | middle =>
    rcases hb with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · refine ⟨first,rfl,h.mid,?_⟩
      constructor <;> norm_num [first] <;> linarith
    · refine ⟨last,rfl,h.upper,?_⟩
      constructor <;> norm_num [last] <;> linarith


end SPR.N9.FreeDomain
end
