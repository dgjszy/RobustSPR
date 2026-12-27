import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Five phase charts and two cuts

The first height alternates along the rows. A transition from positive to negative
forces the weak cell to increase. After subtracting these compulsory increases
only a nondecreasing sequence with values in {0,1,2} remains. Its two cuts specify
the entire word. In the double endpoint case its second cut is always at the end.
-/

namespace SPR.N8

/-- With both weak ends active we use the physical zero row and retain the
degree drop at infinity. Without either end we distinguish the two orientations. -/
inductive PhaseChart
  | positive
  | negative
  | infinity
  | origin
  | both
  deriving DecidableEq, Repr

namespace PhaseChart

/-- Number of selected positive finite contacts. -/
def rows : PhaseChart → ℕ
  | .positive | .negative => 9
  | _ => 8

/-- Number of omitted initial quadrants and position of the first finite row. -/
def offset : PhaseChart → ℕ
  | .origin | .both => 1
  | _ => 0

/-- Loss of the leading weak coefficient. -/
def dropTop : PhaseChart → ℕ
  | .infinity | .both => 1
  | _ => 0

/-- Height sign at the zero-based interior index. -/
def up (k : PhaseChart) (i : ℕ) : Bool := (k != .negative) == (i % 2 == 0)

/-- Minimal weak cell after all forced transitions. -/
def base (k : PhaseChart) (i : ℕ) : ℕ :=
  k.offset + if k = .negative then 1 + i / 2 else (i + 1) / 2

/-- Residual allowance for additional cell increases. -/
def allowance (k : PhaseChart) : ℕ := if k = .both then 1 else 2

/-- The two thresholds mark the first indices with excess one and two.
An unused threshold is equal to the number of rows. -/
def cell (k : PhaseChart) (p q i : ℕ) : ℕ :=
  k.base i + (if p ≤ i then 1 else 0) + (if q ≤ i then 1 else 0)

/-- Legal cut pairs include coincident thresholds. -/
def Legal (k : PhaseChart) (p q : ℕ) : Prop :=
  p ≤ q ∧ q ≤ k.rows ∧ (k = .both → q = k.rows)

instance (k : PhaseChart) (p q : ℕ) : Decidable (k.Legal p q) := by
  unfold Legal
  infer_instance

/-- Embedding back into the nine physical rows. -/
def rowIndex (k : PhaseChart) (i : Fin k.rows) : Fin 9 :=
  ⟨k.offset + i.val, by
    have h := i.isLt
    cases k <;> simp only [rows, offset] at * <;> omega⟩

theorem rowIndex_strictMono (k : PhaseChart) : StrictMono k.rowIndex :=
  fun _ _ h ↦ Nat.add_lt_add_left h _

/-- Constraints from monotonicity of the weak phase, contact height,
and the interlaced true root bands. -/
structure Admissible (k : PhaseChart) (r s : Fin k.rows → ℕ) : Prop where
  weak_mono : Monotone r
  weak_range : ∀ i, k.offset ≤ r i ∧ r i + k.dropTop < 8
  true_range : ∀ i, s i < 8
  step : ∀ i : Fin k.rows, if k.up i then s i = r i + 1 else r i = s i + 1
  bands : ∀ i j, i < j → s i ≤ s j + 1

variable {k : PhaseChart} {r s : Fin k.rows → ℕ}

private theorem base_step (k : PhaseChart) (i : ℕ) :
    k.base (i+1) = k.base i + if k.up i then 1 else 0 := by
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with h | h <;> cases k <;> simp [base, up, offset, h] <;> omega

private theorem up_step (k : PhaseChart) (i : ℕ) : k.up (i+1) = !k.up i := by
  by_cases h : i % 2 = 0
  · have hh : (i + 1) % 2 = 1 := by omega
    simp [up, h, hh]
  · have hh : (i + 1) % 2 = 0 := by omega
    have hh₁ : i % 2 = 1 := by omega
    simp [up, hh₁, hh]

/-- Adjacent compulsory increases propagate through every interval of indices. -/
theorem Admissible.increases (H : k.Admissible r s) {i j : Fin k.rows} (h : i ≤ j) :
    r i + k.base j ≤ r j + k.base i := by
  have aux : ∀ a b : Fin k.rows, (b : ℕ) = (a : ℕ) + 1 →
      r a + k.base b ≤ r b + k.base a := by
    intro a b hsucc
    have hab : a < b := Fin.lt_def.mpr (by omega)
    have hm := H.weak_mono hab.le
    have hd := H.bands a b hab
    have ha := H.step a
    have hb := H.step b
    rw [hsucc, up_step] at hb
    rw [hsucc, base_step]
    cases hval : k.up a <;> simp only [hval, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_true, if_false] at * <;> omega
  let f (i : Fin k.rows) := (r i : ℤ) - k.base i
  have mono {n : ℕ} (g : Fin n → ℤ)
      (hstep : ∀ a b : Fin n, b.val = a.val + 1 → g a ≤ g b) : Monotone g := by
    cases n with
    | zero => exact fun a ↦ Fin.elim0 a
    | succ n => exact Fin.monotone_iff_le_succ.mpr (fun t ↦ hstep _ _ rfl)
  have hm : Monotone f := by
    apply mono
    intro a b hab
    have := aux a b hab
    dsimp only [f]
    omega
  have hdiff := hm h
  dsimp only [f] at hdiff
  omega

/-- Both the forced prefix and the possible suffix are imposed before
enumerating any cuts. -/
theorem Admissible.bounds (H : k.Admissible r s) (i : Fin k.rows) :
    k.base i ≤ r i ∧ r i ≤ k.base i + k.allowance := by
  let f : Fin k.rows := ⟨0, by cases k <;> decide⟩
  let l : Fin k.rows := ⟨k.rows - 1, by cases k <;> decide⟩
  have hf : f ≤ i := Nat.zero_le _
  have hl : i ≤ l := Fin.le_def.mpr (by dsimp [l]; omega)
  have hlo := H.increases hf
  have hhi := H.increases hl
  have bf : k.base f ≤ r f := by
    have h := (H.weak_range f).1
    have hs := H.step f
    cases k <;> simp +decide [base, offset, up, f] at h hs ⊢ <;> omega
  have bl : r l ≤ k.base l + k.allowance := by
    have h := (H.weak_range l).2
    have hs := H.step l
    have ht := H.true_range l
    cases k <;> simp +decide [base, offset, dropTop, up, l, rows, allowance] at h hs ht ⊢ <;> omega
  omega

private theorem threshold {n : ℕ} {d : Fin n → ℕ} (hm : Monotone d) (a : ℕ) :
    ∃ p ≤ n, ∀ i : Fin n, a ≤ d i ↔ p ≤ i.val := by
  classical
  let I := Finset.univ.filter (fun i ↦ a ≤ d i)
  by_cases h : I.Nonempty
  · let j := I.min' h
    refine ⟨j.val, j.isLt.le, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
    · exact I.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · exact ((Finset.mem_filter.mp (I.min'_mem h)).2).trans (hm (Fin.le_def.mpr hi))
  · refine ⟨n, le_rfl, fun i ↦ iff_of_false (fun hi ↦ ?_) i.isLt.not_ge⟩
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

/-- Every admissible physical word occurs among the two-cut possibilities. -/
theorem Admissible.exists_cuts (H : k.Admissible r s) :
    ∃ p q, k.Legal p q ∧ ∀ i : Fin k.rows, r i = k.cell p q i := by
  let d (i : Fin k.rows) := r i - k.base i
  have hm : Monotone d := by
    intro i j hij
    have := H.increases hij
    dsimp [d]
    omega
  obtain ⟨p, hp, h₁⟩ := threshold hm 1
  obtain ⟨q, hq, h₂⟩ := threshold hm 2
  have hb (i : Fin k.rows) : d i ≤ k.allowance := by
    have := H.bounds i
    dsimp [d]
    omega
  refine ⟨p, q, ⟨?_, hq, ?_⟩, ?_⟩
  · by_cases h : q < k.rows
    · let j : Fin k.rows := ⟨q, h⟩
      exact (h₁ j).mp ((by decide : 1 ≤ 2).trans ((h₂ j).mpr le_rfl))
    · omega
  · intro he
    by_contra hne
    let j : Fin k.rows := ⟨q, lt_of_le_of_ne hq hne⟩
    have h := (h₂ j).mpr le_rfl
    have h' := hb j
    rw [allowance, if_pos he] at h'
    omega
  · intro i
    have h := H.bounds i
    have hmax : k.allowance ≤ 2 := by cases k <;> decide
    have ha := h₁ i
    have hc := h₂ i
    dsimp only [d] at ha hc
    unfold cell
    split_ifs <;> omega

end PhaseChart
end SPR.N8
