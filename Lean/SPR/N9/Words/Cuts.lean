import SPR.N9.Words.Pattern

/-!
# Three cuts suffice for the ten-slot chart

Each cut is the first attainment of one level of the nondecreasing
excess. A missing level is represented by the sentinel ten.
-/

namespace SPR.N9.Chart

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

private theorem level_le {d : Fin 10 → ℕ} {p q a b : ℕ} (hp : p ≤ 10) (hab : a ≤ b)
    (h₁ : ∀ i : Fin 10, a ≤ d i ↔ p ≤ i.val)
    (h₂ : ∀ i : Fin 10, b ≤ d i ↔ q ≤ i.val) : p ≤ q := by
  by_cases h : q < 10
  · let i : Fin 10 := ⟨q,h⟩
    exact (h₁ i).mp (hab.trans ((h₂ i).mpr le_rfl))
  · omega

theorem Ordered.cuts {k : Chart} {f : Fin 10 → ℕ} (h : k.Ordered f) :
    ∃ p q r, k.Legal p q r ∧ ∀ i : Fin 10, f i = k.cell p q r i := by
  let d (i : Fin 10) := f i - k.base i
  have hm : Monotone d := by
    intro i j hij
    have := h.increases hij
    dsimp [d]
    omega
  obtain ⟨p,hp,h₁⟩ := threshold hm 1
  obtain ⟨q,hq,h₂⟩ := threshold hm 2
  obtain ⟨r,hr,h₃⟩ := threshold hm 3
  have hpq := level_le hp (by decide : 1 ≤ 2) h₁ h₂
  have hqr := level_le hq (by decide : 2 ≤ 3) h₂ h₃
  have hb (i : Fin 10) : d i ≤ k.allowance := by
    have := h.bounds i
    dsimp [d]
    omega
  have hx (hk : k ≠ positive) : r = 10 := by
    by_contra he
    have hl : 3 ≤ d 9 := (h₃ 9).mpr (show r ≤ 9 by omega)
    have hu := hb 9
    rw [allowance,if_neg hk] at hu
    omega
  refine ⟨p,q,r,⟨hpq,hqr,hr,hx,?_,?_⟩,?_⟩
  · intro hz
    have hlo := h.left hz
    have hd : d 0 = 0 := by
      cases k <;> simp [zero] at hz <;> simp [d,hlo,base]
    have ht : ¬ p ≤ 0 := mt (h₁ 0).mpr (by rw [hd]; decide)
    omega
  · intro ht
    have hhi := h.right ht
    have hd : d 9 = 2 := by
      cases k <;> simp [top] at ht <;> norm_num [d,hhi,base]
    have hq' : q ≤ 9 := (h₂ 9).mp hd.ge
    omega
  · intro i
    have hu := (hb i).trans (show k.allowance ≤ 3 by unfold allowance; split <;> decide)
    have hl := (h.bounds i).1
    simp only [cell,← h₁ i,← h₂ i,← h₃ i]
    dsimp only [d] at hu ⊢
    split_ifs <;> omega

end SPR.N9.Chart

