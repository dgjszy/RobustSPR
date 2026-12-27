import SPR.N9.StaticEnd.Circuit
import SPR.N9.StaticEnd.Order

/-!
# Inserting the missing endpoint as an actual zero argument

The simultaneous minus sign on the two trial blocks restores the
orientation after the first row is inserted.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial Shift Bands
variable {D : Data} {rev : Bool}

theorem marked {i : Fin 9} {t : ℝ} (h : D.Valid)
    (hm : Mark D (decide (i.val % 2 = 0)) t) :
    hit D.A (-(X * D.P false)) (-D.P true) i.succ.val t := by
  obtain ⟨r,a,h₁,h₂,rfl⟩ := hm
  refine ⟨choice false r, choice true r, ?_, ?_⟩
  · have he := a.balance_row _ _ rfl rfl
    simp only [eval_mul] at he
    simp only [eval_neg, eval_mul, eval_X]
    linear_combination -a.t * he
  have hs := orientation h a h₁ h₂
  rw [eval_neg, mul_neg ((D.A false _).eval _), neg_neg, Fin.val_succ,
    pow_succ, mul_assoc, neg_one_mul]
  have hp {b : Bool} {u : ℝ} (hu : Signed b u) :
      0 < (if b then (1 : ℝ) else -1) * u := by
    cases b
    · rw [if_neg (by decide), neg_one_mul]
      exact neg_pos.mpr hu
    rw [if_pos rfl, one_mul]
    exact hu
  have he : (-1 : ℝ) ^ i.val = (if decide (i.val % 2 = 0) then (1 : ℝ) else -1) := by
    fin_cases i <;> norm_num
  rw [he]
  exact hp hs

theorem first (h : D.Valid) : hit D.A (-(X * D.P false)) (-D.P true) 0 0 := by
  refine ⟨false, false, by simp, ?_⟩
  simp only [eval_neg, mul_neg, neg_neg, pow_zero, one_mul]
  apply mul_pos (start_pos h _ _)
  rw [h.hi_eval]
  simp only [zero_sub]
  have hn (i : ℕ) (hi : 2 ≤ i) (hj : i ≤ 8) := neg_neg_of_pos (h.wpos i hi hj)
  exact mul_pos h.lead (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (hn 2 (by decide) (by decide)) (hn 4 (by decide) (by decide)))
    (hn 6 (by decide) (by decide))) (hn 8 (by decide) (by decide)))

theorem insert_at (h : D.Valid) {t : Fin 9 → ℝ} (hn : exactNine D t)
    (M : Pack) (ha : M.axes rev = D.A) :
    ∃ C : Circuit, C.M = M ∧ C.rev = rev ∧ C.t = Fin.cons 0 t ∧
      C.F = -(X * D.P false) ∧ C.G = -D.P true := by
  obtain ⟨hm,ht⟩ := hn
  let x : Fin 10 → ℝ := Fin.cons 0 t
  have h₁ : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨_,a,_,_,e⟩ := ht 0
      change 0 < t 0
      exact e ▸ a.pos
    | succ i => exact hm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hf : (-(X * D.P false)).natDegree ≤ 4 := by
    rw [natDegree_neg]
    exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le h.lo)
  have hg : (-D.P true).natDegree ≤ 4 := by rw [natDegree_neg]; exact h.hi
  have he (i : Fin 10) : hit (M.axes rev) (-(X * D.P false)) (-D.P true) i.val (x i) := by
    rw [ha]
    cases i using Fin.cases with
    | zero => exact first h
    | succ i => exact marked h (ht i)
  exact ⟨⟨M,rev,_,_,x,hf,hg,h₁,le_rfl,he⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem insert (h : D.Valid) (hn : Nine D) (M : Pack) (ha : M.axes rev = D.A) :
    ∃ C : Circuit, C.M = M ∧ C.rev = rev ∧ C.t 0 = 0 ∧
      C.F = -(X * D.P false) ∧ C.G = -D.P true := by
  obtain ⟨t,hn⟩ := hn
  obtain ⟨C,h₁,h₂,he,hr⟩ := insert_at h (t := t) hn M ha
  exact ⟨C,h₁,h₂,by rw [he]; rfl,hr⟩

end
end SPR.N9.StaticEnd
