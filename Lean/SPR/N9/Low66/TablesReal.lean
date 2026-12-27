import SPR.N9.Low66.Tables

/-!
# Recover the two unscaled parameters including q equal to two fifths
-/
namespace SPR.N9.Low66
noncomputable section



open Set SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split

def axis (q u : ℝ) : ℕ → ℝ
  | 0 => q
  | _ => u

def fit (b : Bool) (x : ℝ) := (if b then 2+3*x else 2*x)/5

theorem nonneg (b : Bool) {q u x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (he : q = fit b x) : 0 ≤ test b q u := by
  have h (n : ℕ) : axis x u n ∈ Icc (0:ℝ) 1 := by
    cases n
    · exact hx
    exact hu
  have ht := Short66.cube (n := 2) (tables b) (axis x u) (fun j => (h j).1)
    (fun j _ => (h j).2)
  have hp : 0 ≤ value (axis x u) (stretched b) := by
    simpa only [Short66.pad,value,N,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero,mul_one] using ht
  unfold stretched at hp
  dsimp only at hp
  rw [change_spec 0 _ _ (axis q u) _ _ (by intro j hj;cases j;exact (hj rfl).elim;rfl)] at hp
  · have hh : 0 ≤ value (axis q u) (source b) :=
      nonneg_of_mul_nonneg_left hp (pow_pos (by norm_num [N,value]) _)
    cases b <;> exact hh
  cases b <;> norm_num [axis,value,N,fit] at he ⊢ <;> linarith only [he]

theorem small_test {q u : ℝ} (hq : 0 < q) (hl : 5*q ≤ 2) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ test false q u := nonneg false (x := 5*q/2)
      ⟨by positivity,by linarith only [hl]⟩ hu (by norm_num [fit];ring)

theorem big_test {q u : ℝ} (hq : q < 1) (hl : 2 ≤ 5*q) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ test true q u := nonneg true (x := (5*q-2)/3)
      ⟨by linarith only [hl],by linarith only [hq]⟩ hu (by norm_num [fit];ring)

end
end SPR.N9.Low66
