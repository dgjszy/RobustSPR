import SPR.N9.Menu66.Good

/-!
# Closed charts and their return to the physical pole
-/
namespace SPR.N9.Menu66
noncomputable section

open Set SPR.N6.Tail.ExprValue Cross.Cone Cross.Split

def axis (q s z b : ℝ) : ℕ → ℝ
  | 0 => q
  | 1 => s
  | 2 => z
  | _ => b

def Fits (big : Bool) (q : ℝ) := if big then 1 ≤ 2*q else 2*q ≤ 1

theorem box (big h j : Bool) {q s z b : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hf : Fits big q)
    (hs : s ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    0 ≤ (chart big h q s z b).main j := by
  let x := if big then 2*q-1 else 2*q
  have hu : x ∈ Icc (0:ℝ) 1 := by
    cases big <;> simp only [x,Fits,Bool.false_eq_true,if_false,if_true] at hf ⊢ <;>
      constructor <;> linarith only [hq.1,hq.2,hf]
  have H (i : ℕ) : axis x s z b i ∈ Icc (0:ℝ) 1 := by
    match i with
    | 0 => exact hu
    | 1 => exact hs
    | 2 => exact hz
    | i+3 => exact hb
  have ht := Short66.cube (n := 4) (e := stretched big h j) (Menu66.all big h j) _
    (fun i => (H i).1) (fun i _ => (H i).2)
  simp only [stretched] at ht
  rw [change_spec 0 _ _ (axis q s z b) _ _ (by
    intro i hi
    match i with
    | 0 => exact (hi rfl).elim
    | 1 | 2 | _+3 => rfl)] at ht
  · have he : 0 ≤ value (axis q s z b) (source big h j) :=
      nonneg_of_mul_nonneg_left ht (pow_pos (by norm_num [N,value]) _)
    cases big <;> cases h <;> cases j <;> exact he
  cases big <;> norm_num [N,x,axis,value] <;> ring

end
end SPR.N9.Menu66
