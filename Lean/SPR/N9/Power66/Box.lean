import SPR.N9.Power66.Table

/-!
# Undo both affine changes of the four-variable box
-/
namespace SPR.N9.Power66
noncomputable section

open Set SPR.N6.Tail.ExprValue Cross.Cone Cross.Split Short66

def axis (h l d t : ℝ) : ℕ → ℝ
  | 0 => h
  | 1 => l
  | 2 => d
  | _ => t

theorem original (big : Bool) (j : ℕ) (hj : j ≤ 4) {h l d t : ℝ}
    (hh : 0 < h) (hh' : 7*h < 5) (hl : 0 < l) (hl' : l < 1)
    (hf : Menu66.Fits big l) (hd : d ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ value (axis h l d t) (source big j) := by
  let x := if big then 2*l-1 else 2*l
  have hx : x ∈ Icc (0:ℝ) 1 := by
    cases big <;> simp only [x,Menu66.Fits,Bool.false_eq_true,if_false,if_true] at hf ⊢ <;>
      constructor <;> linarith only [hl,hl',hf]
  let y := 7*h/5
  have H (n : ℕ) : axis y x d t n ∈ Icc (0:ℝ) 1 := by
    match n with
    | 0 => exact ⟨by change 0 ≤ 7*h/5;positivity,by change 7*h/5 ≤ 1;linarith only [hh']⟩
    | 1 => exact hx
    | 2 => exact hd
    | _+3 => exact ht
  have he := cube (n := 4) (e := pad (pad (pad (stretched big j) 0 10) 1 11) 2 5)
    (checks big j hj) _ (fun i => (H i).1) (fun i _ => (H i).2)
  have hp : 0 ≤ value (axis y x d t) (stretched big j) := by
    simpa only [pad,value,N,Nat.cast_one,Nat.cast_zero,zero_mul,add_zero,mul_one] using he
  simp only [stretched] at hp
  rw [change_spec 1 _ _ (axis y l d t) _ _ (by
    intro i hi
    match i with
    | 1 => exact (hi rfl).elim
    | 0 | 2 | _+3 => rfl)] at hp
  · have he := nonneg_of_mul_nonneg_left hp (pow_pos (by norm_num [N,value]) _)
    rw [change_spec 0 _ _ (axis h l d t) _ _ (by
      intro i hi
      match i with
      | 0 => exact (hi rfl).elim
      | 1 | 2 | _+3 => rfl)] at he
    · exact nonneg_of_mul_nonneg_left he (pow_pos (by norm_num [N,value]) _)
    norm_num [value,N,axis,y]
    ring
  cases big <;> norm_num [axis,value,x,N] <;> ring

set_option maxHeartbeats 1500000 in
-- Nat powers are evaluated only after the index is fixed.
theorem checked (big : Bool) (j : ℕ) (hj : j ≤ 4) {h l d t : ℝ}
    (hh : 0 < h) (hh' : 7*h < 5) (hl : 0 < l) (hl' : l < 1)
    (hf : Menu66.Fits big l) (hd : d ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ clear big j h l d t := by
  have he := original big j hj hh hh' hl hl' hf hd ht
  cases big <;> interval_cases j <;> exact he

end
end SPR.N9.Power66
