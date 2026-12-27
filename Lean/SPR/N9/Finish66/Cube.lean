import SPR.N9.Finish66.Positive

/-!
# Recover positive total on the original five coordinates
-/
namespace SPR.N9.Finish66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

open Set

def axis (h l d z p : ℝ) : ℕ → ℝ
  | 0 => h
  | 1 => l
  | 2 => d
  | 3 => z
  | _ => p

structure InBox (x : Box ℝ) : Prop where
  hh : x.h ∈ Icc (0:ℝ) (5/7)
  hl : x.l ∈ Icc (0:ℝ) (21/25)
  hd : x.d ∈ Icc (0:ℝ) (1/2)
  hz : x.z ∈ Icc (0:ℝ) 1
  hp : x.p ∈ Icc (0:ℝ) 1

variable {x : Box ℝ}

theorem scaled (s : Sign) (h : InBox x) :
    0 ≤ value (axis (7*x.h/5) (25*x.l/21) (2*x.d) x.z x.p) (stretch s) := by
  have hh (i : ℕ) : axis (7*x.h/5) (25*x.l/21) (2*x.d) x.z x.p i ∈ Icc (0:ℝ) 1 := by
    match i with
    | 0 => simp only [axis,mem_Icc]; constructor <;> linarith only [h.hh.1,h.hh.2]
    | 1 => simp only [axis,mem_Icc]; constructor <;> linarith only [h.hl.1,h.hl.2]
    | 2 => simp only [axis,mem_Icc]; constructor <;> linarith only [h.hd.1,h.hd.2]
    | 3 => exact h.hz
    | _+4 => exact h.hp
  have ht := cube (n := 5) (e := start s) (checks s) _ (fun j => (hh j).1) (fun j _ => (hh j).2)
  cases s <;> simpa only [start,pad,value,N,Nat.cast_one,Nat.cast_zero,zero_mul,
    add_zero,mul_one] using ht

theorem restored (s : Sign) (h : InBox x) :
    0 ≤ value (axis x.h x.l x.d x.z x.p) (raw s) := by
  have ht := scaled s h
  unfold stretch at ht
  rw [change_spec 2 _ _ (axis (7*x.h/5) (25*x.l/21) x.d x.z x.p) _ _ (by
    intro i hi
    match i with
    | 2 => exact (hi rfl).elim
    | 0 | 1 | 3 | _+4 => rfl)] at ht
  swap
  · norm_num [value,N,axis];ring
  have hu := nonneg_of_mul_nonneg_left ht (pow_pos (by norm_num [N,value]) _)
  rw [change_spec 1 _ _ (axis (7*x.h/5) x.l x.d x.z x.p) _ _ (by
    intro i hi
    match i with
    | 1 => exact (hi rfl).elim
    | 0 | 2 | 3 | _+4 => rfl)] at hu
  swap
  · norm_num [value,N,axis];ring
  have hv := nonneg_of_mul_nonneg_left hu (pow_pos (by norm_num [N,value]) _)
  rw [change_spec 0 _ _ (axis x.h x.l x.d x.z x.p) _ _ (by
    intro i hi
    match i with
    | 0 => exact (hi rfl).elim
    | 1 | 2 | 3 | _+4 => rfl)] at hv
  · exact nonneg_of_mul_nonneg_left hv (pow_pos (by norm_num [N,value]) _)
  norm_num [value,N,axis];ring

end
end SPR.N9.Finish66
