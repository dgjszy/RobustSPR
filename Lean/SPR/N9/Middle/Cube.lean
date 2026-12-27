import SPR.N9.Middle.Group2
import SPR.N9.Fold.Evaluation

/-!
# Transfer the twelve weight checks to a real cube
-/
namespace SPR.N9.Middle
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


open LowJet
open Fold (args)

theorem checks {k : ℕ} (hk : k ≤ 2) (e l : Bool) : check k e l = true := by
  interval_cases k <;> cases e <;> cases l
  · exact test000
  · exact test001
  · exact test010
  · exact test011
  · exact test100
  · exact test101
  · exact test110
  · exact test111
  · exact test200
  · exact test201
  · exact test210
  · exact test211

theorem readI (x b u m r a c : ℝ) (w : DataList) :
    value (args x b u m r a c 0)
      (interpolate (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) w) =
        interpolate x b u m r w := by
  have hc (n i j : ℕ) : value (args x b u m r a c 0) (coord n i (.var j)) =
      coord n i (args x b u m r a c 0 j) := by
    unfold coord
    split <;> rfl
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,z⟩ := p
    simp only [interpolate,value,ih,hc]
    rfl

structure Cube (x b u m r : ℝ) : Prop where
  hx : LowJet.Unit x
  hb : LowJet.Unit b
  hu : LowJet.Unit u
  hm : LowJet.Unit m
  hr : LowJet.Unit r

variable {x b u m r : ℝ} (H : Cube x b u m r)
include H

theorem Cube.pos (w : DataList) : 0 ≤ interpolate x b u m r w := by
  have hp {z : ℝ} (h : LowJet.Unit z) (i j : ℕ) : 0 ≤ coord i j z := by
    unfold coord
    split
    · exact h.1
    · simpa [N] using sub_nonneg.mpr h.2
  induction w with
  | nil => exact Nat.cast_nonneg _
  | cons p w ih =>
    obtain ⟨i,z⟩ := p
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hp H.hx _ _)) (hp H.hb _ _))
        (hp H.hu _ _)) (hp H.hm _ _)) (hp H.hr _ _)) ih

theorem Cube.apply {k : ℕ} (hk : k ≤ 2) (e l : Bool) :
    ∃ a c, 0 < a ∧ 0 ≤ c ∧ 0 ≤ value (args x b u m r a c 0) (chart k e l) := by
  let a := 1 + interpolate x b u m r (marks k e l).1
  let c := interpolate x b u m r (marks k e l).2
  refine ⟨a,c,add_pos_of_pos_of_nonneg one_pos (H.pos _),H.pos _,?_⟩
  have hm (i : ℕ) : LowJet.Unit (args x b u m r 0 0 0 i) := by
    match i with
    | 0 => exact H.hx
    | 1 => exact H.hb
    | 2 => exact H.hu
    | 3 => exact H.hm
    | 4 => exact H.hr
    | 5 | 6 | 7 | _ + 8 => exact ⟨le_rfl,zero_le_one⟩
  have he : On 0 (combined k e l) :=
    closer (closer (closer (closer (closer (fun y hy _ => Radix.sound (checks hk e l) y hy)))))
  have hh := he _ (fun i => (hm i).1) (fun i _ => (hm i).2)
  unfold combined at hh
  have ht : 0 ≤ value (args x b u m r 0 c 0)
      (subAt 5 (N 1 + interpolate (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
        (marks k e l).1) (N 1) (chart k e l)) := by
    refine pull hh ?_ ?_ ?_
    · norm_num [N,value]
    · rw [readI]
      simp only [value,N,Fold.args,Nat.cast_one,mul_one,c]
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
  refine pull ht ?_ ?_ ?_
  · norm_num [N,value]
  · change value _ (N 1) + value _ (interpolate _ _ _ _ _ _) = _
    rw [readI]
    simp only [N,value,Fold.args,Nat.cast_one,mul_one,a]
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => first | rfl | exact False.elim (hj rfl)
end
end SPR.N9.Middle
