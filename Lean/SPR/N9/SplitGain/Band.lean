import SPR.N9.SplitGain.Cap

/-!
# Closed rational cuts and their exact change of variables
-/

namespace SPR.N9.SplitGain

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Cap

def pick (a t x w : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => t
  | 2 => x
  | _ => w

def Band (x : ℝ) (l u d : ℕ) :=
  ∃ y : ℝ, 0 ≤ y ∧ l + (u : ℝ) * y = x * ((d : ℝ) * (1 + y)) ∧ 0 < (d : ℝ) * (1 + y)

theorem band {x : ℝ} {l u d : ℕ} (hd : 0 < d) (hl : (l : ℝ) ≤ x * d)
    (hu : x * d < (u : ℝ)) : Band x l u d := by
  have ht := sub_pos.mpr hu
  have hy := div_nonneg (sub_nonneg.mpr hl) ht.le
  refine ⟨_,hy,?_,mul_pos (by positivity) (add_pos_of_pos_of_nonneg one_pos hy)⟩
  field_simp
  ring

theorem pass {i l u d : ℕ} {e : Expr} {x y : ℕ → ℝ}
    (h : (l : ℝ) + u * y i = x i * (d * (1 + y i))) (hp : 0 < (d : ℝ) * (1 + y i))
    (h₀ : ∀ j, j ≠ i → y j = x j) (he : 0 ≤ value y (atBand i l u d e)) :
    0 ≤ value x e := by
  let a : Expr := N l + N u * .var i
  let b : Expr := N d * (N 1 + .var i)
  have eq : value y a = x i * value y b := by simpa [value,N,a,b] using h
  have hb : 0 < value y b := by simpa [value,N,b] using hp
  unfold atBand at he
  rw [change_spec i a b x y eq h₀ e] at he
  exact nonneg_of_mul_nonneg_left he (pow_pos hb _)

variable {a t x w : ℝ} {l u d j k m : ℕ}

theorem certify {e : Expr} (hc : Radix.check 4 (testBand e l u d j k m) = true)
    (ha : 0 < a) (ha' : a ≤ 2) (ht : Band t l u d) (hx : Band x j k m)
    (hw : 0 ≤ w) : 0 ≤ value (pick a t x w) e := by
  obtain ⟨T,hT,et,pt⟩ := ht
  obtain ⟨X,hX,ex,px⟩ := hx
  let A := (2 - a) / a
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr ha') ha.le
  have he := Radix.sound hc (pick A T X w) (by
    intro i
    match i with
    | 0 => exact hA
    | 1 => exact hT
    | 2 => exact hX
    | _ + 3 => exact hw)
  unfold testBand at he
  have aux {i : ℕ} (hi : i ≠ 2) : pick A T X w i = pick A T x w i := by
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i <;> first | rfl | contradiction
  have ht' := pass (x := pick A T x w) ex px (fun i hi ↦ aux hi) he
  have ha₀ := pass (x := pick A t x w) et pt
    (by intro i hi; match i with
        | 0 => rfl
        | 1 => contradiction
        | 2 => rfl
        | _ + 3 => rfl) ht'
  refine pass ?_ ?_ (by
    intro i hi
    match i with
    | 0 => contradiction
    | 1 | 2 | _ + 3 => rfl) ha₀
  · simp [pick,A]
    field_simp
    ring
  simpa [pick] using add_pos_of_pos_of_nonneg one_pos hA

end Cap
end
end SPR.N9.SplitGain

