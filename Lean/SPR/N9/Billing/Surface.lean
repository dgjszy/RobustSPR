import SPR.N9.SplitGain.Band

/-!
# Cleared quadratic bounds for a quartic width slope
-/

namespace SPR.N9.Billing

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone SplitGain.Cap

namespace Bounds

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def surface (x B n y : R) :=
  let A := N 1 + B * n
  let D := N 4 + x * (A ^ 4 - N 1)
  N 4 * x * D - N 16 * (N 1 - B) * x * A ^ 3 + (N 1 - B) * B * n * D - N 4 * B * (x - N 1) * D * y

end

def expr (i : ℕ) := surface (.var 0 : Expr) (.var 1) (.var 2) (N i)
def form (i l u : ℕ) := atBand 2 1 0 2 (atBand 1 0 1 1 (atBand 0 l u 2 (expr i)))

theorem base₁ : Radix.check 3 (form 0 0 1) = true := by decide +kernel
theorem base₀ : Radix.check 3 (form 0 1 3) = true := by decide +kernel
theorem base₂ : Radix.check 3 (form 0 8 1) = true := by decide +kernel
theorem slope₁ : Radix.check 3 (form 1 0 3) = true := by decide +kernel
theorem slope₀ : Radix.check 3 (form 1 3 8) = true := by decide +kernel
theorem slope₂ : Radix.check 3 (form 1 8 3) = true := by decide +kernel

variable {i l u : ℕ} {x B n : ℝ}

theorem tableAux {g : Expr}
    (he : Radix.check 3 (atBand 2 1 0 2 (atBand 1 0 1 1 (atBand 0 l u 2 g))) = true)
    (hx : Band x l u 2)
    (hb : 0 < B) (hb' : B < 1) (hn : 0 < n) (hn' : n < 1 / 2) :
    0 ≤ value (pick x B n 0) g := by
  obtain ⟨X,hX,eX,pX⟩ := hx
  obtain ⟨Y,hY,eY,pY⟩ := band (x := B) (l := 0) (u := 1) (d := 1)
    (by decide) (by simpa using hb.le) (by simpa using hb')
  let Z := (1 - 2 * n) / (2 * n)
  have hZ : 0 ≤ Z := div_nonneg (by linarith only [hn']) (mul_pos (by norm_num) hn).le
  have hg := Radix.sound he (pick X Y Z 0) (by
    intro j
    match j with
    | 0 => exact hX
    | 1 => exact hY
    | 2 => exact hZ
    | _ + 3 => exact le_rfl)
  have eZ : ((1 : ℕ) : ℝ)+ (0 : ℕ) * Z = n * ((2 : ℕ) * (1 + Z)) := by
    norm_num [Z]
    field_simp
    ring
  have pZ : 0 < ((2 : ℕ) : ℝ) * (1 + Z) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos hZ)
  have hz := pass (x := pick X Y n 0) eZ pZ (by
    intro j hj
    match j with
    | 0 | 1 | _ + 3 => rfl
    | 2 => exact (hj rfl).elim) hg
  have hy := pass (x := pick X B n 0) eY pY (by
    intro j hj
    match j with
    | 0 | 2 | _ + 3 => rfl
    | 1 => exact (hj rfl).elim) hz
  exact pass (x := pick x B n 0) eX pX (by
    intro j hj
    match j with
    | 1 | 2 | _ + 3 => rfl
    | 0 => exact (hj rfl).elim) hy

theorem table (he : Radix.check 3 (form i l u) = true)
    (hx : Band x l u 2)
    (hb : 0 < B) (hb' : B < 1) (hn : 0 < n) (hn' : n < 1 / 2) :
    0 ≤ surface x B n (N i) :=
  tableAux (g := expr i) he hx hb hb' hn hn'

theorem both (hx : 0 ≤ x) (hx' : x ≤ 4)
    (hb : 0 < B) (hb' : B < 1) (hn : 0 < n) (hn' : n < 1 / 2) :
    0 ≤ surface x B n 0 ∧ 0 ≤ surface x B n 1 := by
  have hi {k : ℕ} (hk : (k : ℝ) < x * 2) : Band x 8 k 2 := by
    have hh := sub_pos.mpr hk
    have ht := div_nonneg (show 0 ≤ 8 - x * 2 by linarith) hh.le
    refine ⟨_,ht,?_,mul_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos ht)⟩
    norm_num
    field_simp
    ring
  have small {k : ℕ} (hk : x * 2 < (k : ℝ)) : Band x 0 k 2 :=
    band (by decide) (by norm_num; linarith) (by norm_num; linarith)
  have middle {l u : ℕ} (hl : (l : ℝ) ≤ x * 2) (hu : x * 2 < (u : ℝ)) : Band x l u 2 :=
    band (by decide) (by simpa using hl) (by simpa using hu)
  have en : N 0 = (0 : ℝ) := Nat.cast_zero
  have eo : N 1 = (1 : ℝ) := Nat.cast_one
  change 0 ≤ surface x B n 0 ∧ 0 ≤ surface x B n 1
  conv => lhs; rhs; arg 4; rw [← en]
  conv => rhs; rhs; arg 4; rw [← eo]
  constructor
  · rcases lt_or_ge (x * 2) 1 with h|h
    · exact table base₁ (small (by norm_num; linarith)) hb hb' hn hn'
    rcases lt_or_ge (x * 2) 3 with h'|h'
    · exact table base₀ (middle (by norm_num; linarith) (by norm_num; linarith)) hb hb' hn hn'
    exact table base₂ (hi (by norm_num; linarith)) hb hb' hn hn'
  rcases lt_or_ge (x * 2) 3 with h|h
  · exact table slope₁ (small (by norm_num; linarith)) hb hb' hn hn'
  rcases lt_or_ge (x * 2) 8 with h'|h'
  · exact table slope₀ (middle (by norm_num; linarith) (by norm_num; linarith)) hb hb' hn hn'
  exact table slope₂ (hi (by norm_num; linarith)) hb hb' hn hn'

end Bounds
end
end SPR.N9.Billing

