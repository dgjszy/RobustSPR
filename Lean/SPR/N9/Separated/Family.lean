import SPR.General.Interface.Blend

/-!
# Two quintic boxes with a shared pair of coefficients

A single ten-coordinate template keeps every independent input exactly
once. The small scale h is the reciprocal of the separation in squared
frequency. The template itself need not be stable.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

/-- A physical template has ten independent real coordinates. -/
abbrev Vec := Fin 10 → ℝ

def left (v : Vec) : Fin 6 → ℝ := fun i ↦ v ⟨i.val, by omega⟩
def right (v : Vec) : Fin 6 → ℝ := fun i ↦ v ⟨i.val + 4, by omega⟩
def reverse (v : Vec) : Vec := fun i ↦ v i.rev

def low (K : RawBox 9) : RawBox 5 where
  lower := left K.lower
  upper := left K.upper
  positive _ := K.positive _
  ordered _ := K.ordered _

def high (K : RawBox 9) : RawBox 5 where
  lower := right K.lower
  upper := right K.upper
  positive _ := K.positive _
  ordered _ := K.ordered _

theorem flip_low (K : RawBox 9) : low K.flip = (high K).flip := by
  have h (v : Vec) : left (reverse v) = (fun i ↦ right v i.rev) := by
    funext i
    fin_cases i <;> rfl
  unfold low RawBox.flip high
  congr 1
  · exact h _
  · exact h _

theorem flip_high (K : RawBox 9) : high K.flip = (low K).flip := by
  have h (v : Vec) : right (reverse v) = (fun i ↦ left v i.rev) := by
    funext i
    fin_cases i <;> rfl
  unfold low RawBox.flip high
  congr 1
  · exact h _
  · exact h _

theorem mem_low {v : Vec} (hv : v ∈ Icc K.lower K.upper) :
    (low K).Contains (polynomial (left v)) :=
  (low K).contains_polynomial _ (fun _ ↦ ⟨hv.1 _, hv.2 _⟩)

theorem mem_high {v : Vec} (hv : v ∈ Icc K.lower K.upper) :
    (high K).Contains (polynomial (right v)) :=
  (high K).contains_polynomial _ (fun _ ↦ ⟨hv.1 _, hv.2 _⟩)

def scale (h : ℝ) : Vec := ![1,1,1,1,1,1,h,h,h^2,h^2]

theorem scale_pos {h : ℝ} (hh : 0 < h) (i : Fin 10) : 0 < scale h i := by
  fin_cases i <;> norm_num [scale, hh, sq_pos_of_pos hh]

def shrink (h : ℝ) (v : Vec) : Vec := fun i ↦ scale h i * v i

/-- The physical box at positive scale h. -/
def family (K : RawBox 9) {h : ℝ} (hh : 0 < h) : RawBox 9 where
  lower := shrink h K.lower
  upper := shrink h K.upper
  positive i := mul_pos (scale_pos hh i) (K.positive i)
  ordered i := mul_le_mul_of_nonneg_left (K.ordered i) (scale_pos hh i).le

theorem moving (K : RawBox 9) {h : ℝ} (hh : 0 < h) (i : Fin 10) :
    (family K hh).lower i < (family K hh).upper i ↔ K.lower i < K.upper i :=
  mul_lt_mul_iff_right₀ (scale_pos hh i)

theorem original {v : Vec} (hv : v ∈ Icc K.lower K.upper) {h : ℝ} (hh : 0 < h) :
    (family K hh).Contains (polynomial (n := 9) (shrink h v)) :=
  (family K hh).contains_polynomial _ fun i ↦ ⟨mul_le_mul_of_nonneg_left (hv.1 i)
    (scale_pos hh i).le, mul_le_mul_of_nonneg_left (hv.2 i) (scale_pos hh i).le⟩

theorem recover {a : ℝ[X]} {h : ℝ} {hh : 0 < h} (ha : (family K hh).Contains a) :
    ∃ v ∈ Icc K.lower K.upper, ∀ i : Fin 10, a.coeff i = shrink h v i := by
  let v : Vec := fun i ↦ a.coeff i / scale h i
  have hl (i : Fin 10) : K.lower i ≤ v i := by
    rw [show v i = a.coeff i / scale h i by rfl, le_div_iff₀ (scale_pos hh i), mul_comm]
    exact (ha.2 i).1
  have hu (i : Fin 10) : v i ≤ K.upper i := by
    rw [show v i = a.coeff i / scale h i by rfl, div_le_iff₀ (scale_pos hh i), mul_comm]
    exact (ha.2 i).2
  exact ⟨v, ⟨hl, hu⟩, fun i ↦ (mul_div_cancel₀ _ (scale_pos hh i).ne').symm⟩

end
end SPR.N9.Separated
