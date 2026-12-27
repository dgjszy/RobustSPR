import SPR.N9.RiseCover.Tree

/-!
# Transport of the rational arithmetic to real endpoints

The comparisons that decide the branches of the price formula are
also transported. In particular the two zero-denominator guards are
kept in both number systems.
-/

noncomputable section
namespace SPR.N9.RiseCover
namespace Cell

def real (b : Tile) : Cell ℝ := ⟨b.p, b.P, b.d, b.D, b.u, b.X⟩

variable (b : Tile)

@[simp] theorem real_clip : b.clip.real = b.real.clip := by
  simp [real, clip]

@[simp] theorem real_Y : (b.Y : ℝ) = b.real.Y := by simp [real, Y]

@[simp] theorem real_slack : (b.slack : ℝ) = b.real.slack := by simp [real, slack]

@[simp] theorem real_weight (r : ℚ) : (b.weight r : ℝ) = b.real.weight r := by
  simp [weight, real, Y]

@[simp] theorem real_root (c : ℚ) : (b.root c : ℝ) = b.real.root c := by
  simp [real, root]

@[simp] theorem real_improve (c : ℚ) : (b.improve c : ℝ) = b.real.improve c := by
  simp [improve]
  rfl

@[simp] theorem real_R : (b.R : ℝ) = b.real.R := by simp [R]

@[simp] theorem real_C : (b.C : ℝ) = b.real.C := by
  simp [C]
  rfl

@[simp] theorem real_W : (b.W : ℝ) = b.real.W := by
  simp [W]
  rfl

@[simp] theorem real_drop : (b.drop : ℝ) = b.real.drop := by
  rw [drop,drop,Rat.cast_mul,real_W]
  simp [real]

@[simp] theorem real_E : (b.E : ℝ) = b.real.E := by
  simp [E]
  rfl

@[simp] theorem real_V : (b.V : ℝ) = b.real.V := by
  simp [V]
  rfl

@[simp] theorem real_first : (b.firstCap : ℝ) = b.real.firstCap := by
  have h : b.u < b.V ↔ b.real.u < b.real.V := by
    rw [← real_V, show b.real.u = (b.u : ℝ) from rfl, Rat.cast_lt]
  simp only [firstCap, ← h]
  split <;> simp
  rfl

@[simp] theorem real_second : (b.secondCap : ℝ) = b.real.secondCap := by
  have h : 0 < b.u * b.d ↔ 0 < b.real.u * b.real.d := by
    simp only [real, ← Rat.cast_mul, Rat.cast_pos]
  simp only [secondCap, ← h]
  split <;> simp
  rfl

@[simp] theorem real_chi : (b.chi : ℝ) = b.real.chi := by simp [chi]

@[simp] theorem real_fee : (b.fee : ℝ) = b.real.fee := by
  simp [fee]
  rfl

@[simp] theorem real_F : (b.F : ℝ) = b.real.F := by simp [F, real]
@[simp] theorem real_A : (b.A : ℝ) = b.real.A := by simp [A]

@[simp] theorem real_B : (b.B : ℝ) = b.real.B := by
  simp [B]
  rfl

theorem real_strong : b.strong ↔ b.real.strong := by
  unfold strong
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [real_E, real_Y]
  rfl

@[simp] theorem real_slope : (b.slope : ℝ) = b.real.slope := by
  simp only [slope, ← real_strong]
  split <;> simp <;> rfl

@[simp] theorem real_constant : (b.constant : ℝ) = b.real.constant := by
  simp [constant]
  rfl

@[simp] theorem real_linear : (b.linear : ℝ) = b.real.linear := by
  simp [linear]
  rfl

@[simp] theorem real_quadratic : (b.quadratic : ℝ) = b.real.quadratic := by
  simp only [quadratic,Rat.cast_add,Rat.cast_mul,real_B,real_C,real_Y,real_slope]
  rfl

@[simp] theorem real_ceiling : (b.ceiling : ℝ) = b.real.ceiling := by simp [ceiling]

end Cell
end SPR.N9.RiseCover
end
