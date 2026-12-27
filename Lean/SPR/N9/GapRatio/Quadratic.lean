import SPR.N9.GapRatio.Pair

/-!
# A quadratic test independent of the first of the two contacts
-/
namespace SPR.N9.GapRatio
noncomputable section

/-- Distances from the two fixed points, with the coordinate oriented to the right. -/
def rel (s v t : ℝ) := (t - s) / (t - v)

def square (C E D H Y : ℝ) := C + E + D - H - Y
def line (C E D H Y : ℝ) := C * E + D * (C + E) - H * Y

/-- Necessary for a strictly negative value at a positive argument. -/
def escape (C E D H Y : ℝ) : Prop :=
  square C E D H Y < 0 ∨
    line C E D H Y < 0 ∧ 4 * (C * E * D) * square C E D H Y < line C E D H Y ^ 2

variable {s u v t C E D H Y z : ℝ}

theorem rel_left (ht : t < s) (hs : s < v) : 0 < rel s v t :=
  div_pos_of_neg_of_neg (sub_neg.mpr ht) (sub_neg.mpr (ht.trans hs))

theorem rel_right (hs : s < v) (ht : v < t) : 0 < rel s v t :=
  div_pos (sub_pos.mpr (hs.trans ht)) (sub_pos.mpr ht)

theorem identity (hu : u < v) (ht : t ≠ v) :
    rel s v t + (u - s) / (v - u) = (t - u) / (t - v) * ((v - s) / (v - u)) := by
  unfold rel
  have h₀ := sub_ne_zero.mpr ht
  have h₁ := (sub_pos.mpr hu).ne'
  field_simp
  ring

theorem negative (hc : 0 < C) (he : 0 < E) (hd : 0 < D) (hz : 0 < z)
    (hlt : (C + z) * (E + z) * (D + z) < z * (H + z) * (Y + z)) :
    escape C E D H Y := by
  have h₀ := mul_pos (mul_pos hc he) hd
  have h : square C E D H Y * z ^ 2 + line C E D H Y * z + C * E * D < 0 := by
    unfold square line
    linear_combination hlt
  rcases lt_or_ge (square C E D H Y) 0 with hq|hq
  · exact Or.inl hq
  have hl : line C E D H Y < 0 := by
    by_contra! hn
    exact h.not_ge (add_nonneg (add_nonneg (mul_nonneg hq (sq_nonneg _))
      (mul_nonneg hn hz.le)) h₀.le)
  refine Or.inr ⟨hl,?_⟩
  rcases hq.eq_or_lt with e|p
  · rw [← e, mul_zero]
    exact sq_pos_of_neg hl
  nlinarith only [sq_nonneg (2 * square C E D H Y * z + line C E D H Y),
    mul_neg_of_pos_of_neg p h]

end
end SPR.N9.GapRatio
