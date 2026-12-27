import SPR.N9.SlopeDrop.Ladder

/-!
# Merging two interlaced groups at their geometric mean
-/
namespace SPR.N9.SlopeDrop
noncomputable section

variable {g D M N E P Q R : ℝ}

theorem mean (_hr : 0 < R) (he : R ^ 2 = D * E) (hd : 0 < D) :
    2 * R ≤ D + E := by
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,sq_nonneg (R - D)]

/-- The two upper bounds constrain the fifth point independently.
The determinant estimate only uses early data. -/
structure Joint (g R M N : ℝ) : Prop where
  first : 0 < M
  last : 0 < N
  left : 2 * (R - 1) < g * M
  right : R * N < 2 * g * (R - 1)
  strict : 4 * (R - 1) ^ 2 < R * M * N

namespace Group
variable (a : Group g D M N) (b : Group g E P Q)
include a b

theorem cross (hr : 0 < R) (he : R ^ 2 = D * E) :
    2 * (D - 1) * (E - 1) < R * (M * Q + N * P) := by
  have hd := zero_lt_one.trans a.more
  have ha := pow_pos (sub_pos.mpr a.more) 2
  have hb := pow_pos (sub_pos.mpr b.more) 2
  have hc := mul_lt_mul a.strict b.strict.le hb (ha.trans a.strict).le
  rw [show D * M * N * (E * P * Q) = R ^ 2 * (M * Q) * (N * P) by rw [he]; ring] at hc
  apply lt_of_pow_lt_pow_left₀ 2
    (mul_pos hr (add_pos (mul_pos a.first b.last) (mul_pos a.last b.first))).le
  linarith only [hc,mul_nonneg (sq_nonneg R) (sq_nonneg (M * Q - N * P))]

theorem determinant (hr : 0 < R) (he : R ^ 2 = D * E) :
    4 * (R - 1) ^ 2 < R * (M + P) * (N + Q) := by
  have hd := zero_lt_one.trans a.more
  have hh := zero_lt_one.trans b.more
  have hx := mul_lt_mul_of_pos_left (a.cross b hr he) hr
  have hy := mul_lt_mul_of_pos_left a.strict hh
  have hz := mul_lt_mul_of_pos_left b.strict hd
  have hp := mul_nonneg (sub_nonneg.mpr (mean hr he hd)) (sq_nonneg (R - 1))
  apply lt_of_mul_lt_mul_left _ hr.le
  rw [show R * (R * (M + P) * (N + Q)) = D * E * (M + P) * (N + Q) by
    rw [← he]; ring]
  rw [show R * (R * (M * Q + N * P)) = D * E * (M * Q + N * P) by
    rw [← he]; ring] at hx
  linarith only [hx,hy,hz,hp,he,congrArg (fun t => t * (D + E + 2 * R)) he]

theorem joint (hg : 0 < g) (hr : 0 < R) (he : R ^ 2 = D * E) :
    Joint g R (M + P) (N + Q) := by
  have hd := zero_lt_one.trans a.more
  have hh := zero_lt_one.trans b.more
  refine ⟨add_pos a.first b.first,add_pos a.last b.last,?_,?_,a.determinant b hr he⟩
  · linarith only [a.left,b.left,mean hr he hd]
  have hl := mul_lt_mul a.right b.right.le hg (hg.trans a.right).le
  rw [show D * (g - N) * (E * (g - Q)) = R ^ 2 * (g - N) * (g - Q) by
    rw [he]; ring] at hl
  have hn := pos_of_mul_pos_right (hg.trans a.right) hd.le
  have hq := pos_of_mul_pos_right (hg.trans b.right) hh.le
  have hu : 0 < R * ((g - N) + (g - Q)) := mul_pos hr (add_pos hn hq)
  have hv : 2 * g < R * ((g - N) + (g - Q)) := by
    apply lt_of_pow_lt_pow_left₀ 2 hu.le
    linarith only [hl,mul_nonneg (sq_nonneg R) (sq_nonneg (N - Q))]
  linarith only [hv]

end Group
end
end SPR.N9.SlopeDrop
