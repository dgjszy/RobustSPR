import SPR.N9.RiseCover.Bound

/-!
# Paying both high factors with the same positive shift

X and Y are the two root differences. The retained slope n is an
underestimate of the true coefficient d after multiplication by T.
-/

noncomputable section
namespace SPR.N9.RiseData

/-- A homogeneous inequality. The factor T is retained in both product
coordinates, whereas the initial payment contains a single T. -/
theorem transfer {T X Y U V W H D A B n d : ℝ}
    (ht : 0 < T) (hx : 0 < X) (hy : 0 < Y) (hu : 0 < U) (hv : 0 < V)
    (ha : A * X = T * U) (hb : B * Y = T * V) (hw : W * (X * Y) = H * T)
    (hn : n * T ≤ d) (hc : H * D + d * U * V < X * V + Y * U) :
    W * D < RiseCover.pair n A B := by
  have he : RiseCover.pair n A B * (X * Y) =
      T * (X * V + Y * U - n * T * U * V) := by
    unfold RiseCover.pair
    linear_combination (Y - n * B * Y) * ha + (X - n * T * U) * hb
  apply lt_of_mul_lt_mul_right _ (mul_pos hx hy).le
  rw [he,mul_right_comm W,hw]
  linarith only [mul_lt_mul_of_pos_left hc ht,
    mul_le_mul_of_nonneg_right hn (mul_pos ht (mul_pos hu hv)).le]

end SPR.N9.RiseData
end
