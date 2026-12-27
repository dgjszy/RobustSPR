import SPR.N9.Fifth115.Free

/-!
# Eliminate the unknown x by completing one square on (v, β)
-/
namespace SPR.N9.Fifth115
noncomputable section

open SPR.N8

def floorCost (a b t : ℝ) :=
  1 + (Real.sqrt (a*(t+b))+Real.sqrt (b*(t+a)))^2/t^2

private theorem square {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a + Real.sqrt b)^2 ≤ (u+v)*(a/u+b/v) := by
  have he := sq_nonneg (v*Real.sqrt a-u*Real.sqrt b)
  field_simp
  linarith only [he,congrArg (fun x => x*(u+v)*v) (Real.sq_sqrt ha.le),
    congrArg (fun x => x*(u+v)*u) (Real.sq_sqrt hb.le)]

theorem optimum {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    floorCost a b (u+v) ≤ (u+a)/u*((v+b)/v) := by
  have ht := add_pos hu hv
  have hh := square hu hv (mul_pos ha (add_pos ht hb)) (mul_pos hb (add_pos ht ha))
  rw [floorCost,add_comm,← le_sub_iff_add_le,div_le_iff₀ (sq_pos_of_pos ht)]
  apply hh.trans
  apply le_of_eq
  field_simp
  ring

theorem positive {a b t : ℝ} (ht : 0 < t) : 0 < floorCost a b t :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (sq_pos_of_pos ht).le)

end
end SPR.N9.Fifth115
