import SPR.N9.Ratio115.Both

/-!
# The floor separates into the two endpoint ratios and a positive cross term
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Budget115 Ratio115
variable {D : Frame} (F : D.Fifth)

open Fifth115

theorem price_product {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (t+a)/t*((t+b)/t) < floorCost a b t := by
  have he := mul_pos ha (add_pos ht hb)
  have hk := mul_pos hb (add_pos ht ha)
  rw [floorCost,add_comm 1,← sub_lt_iff_lt_add,lt_div_iff₀ (sq_pos_of_pos ht)]
  rw [div_mul_div_comm,← sq,sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos ht).ne']
  rw [add_sq,Real.sq_sqrt he.le,Real.sq_sqrt hk.le]
  linarith only [mul_pos ha hb,mul_pos (Real.sqrt_pos.mpr he) (Real.sqrt_pos.mpr hk)]

theorem floor_late :
    (D.β-D.i)/(D.β-F.v)*((D.k-D.τ)/(D.β-D.τ)) < F.point := by
  have hp := D.τβ
  have hu := F.iu.trans F.uv
  have he := price_product (sub_pos.mpr hu) (sub_pos.mpr D.βk) (sub_pos.mpr F.vb)
  rw [show D.β-F.v+(F.v-D.i)=D.β-D.i by ring,
    show D.β-F.v+(D.k-D.β)=D.k-F.v by ring] at he
  apply lt_trans _ he
  apply mul_lt_mul_of_pos_left _
    (div_pos (sub_pos.mpr (hu.trans F.vb)) (sub_pos.mpr F.vb))
  rw [div_lt_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr F.vb)]
  linarith only [mul_pos (sub_pos.mpr F.tv) (sub_pos.mpr D.βk)]

end
end SPR.N9.Twelve.Frame.Fifth
