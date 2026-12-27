import SPR.N9.Fifth115.Envelope

/-!
# The absolute late loss after eliminating x
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Fifth115
variable {D : Frame} (F : D.Fifth)

private theorem reserve {a b x v : ℝ} (ha : a < b) (hv : v < x) (hx : x < a) :
    (b-v)/(a-v) < (b-x)/(a-x) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hv.trans hx)) (sub_pos.mpr hx)]
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hv)]

def strip := D.premium F.v * D.back F.v
def point := floorCost (F.v-D.i) (D.k-D.β) (D.β-F.v)

theorem strip_pos : 0 < F.strip := mul_pos
  (div_pos (sub_pos.mpr (F.vj.trans (D.jδ.trans D.δl))) (sub_pos.mpr F.vj))
  (div_pos (sub_pos.mpr (F.vN.trans F.nN)) (sub_pos.mpr (F.vx.trans D.xν')))

theorem strip_lt : F.strip < D.premium D.x * D.back D.x := by
  have he := reserve (D.jδ.trans D.δl) F.vx D.xj'
  have hb := reserve (D.νδ.trans D.δn) F.vx D.xν'
  exact mul_lt_mul he hb.le
    (div_pos (sub_pos.mpr (F.vN.trans F.nN)) (sub_pos.mpr (F.vx.trans D.xν')))
    (div_pos (sub_pos.mpr (D.xj'.trans (D.jδ.trans D.δl))) (sub_pos.mpr D.xj')).le

theorem point_pos : 0 < F.point := positive (sub_pos.mpr F.vb)

theorem optimum_bound :
    (D.x-F.v)*F.point ≤ (D.x-D.i)*D.risk D.x := by
  have he := optimum (sub_pos.mpr (F.iu.trans F.uv)) (sub_pos.mpr D.βk)
    (sub_pos.mpr F.vx) (sub_pos.mpr D.xβ)
  rw [show D.x-F.v+(D.β-D.x)=D.β-F.v by ring,
    show D.x-F.v+(F.v-D.i)=D.x-D.i by ring,
    show D.β-D.x+(D.k-D.β)=D.k-D.x by ring] at he
  refine (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr F.vx.le)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr F.vx).ne']
  rfl

end
end SPR.N9.Twelve.Frame.Fifth
