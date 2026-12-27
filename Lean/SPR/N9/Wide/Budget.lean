import SPR.N9.Wide.Tests

/-!
# A lower bound for small i without a comparison of z and b
-/
namespace SPR.N9.Wide
noncomputable section

namespace Geometry
variable (G : Geometry)

def top := (1-G.z*(1-G.t))*(1-G.z*(1-G.J))

theorem shift_eq : (1 + (G.a - G.b) * G.L) * (G.u * G.l₀) = G.top := by
  have hb := G.bp
  have hd := G.dp
  have hy := G.yp
  unfold L u l₀ top a t J
  field_simp
  ring

theorem top_le :
    G.H * G.top / G.b ≤ (G.L + G.q / G.b * (1 + (G.a - G.b) * G.L)) * G.l₀ ^ 2 := by
  have hu := G.up
  have hb := G.bp
  have hd := G.dp
  have hy := G.yp
  have ha := G.ap
  have hp : 0 < G.L := by unfold L; positivity
  rw [add_mul]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (mul_nonneg hp.le (sq_nonneg _)))
  rw [← G.shift_eq,H]
  field_simp

end Geometry

namespace Early
variable {G : Geometry} (E : Early G)
include E

theorem cost : G.L + G.q / G.b * (1 + (G.a - G.b) * G.L) ≤ G.B ^ 2 / G.z := by
  have h : G.z*(G.m0+G.q/G.b*(1+(G.a-G.b)*G.m0)) < G.B :=
    sub_pos.mp (G.offset_identity.trans_gt
      (mul_pos (mul_pos G.zp G.m0p) (sub_pos.mpr G.B1)))
  rw [le_div_iff₀ G.zp,mul_comm _ G.z]
  have hs : G.B ≤ G.B^2 := by rw [pow_two]; exact le_mul_of_one_le_left G.Bp.le G.B1.le
  refine le_trans ?_ (h.le.trans hs)
  exact mul_le_mul_of_nonneg_left (add_le_add E.price.le (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left E.price.le (sub_nonneg.mpr G.ba.le)) _)
    (div_pos G.qp G.bp).le)) G.zp.le

/-- Discard the positive first contact term before making a comparison with b. -/
theorem g₃ : (1-G.i)*(G.H*G.top/G.b) ≤ G.g*G.i := by
  have h := G.top_le.trans (mul_le_mul_of_nonneg_right E.cost (sq_nonneg G.l₀))
  refine (mul_le_mul_of_nonneg_left h (sub_pos.mpr G.i1).le).trans_eq ?_
  have hi := G.ip
  unfold Geometry.g Geometry.amp
  field_simp

end Early

end
end SPR.N9.Wide
