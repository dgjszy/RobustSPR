import SPR.N9.EndPair.Gain

/-!
# The four factors outside the critical pair are decreasing
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

private theorem single {a b x y : ℝ} (xy : x < y) (ya : y < a) (ab : a < b) :
    (a-y)/(b-y) ≤ (a-x)/(b-x) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (ya.trans ab)) (sub_pos.mpr (xy.trans (ya.trans ab)))]
  linarith only [mul_nonneg (sub_nonneg.mpr xy.le) (sub_nonneg.mpr ab.le)]

theorem free_fall {x : ℝ} (h : x < C.f) : C.free C.f ≤ C.free x := by
  have jl := C.jp.trans (C.pq.trans C.ql)
  have no := C.Nδ.trans C.δO
  have fz := C.fl.trans C.lz
  have fw := C.fO.trans C.OW
  unfold free
  exact mul_le_mul (mul_le_mul (mul_le_mul (sub_le_sub_left h.le _)
      (sub_le_sub_left h.le _) (sub_nonneg.mpr fw.le) (sub_nonneg.mpr (h.trans fz).le))
      (single h C.fj jl) (div_nonneg (sub_nonneg.mpr C.fj.le) (sub_nonneg.mpr C.fl.le))
      (mul_nonneg (sub_nonneg.mpr (h.trans fz).le) (sub_nonneg.mpr (h.trans fw).le)))
    (single h C.fN no) (div_nonneg (sub_nonneg.mpr C.fN.le) (sub_nonneg.mpr C.fO.le))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (h.trans fz).le)
      (sub_nonneg.mpr (h.trans fw).le))
      (div_nonneg (sub_nonneg.mpr (h.trans C.fj).le) (sub_nonneg.mpr (h.trans C.fl).le)))

open Pencil

theorem factor_B [Trail (route C.late)] (N : Node C.M) (v : ℝ) (hv : 0 < v) :
    N.B v⁻¹ = (v-N.T⁻¹)/v := by
  have := N.tp
  unfold Node.B
  field_simp

end Chart

end
end SPR.N9.EndPair
