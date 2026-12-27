import SPR.N9.Arc.Contact
import SPR.N9.Arc.Paid
import SPR.N9.Arc.Inequality

/-!
# Excluding 01133448 in the original monic chart
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

theorem impossible (u : Pin L.D 3 false) (v : Pin L.D 3 true) (hw : L.W.natDegree ≤ 3) :
    False := by
  obtain ⟨q,h⟩ := L.get
  have uv := L.uv u v
  have cu := L.cu u
  have bu := L.bc.trans cu
  have vx := (L.vd v).trans L.dx
  have vy := vx.trans L.xy
  have vj := vy.trans L.yj
  have vz := vj.trans L.jz
  have tc := L.τb.trans L.bc
  obtain ⟨R,hr,hR,hg⟩ := h.paid bu uv vy
  obtain ⟨V,s,hs,hh⟩ := L.odd_read u.pos uv (cu.trans uv) (L.vd v) vj (h.short u v) hw
  have he := h.square (tc.trans (cu.trans uv)) vx hR
  have eq : L.S - -(L.T * L.W) = L.D.Q false true := by
    unfold S T W Data.Q Data.W
    ring
  have hc : Sheet (L.S - -(L.T * L.W)) 9 := eq.symm ▸ L.valid.sheet false true
  have hv := he.agree hh hc v.pos
    (by rw [eq]; exact v.zero false true (by decide) (by decide))
    (by rw [eq]; exact u.zero false true (by decide) (by decide))
  exact Arc.contradiction (div_pos (sub_pos.mpr uv) (sub_pos.mpr v.pos)) (left_lt u.pos uv)
    (left_lt cu uv) (front L.first.pos tc cu uv vy h.prod) (rpos uv vj) (rlt uv vy L.yj)
    (rlt uv vx L.xy) (rpos uv vz) (rpos uv (vy.trans L.yw)) hr hg hs hv.1 hv.2

end Layout

end
end SPR.N9.Arc

