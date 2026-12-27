import SPR.N9.EndPair.Interlace
import SPR.N9.Descent.Physical

/-!
# Common reciprocal gain for the final five positions
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open Pencil

instance : Trail word := by
  refine ⟨rfl,?_⟩
  intro k hk
  fin_cases k <;> first | rfl | contradiction

def free (x : ℝ) := (C.z-x)*(C.W-x)*((C.j-x)/(C.l-x))*((C.N-x)/(C.O-x))
def scale := C.l*C.h*C.O*C.Y/(C.z*C.j*C.d*C.W*C.N)
def pair (x : ℝ) := (C.h-x)*(C.Y-x)/(C.d-x)

theorem fj : C.f < C.j :=
  C.fd.trans (C.dg.trans (C.gB.trans (C.Bh.trans (C.hL.trans (C.Lw.trans C.wj)))))
theorem fl : C.f < C.l := C.fj.trans (C.jp.trans (C.pq.trans C.ql))
theorem fN : C.f < C.N := C.fj.trans (C.jp.trans C.pN)
theorem fO : C.f < C.O := C.fN.trans (C.Nδ.trans C.δO)
theorem fY : C.f < C.Y := C.fd.trans (C.dg.trans (C.gB.trans C.BY))
theorem fh : C.f < C.h := C.fd.trans (C.dg.trans (C.gB.trans C.Bh))

theorem scale_pos : 0 < C.scale :=
  let fp := C.xp 5 (by decide)
  div_pos (mul_pos (mul_pos (mul_pos (fp.trans C.fl) (fp.trans C.fh))
    (fp.trans C.fO)) (fp.trans C.fY))
    (mul_pos (mul_pos (mul_pos (mul_pos (fp.trans (C.fl.trans C.lz)) (fp.trans C.fj))
      (fp.trans C.fd)) (fp.trans (C.fO.trans C.OW))) (fp.trans C.fN))

variable {x y : ℝ}

theorem free_pos (hx : x ≤ C.f) : 0 < C.free x :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr (hx.trans_lt (C.fl.trans C.lz)))
    (sub_pos.mpr (hx.trans_lt (C.fO.trans C.OW))))
    (div_pos (sub_pos.mpr (hx.trans_lt C.fj)) (sub_pos.mpr (hx.trans_lt C.fl))))
    (div_pos (sub_pos.mpr (hx.trans_lt C.fN)) (sub_pos.mpr (hx.trans_lt C.fO)))

theorem pair_pos (hx : x ≤ C.f) : 0 < C.pair x :=
  div_pos (mul_pos (sub_pos.mpr (hx.trans_lt C.fh)) (sub_pos.mpr (hx.trans_lt C.fY)))
    (sub_pos.mpr (hx.trans_lt C.fd))

end Chart

end
end SPR.N9.EndPair
