import SPR.N9.TwoPrices.Anchor

/-!
# Single-end coordinates and the majorant fixed by the true roots and two pins
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

abbrev Z := 1/C.v
abbrev B := left C.π C.v
abbrev P := right C.y C.v
abbrev Q := right C.δ C.v
abbrev H := right C.n C.v
abbrev A₀ := left C.a C.v
abbrev B₀ := left C.b C.v
abbrev P₀ := right C.p C.v
abbrev Q₀ := right C.q C.v
abbrev H₀ := right C.h C.v
abbrev W := slope (source C).width C.v

def radius := Real.sqrt (5*(Z C)^2+2*(B C)^2+(P C)^2+2*(Q C)^2)
def budget := radius C + 2*P C + 2*Q C + W C - Z C - 2*B C - H C

theorem bv : C.b < C.v := C.bs.trans (C.su.trans C.uv)
theorem ab : C.a < C.b := C.aξ.trans (C.ξπ.trans C.πb)
theorem yp : C.y < C.p := C.yj.trans C.jp
theorem vδ : C.v < C.δ := C.vy.trans ((yp C).trans (C.pN.trans C.Nδ))
theorem vh : C.v < C.h := C.vd.trans (C.dx.trans (C.xk.trans C.kh))
theorem av : C.a < C.v := (ab C).trans (bv C)
theorem vq : C.v < C.q := (vδ C).trans C.δq
theorem vp : C.v < C.p := C.vy.trans (yp C)
theorem vn : C.v < C.n := C.vγ.trans C.γn
theorem Za : Z C < A₀ C :=
  one_div_lt_one_div_of_lt (sub_pos.mpr (av C))
    (sub_lt_self _ (C.zpos.trans (C.zr.trans C.ra)))
theorem Bb : B C < B₀ C := lt_left C.πb (bv C)
theorem pP : P₀ C < P C :=
  one_div_lt_one_div_of_lt (sub_pos.mpr C.vy) (sub_lt_sub_right (yp C) _)
theorem qQ : Q₀ C < Q C :=
  one_div_lt_one_div_of_lt (sub_pos.mpr (vδ C)) (sub_lt_sub_right C.δq _)
theorem Hh : H C < H₀ C :=
  one_div_lt_one_div_of_lt (sub_pos.mpr (vh C)) (sub_lt_sub_right C.hn _)

theorem first : balance (source C).layout (source C).width C.u :=
  Pair.pin (source C) (source C).layout.cu
    ((source C).layout.uv.trans (source C).layout.vd)
    ((Origin.moved _ _ _).trans (C.four.zero _ _ (by decide) (by decide)))

theorem last : balance (source C).layout (source C).width C.v :=
  Pair.pin (source C) ((source C).layout.cu.trans (source C).layout.uv)
    (source C).layout.vd ((Origin.moved _ _ _).trans (C.fourH.zero _ _ (by decide) (by decide)))

end Band

end
end SPR.N9.TwoPrices
