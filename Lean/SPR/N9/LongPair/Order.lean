import SPR.N9.LongPair.Chart

/-!
# Strict order in the physical chart, leaving W and e unordered
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

theorem origin : 0 < C.α := root_pos _ _ _ _
theorem αρ : C.α < C.ρ :=
  band_order C.R.ref.stable C.R.ref false 0
theorem ρη : C.ρ < C.η :=
  level_order C.R.ref.stable false true true false 0 0 (by decide)
theorem ηξ : C.η < C.ξ :=
  band_order C.R.ref.stable C.R.ref true 0
theorem ξπ : C.ξ < C.π :=
  level_order C.R.ref.stable true true false true 0 1 (by decide)
theorem πu : C.π < C.u :=
  C.three.after false true 1 (by decide) (by decide)
theorem us : C.u < C.s :=
  C.three.right 3 (by decide) (by rw [C.degree]; decide)
theorem sv : C.s < C.v :=
  C.four.left 3 (by decide) (by decide)
theorem vi : C.v < C.i :=
  C.four.before false false 1 (by decide) (by decide)
theorem iK : C.i < C.K :=
  level_order C.R.ref.stable false false true true 1 1 (by decide)
theorem Kf : C.K < C.f :=
  C.fourH.after true true 1 (by decide) (by decide)
theorem fd : C.f < C.d :=
  C.fourH.right 4 (by decide) (by rw [C.degree]; decide)
theorem dg : C.d < C.g :=
  C.five.left 4 (by decide) (by decide)
theorem gB : C.g < C.B :=
  C.five.before true false 1 (by decide) (by decide)
theorem BY : C.B < C.Y :=
  level_order C.R.ref.stable true false false false 1 2 (by decide)
theorem Yγ : C.Y < C.γ :=
  band_order C.R.ref.stable C.R.ref false 2
theorem γL : C.γ < C.L :=
  level_order C.R.ref.stable false true true false 2 2 (by decide)
theorem Lw : C.L < C.w :=
  C.six.after true false 2 (by decide) (by decide)
theorem wj : C.w < C.j :=
  C.six.right 6 (by decide) (by rw [C.degree]; decide)
theorem jp : C.j < C.p :=
  C.seven.left 6 (by decide) (by decide)
theorem pN : C.p < C.N :=
  C.seven.before true true 2 (by decide) (by decide)
theorem Nδ : C.N < C.δ :=
  level_order C.R.ref.stable true true false true 2 3 (by decide)
theorem δq : C.δ < C.q :=
  C.sevenH.after false true 3 (by decide) (by decide)
theorem ql : C.q < C.l :=
  C.sevenH.right 7 (by decide) (by rw [C.degree]; decide)
theorem lz : C.l < C.z :=
  C.R.w_lt (by decide) (by decide) (by rw [C.degree]; decide)
theorem ze : C.z < C.e :=
  C.eight.left 8 (by decide) (by decide)
theorem eo : C.e < C.o :=
  C.eight.before true false 3 (by decide) (by decide)
theorem ρc : C.ρ < C.c :=
  C.R.weak_after (j := 2) false true 0 (by decide) (by rw [C.degree]; decide)
    (opposite C.R false 2 (by decide) (by rw [C.degree]; decide) (by decide))
theorem cπ : C.c < C.π :=
  C.R.weak_before (j := 2) false true 1 (by decide) (by rw [C.degree]; decide) (by decide)
    (opposite C.R false 2 (by decide) (by rw [C.degree]; decide) (by decide))
theorem Bh : C.B < C.h :=
  C.R.weak_after (j := 5) true false 1 (by decide) (by rw [C.degree]; decide)
    (opposite C.R true 5 (by decide) (by rw [C.degree]; decide) (by decide))
theorem hL : C.h < C.L :=
  C.R.weak_before (j := 5) true false 2 (by decide) (by rw [C.degree]; decide) (by decide)
    (opposite C.R true 5 (by decide) (by rw [C.degree]; decide) (by decide))
theorem lW : C.l < C.W :=
  C.R.weak_before (j := 7) true true 3 (by decide) (by rw [C.degree]; decide) (by decide)
    (opposite C.R true 7 (by decide) (by rw [C.degree]; decide) (by decide))
theorem Wo : C.W < C.o :=
  band_order C.R.ref.stable C.R.ref true 3
theorem δO : C.δ < C.O :=
  band_order C.R.ref.stable C.R.ref false 3
theorem OW : C.O < C.W :=
  level_order C.R.ref.stable false false true true 3 3 (by decide)

theorem qW : C.q < C.W := C.ql.trans C.lW

end Chart

end
end SPR.N9.LongPair
