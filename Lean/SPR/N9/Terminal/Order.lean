import SPR.N9.Terminal.Chart

/-!
# All forced inequalities, without comparing h and γ
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Frame
variable (C : Frame)

theorem origin : 0 < C.ω := sub_pos.mpr (C.ok.order false 0)
theorem ωα : C.ω < C.α :=
  sub_lt_sub_right (C.ok.bands false true true false 0 0 (by decide)) _
theorem αρ : C.α < C.ρ :=
  sub_lt_sub_right (C.ok.order true 0) _
theorem ωr : C.ω < C.r :=
  sub_lt_sub_right (C.ok.after false true 0 2 (by decide) (by decide)
    (by decide) (by decide)) _
theorem ρη : C.ρ < C.η :=
  sub_lt_sub_right (C.ok.bands true true false true 0 1 (by decide)) _
theorem ηξ : C.η < C.ξ :=
  sub_lt_sub_right (C.ok.order false 1) _
theorem ξπ : C.ξ < C.π :=
  sub_lt_sub_right (C.ok.bands false false true true 1 1 (by decide)) _
theorem su : C.s < C.u :=
  sub_lt_sub_right (C.four.left 4 (by decide) (by decide)) _
theorem ui : C.u < C.i :=
  sub_lt_sub_right (C.four.before true false 1 (by decide) (by decide)) _
theorem iK : C.i < C.K :=
  sub_lt_sub_right (C.ok.bands true false false false 1 2 (by decide)) _
theorem Kv : C.K < C.v :=
  sub_lt_sub_right (C.fourH.after false false 2 (by decide) (by decide)) _
theorem vd : C.v < C.d :=
  sub_lt_sub_right (C.fourH.right 5 (by decide) (by decide)) _
theorem dx : C.d < C.x :=
  sub_lt_sub_right (C.five.left 5 (by decide) (by decide)) _
theorem xk : C.x < C.k :=
  sub_lt_sub_right (C.five.before false true 2 (by decide) (by decide)) _
theorem kY : C.k < C.Y :=
  sub_lt_sub_right (C.ok.bands false true true false 2 2 (by decide)) _
theorem Yγ : C.Y < C.γ :=
  sub_lt_sub_right (C.ok.order true 2) _
theorem γn : C.γ < C.n :=
  sub_lt_sub_right (C.ok.bands true true false true 2 3 (by decide)) _
theorem ny : C.n < C.y :=
  sub_lt_sub_right (C.six.after false true 3 (by decide) (by decide)) _
theorem yj : C.y < C.j :=
  sub_lt_sub_right (C.six.right 7 (by decide) (by decide)) _
theorem jp : C.j < C.p :=
  sub_lt_sub_right (C.seven.left 7 (by decide) (by decide)) _
theorem pN : C.p < C.N :=
  sub_lt_sub_right (C.seven.before false false 3 (by decide) (by decide)) _
theorem Nδ : C.N < C.δ :=
  sub_lt_sub_right (C.ok.bands false false true true 3 3 (by decide)) _
theorem δq : C.δ < C.q :=
  sub_lt_sub_right (C.sevenH.after true true 3 (by decide) (by decide)) _
theorem ql : C.q < C.l :=
  sub_lt_sub_right (C.sevenH.right 8 (by decide) (by decide)) _
theorem ρc : C.ρ < C.c :=
  sub_lt_sub_right (C.ok.after true true 0 3 (by decide) (by decide)
    (by decide) (by decide)) _
theorem cπ : C.c < C.π :=
  sub_lt_sub_right (C.ok.before true true 1 3 (by decide) (by decide)
    (by decide) (by decide)) _
theorem kh : C.k < C.h :=
  sub_lt_sub_right (C.ok.after false true 2 6 (by decide) (by decide)
    (by decide) (by decide)) _
theorem hn : C.h < C.n :=
  sub_lt_sub_right (C.ok.before false true 3 6 (by decide) (by decide)
    (by decide) (by decide)) _
theorem δO : C.δ < C.O :=
  sub_lt_sub_right (C.ok.order true 3) _

end Frame

end
end SPR.N9.Terminal
