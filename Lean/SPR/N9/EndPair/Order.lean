import SPR.N9.EndPair.Positions

/-!
# Strict order from the same nine positive rows
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem origin : 0 < C.α := C.zp false false 0 (by decide)
theorem αρ : C.α < C.ρ :=
  C.adjacent false 0 (by decide)
theorem ρη : C.ρ < C.η :=
  C.band false true true false 0 0 (by decide) (by decide)
theorem ηξ : C.η < C.ξ :=
  C.adjacent true 0 (by decide)
theorem ξπ : C.ξ < C.π :=
  C.band true true false true 0 1 (by decide) (by decide)
theorem πu : C.π < C.u :=
  C.after 7 false true 1 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem us : C.u < C.s :=
  C.right 7 3 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem sv : C.s < C.v :=
  C.left 6 3 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem vi : C.v < C.i :=
  C.before 6 false false 1 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem iK : C.i < C.K :=
  C.band false false true true 1 1 (by decide) (by decide)
theorem Kf : C.K < C.f :=
  C.after 5 true true 1 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem fd : C.f < C.d :=
  C.right 5 4 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem dg : C.d < C.g :=
  C.left 4 4 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem gB : C.g < C.B :=
  C.before 4 true false 1 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem BY : C.B < C.Y :=
  C.band true false false false 1 2 (by decide) (by decide)
theorem Yγ : C.Y < C.γ :=
  C.adjacent false 2 (by decide)
theorem γL : C.γ < C.L :=
  C.band false true true false 2 2 (by decide) (by decide)
theorem Lw : C.L < C.w :=
  C.after 3 true false 2 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem wj : C.w < C.j :=
  C.right 3 6 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem jp : C.j < C.p :=
  C.left 2 6 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem pN : C.p < C.N :=
  C.before 2 true true 2 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem Nδ : C.N < C.δ :=
  C.band true true false true 2 3 (by decide) (by decide)
theorem δq : C.δ < C.q :=
  C.after 1 false true 3 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem ql : C.q < C.l :=
  C.right 1 7 (by decide)
    (by cases C.late <;> decide) (by cases C.late <;> decide) (by cases C.late <;> decide)
theorem lz : C.l < C.z :=
  C.wm 7 8 (by decide) (by decide) (by decide)
theorem δO : C.δ < C.O := C.adjacent false 3 (by decide)
theorem OW : C.O < C.W := C.band false false true true 3 3 (by decide) (by decide)

end Chart

end
end SPR.N9.EndPair
