import SPR.N9.Pole44.Peaks

/-!
# Supply the lower monic quartic and cubic at the same scale
-/
namespace SPR.N9.Pole44
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8
namespace Chart
variable (C : Chart)

open SPR.N8.Lower44

theorem lower_F (t : ℝ) :
    (C.F false).eval t = C.lead true false * quartic C.α C.i C.k C.n t := by
  rw [C.evalF0,quartic]
  ring

theorem lower_J (t : ℝ) :
    (C.J true).eval t = -C.lead false true * t * cubic C.η C.β C.ν t := by
  rw [C.evalJ1,cubic]
  ring

theorem farEnd : C.weight false*C.E.eval C.η ≤ -quartic C.α C.i C.k C.n C.η := by
  have hh := C.below C.ρη (C.ηb.trans (C.bc.trans (C.cw.trans (C.wξ.trans C.ξπ))))
  rw [C.evalE,C.lower_F]
  apply le_of_mul_le_mul_left _ (C.sp false)
  rw [← mul_assoc,C.cancelE,scale]
  linarith only [mul_neg_of_pos_of_neg C.hp hh]

theorem actual {L : SPR.N8.Twin.Pair} (H : C.Fact L) (t : ℝ) :
    C.fiveLayout.S L t = C.fiveLayout.X t * quartic C.α C.i C.k C.n t +
      C.fiveLayout.T t * (C.gain false * cubic C.η C.β C.ν t) := by
  apply mul_left_cancel₀ (C.sp false).ne'
  rw [← H,C.read,C.lower_F,C.lower_J,gain,Five.Layout.T,TailPeak.core]
  have he := C.cancelC false
  unfold scale at *
  linear_combination -(t*((C.fiveLayout.c-t)*(C.fiveLayout.d-t)*(C.fiveLayout.j-t)) *
    C.lead false true * cubic C.η C.β C.ν t)*he

def roots (he : C.row = 7) {L : SPR.N8.Twin.Pair} (H : C.Fact L) : Lower44.Roots (C.peak he L H) :=
  ⟨C.α,C.i,C.k,C.n,C.η,C.β,C.ν,C.gain false,C.gp _,C.αp,
    C.ατ.trans (C.τr.trans (C.ra.trans (C.aρ.trans C.ρη))),
    C.ηb.trans (C.bc.trans (C.cw.trans (C.wξ.trans (C.ξπ.trans C.πi)))),
    C.iu.trans C.uv,C.xβ,C.βk,C.ky,
    C.kγ.trans (C.γj.trans (C.jδ.trans C.δn)),
    C.actual H,C.farEnd⟩
end Chart
end
end SPR.N9.Pole44
