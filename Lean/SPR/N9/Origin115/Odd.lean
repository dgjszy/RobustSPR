import SPR.N9.Origin115.Free

/-!
# The other ordinary width at the marked point between c and ξ
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8 SPR.N9.Twelve
variable (C : Chart)

def oddGap := C.ε+C.ξ-C.η

theorem odd_diff : C.oddGap = (C.ok.physical false).gap := by
  change _ = C.D.z false false 0 + C.D.z false false 1 - C.zero - C.D.z false true 1
  unfold oddGap ε ξ η
  ring

theorem odd_open : 0 < C.oddGap ∧ C.u+C.oddGap < C.β := by
  rw [C.odd_diff]
  refine ⟨(C.ok.physical false).gap_pos,?_⟩
  have he : C.D.z false false 2 + (C.ok.physical false).gap < C.D.z false true 2 :=
    (C.ok.physical false).room
  unfold u β
  linarith only [he]

theorem odd_reserve :
    C.lead false false*((C.u-C.w)*(C.N-C.w)) <
      C.lead false true*((C.β-C.w-C.oddGap)*(C.ν-C.w)) := by
  have he := (C.ok.physical false).strict C.three.pos.le
  rw [C.odd_diff]
  unfold u N β ν w
  simp only [sub_sub_sub_cancel_right]
  exact he

theorem wβ : C.w < C.β := C.ws.trans (C.sd.trans (C.dx.trans C.xβ))
theorem wν : C.w < C.ν := C.wβ.trans (C.βh.trans C.hν)
theorem wε : C.ε < C.w := C.ordered.trans (C.τp.trans C.τw)
theorem wπ : C.w < C.π := C.wξ.trans C.ξπ
theorem wu : C.w < C.u := C.wπ.trans (C.πi.trans C.iu)
theorem wN : C.w < C.N := C.wm.trans C.mN

def oddFactor := (C.β-C.w)/(C.β-C.w-C.oddGap)
theorem odd_strict : 1 < C.oddFactor := by
  have hk : 0 < C.β-C.w-C.oddGap := by linarith only [C.wu,C.odd_open.2]
  exact (one_lt_div hk).mpr (sub_lt_self _ C.odd_open.1)

end
end SPR.N9.Pole44.Chart
