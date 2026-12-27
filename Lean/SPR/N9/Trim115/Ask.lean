import SPR.N9.Trim115.Early

/-!
# Use the true even surplus to lower the weak root
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N9.Twelve
variable (C : Chart)

def cut :=
  let b := C.α+C.i-C.ρ-C.π
  C.β+2*b^2/(C.β-C.τ+3*b)

theorem cut_height {P : Twin.Pair} (hp : C.Joint P) {L : Twin.Pair}
    (he : (C.capture hp.index L).FirstPart) :
    C.β < C.cut ∧ C.cut < C.h := by
  let b := C.α+C.i-C.ρ-C.π
  have hb : 0 < b := he.even
  have hg : C.k+b < C.γ := he.side
  have hv := C.τr.trans (C.rc.trans (C.cd.trans (C.dx.trans C.xβ)))
  have hd : 0 < C.β-C.τ+3*b := by linarith only [hb,hv]
  have hj : C.γ < C.nearest := lt_min C.γj C.γν
  have ha : C.β+b < C.nearest := (add_lt_add_left C.βk b).trans (hg.trans hj)
  change C.β < C.β+2*b^2/(C.β-C.τ+3*b) ∧ C.β+2*b^2/(C.β-C.τ+3*b) < C.h
  exact ⟨lt_add_of_pos_right _ (div_pos (by positivity) hd),
    lt_sub_iff_add_lt'.mp ((div_lt_iff₀ hd).mpr (C.move_left hp hb ha))⟩

structure Early (P L : Twin.Pair) : Prop where
  joint : C.Joint P
  short : Ratio115.Short (C.realFifth joint.index L)
  lower : C.lower joint.index L < (C.capture joint.index L).entry
  height : C.β < C.cut ∧ C.cut < C.h
  price : (C.realFifth joint.index L).ask C.cut <
    (C.capture joint.index L).initial*(C.cut-C.τ)

theorem short_test (i : C.row = 6) : ∃ P L, C.Early P L := by
  obtain ⟨P,hp⟩ := C.joint_of_six i
  obtain ⟨L,hv,hl,_⟩ := C.both_pay i
  let F := C.realFifth i L
  have he := hv.early_cost (C.single_matches i L)
  have b := (Room115.odd_single C i L).first_budget
  have hh : Room115.Shared F := ⟨Fifth115.required hv he F,b,F.main hv b⟩
  have ht := C.cut_height hp (L := L) he
  exact ⟨P,L,hp,⟨hh,F.universal_window hv b⟩,hl,ht,
    F.at_lower hv b ((C.capture i L).τβ.trans ht.1) ht.2⟩

end
end SPR.N9.Pole44.Chart
