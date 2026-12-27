import SPR.N9.EndPair.Interlace
import SPR.N9.Coupled.Three

/-!
# The same exchange in the actual reciprocal coordinates
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

open Coupled
theorem ξv : C.ξ < C.v := C.ξπ.trans (C.πu.trans (C.us.trans C.sv))
theorem vf : C.v < C.f := C.vi.trans (C.iK.trans C.Kf)
theorem fγ : C.f < C.γ := C.fd.trans (C.dg.trans (C.gB.trans (C.BY.trans C.Yγ)))
theorem fp₀ : C.f < C.p := C.fγ.trans C.γp

theorem early_order (h : C.late = .eight) : C.ρ < C.x 8 ∧ C.x 8 < C.ξ :=
  ⟨C.ρc.trans (C.left 8 2 (by decide) (by rw [h]; decide) (by decide)),
    C.before 8 true true 0 (by decide) (by rw [h]; decide) (by rw [h]; decide) (by decide)⟩

theorem start_bounds : C.ρ ≤ C.start ∧ C.start < C.ξ := by
  rw [start]
  split
  · rename_i h
    exact ⟨(C.early_order h).1.le,(C.early_order h).2⟩
  exact ⟨le_rfl,C.ρη.trans C.ηξ⟩

theorem move_exists : Nonempty (Move C.ρ C.start C.v C.f C.q C.W) := by
  rw [start]
  split
  · rename_i h
    obtain ⟨ra,aξ⟩ := C.early_order h
    have av := aξ.trans C.ξv
    have fq := C.fp₀.trans C.pq
    exact choose_move ra av C.vf fq C.qW
      (C.credit h ra av C.vf (C.fp₀.trans C.pN) (C.Nδ.trans C.δq) C.qW)
  exact ⟨⟨C.W,1,C.qW,le_rfl,le_rfl,one_mul _,one_mul _⟩⟩

def move := C.move_exists.some
abbrev farPole := C.move.w
theorem Oz : C.O < C.z :=
  (inv_lt_inv₀ (C.src false false 3 (by decide)) (C.M.wp 1 le_rfl (by decide))).mpr
    (C.M.xBetween false 0).1

end
end SPR.N9.EndPair.Chart
