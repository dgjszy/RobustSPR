import SPR.N9.EndPair.Contacts
import SPR.N9.Coupled.Fall
import SPR.N9.Terminal.Gateway

/-!
# The eighth raw point becomes the moved descending crossing
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

open Terminal Set Topology

theorem descending (h : C.late = .eight) :
    C.Lp.eval C.start = 0 ∧ (derivative C.Lp).eval C.start < 0 := by
  have he : C.start = C.x 8 := by simp [start,h]
  have hz : (C.sheet true true).eval C.start = 0 := by
    rw [he]; exact C.pinned 8 (by decide) (by rw [h]; decide) (by rw [h]; decide)
  have hj : C.newJ.eval C.start = 0 := by rw [C.new_value,sub_self,zero_mul,mul_zero,zero_mul]
  have hp : 0 < C.start := by rw [he]; exact C.xp 8 (by decide)
  have hd : (derivative (C.sheet true true)).eval C.start = 0 := by
    have hm : IsLocalMin (fun t => (C.sheet true true).eval t) C.start := by
      filter_upwards [Ioi_mem_nhds hp] with t ht
      rw [hz]
      exact C.nonneg true true ht
    exact hm.hasDerivAt_eq_zero ((C.sheet true true).hasDerivAt _)
  have hs : 0 < (C.sheet false false).eval C.start := by
    apply lt_of_le_of_ne (C.nonneg _ _ hp)
    intro e
    have hh := (C.pin_sign 8 (C.tp _ (by decide))).ne
    rw [← he,C.original,eval_add,eval_mul,eval_mul (p := C.F true*C.H true),hz,
      ← e,mul_zero,mul_zero,zero_add] at hh
    exact hh rfl
  rw [C.cross]
  constructor
  · rw [eval_add,eval_mul,eval_mul (p := C.newJ),hz,hj,mul_zero,zero_mul,zero_add]
  apply Coupled.fall_at hz hd hj hs
  exact Coupled.fall (mul_pos C.move.pos C.weight_pos) C.start_bounds.2 C.ξπ
    (C.πu.trans (C.us.trans (C.sv.trans (C.vi.trans C.iK))))
    (C.Kf.trans C.fγ) (C.γL.trans (C.Lw.trans (C.wj.trans (C.jp.trans C.pN))))
    C.Nδ (C.δq.trans C.move.pw)

theorem new_gateway (h : C.late = .eight) :
    Nonempty (Gateway C.Lp false C.α C.r C.start C.ξ) := by
  have ht := C.right 9 1 (by decide) (by decide) (by rw [h]; decide) (by decide)
  have ha : C.r < C.start := by
    rw [start,if_pos h]; exact C.left 8 1 (by decide) (by rw [h]; decide) (by decide)
  obtain ⟨hz,hd⟩ := C.descending h
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := Coupled.neighbors ha C.start_bounds.2 hz hd
  have hs : Signed false (C.Lp.eval (C.x 9)) := by
    rw [C.kept (C.atPin 9 (C.tp _ (by decide)) false (by rw [h]; decide) (by rw [h]; decide))]
    have hh := C.pin_sign 9 (C.tp _ (by decide))
    rw [h] at hh
    exact hh
  have ax := C.after 9 false false 0 (by decide) (by rw [h]; decide) (by rw [h]; decide)
  exact ⟨⟨_,_,x,y,y,ax,le_rfl,ht.trans hx.1,hx.2.trans hy.1,le_rfl,
    hy.2,hx.1,hy.1,hs,hs,h₁,h₂,h₂⟩⟩

end
end SPR.N9.EndPair.Chart
