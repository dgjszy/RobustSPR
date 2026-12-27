import SPR.N9.LongPair.Places
import SPR.N9.Coupled.Fall

/-!
# The relocated root lies on an existing upper double contact
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

open Terminal Set Topology

theorem descending (b : Mark C.R 2 false) (he : C.start = b.x) :
    C.Lp.eval C.start = 0 ∧ (derivative C.Lp).eval C.start < 0 := by
  have hz : (C.sheet true true).eval C.start = 0 := by
    rw [he]; exact b.zero _ _ (by decide) (by decide)
  have hj : C.J.eval C.start = 0 := by rw [C.new_value,sub_self,zero_mul,mul_zero,zero_mul]
  have hd : (derivative (C.sheet true true)).eval C.start = 0 := by
    have hp : 0 < C.start := he.symm ▸ b.pos
    have hm : IsLocalMin (fun t => (C.sheet true true).eval t) C.start := by
      filter_upwards [Ioi_mem_nhds hp] with t ht
      rw [hz]
      exact (full_sheet C.R.ref true true).nonneg _ (le_of_lt ht)
    exact hm.hasDerivAt_eq_zero ((C.sheet true true).hasDerivAt _)
  have hs := C.R.opposite_pos b.live
  rw [b.cell] at hs
  have hs' : 0 < (C.sheet false false).eval C.start := by rw [he]; exact hs
  rw [C.cross]
  constructor
  · rw [eval_add,eval_mul,eval_mul (p := C.J),hz,hj,mul_zero,zero_mul,zero_add]
  apply Coupled.fall_at hz hd hj hs'
  exact Coupled.fall (mul_pos C.move.pos C.weight_pos) C.start_bounds.2 C.ξπ
    (C.πu.trans (C.us.trans (C.sv.trans (C.vi.trans C.iK))))
    (C.Kf.trans C.fγ) (C.γL.trans (C.Lw.trans (C.wj.trans (C.jp.trans C.pN))))
    C.Nδ (C.δq.trans C.move.pw)

theorem new_gateway (a : Mark C.R 0 true) (b : Mark C.R 2 false) (he : C.start = b.x) :
    Nonempty (Gateway C.Lp false C.α C.r C.start C.ξ) := by
  have ht := a.right 1 (by decide) (by rw [C.degree]; decide)
  have ha : C.r < C.start := he.symm ▸ b.left 1 (by decide) (by decide)
  obtain ⟨hz,hd⟩ := C.descending b he
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := Coupled.neighbors ha C.start_bounds.2 hz hd
  have hs := C.R.joint_sign a.live
  rw [a.cell] at hs
  have hs' : Signed false (C.Lp.eval a.x) := by
    rw [C.kept (a.zero _ _ (by decide) (by decide))]; exact hs
  exact ⟨⟨a.x,a.x,x,y,y,a.after false false 0 (by decide) (by decide),le_rfl,
    ht.trans hx.1,hx.2.trans hy.1,le_rfl,hy.2,hx.1,hy.1,hs',hs',h₁,h₂,h₂⟩⟩

end
end SPR.N9.LongPair.Chart
