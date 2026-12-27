import SPR.N9.EndPair.Cuts

/-!
# Comparison signs at all finite physical band endpoints
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem joint_band (e u : Bool) (k : Fin 4) (h : 0 < C.D.z e u k) :
    Signed (tint e k == !u) (C.J.eval (C.D.z e u k)) := by
  have hp := (C.true_cross e u false k).pos_product (C.true_cross e u true k)
  have hs := (C.weak_cross e u k).right hp
  have he : Signed (!u) (((C.D.A e false).eval (C.D.z e u k)) +
      ((C.D.A e true).eval (C.D.z e u k))) := by
    have hz : (C.D.A e u).eval (C.D.z e u k) = 0 := C.M.root e u k
    cases u
    · rw [hz,zero_add]
      exact C.other e false k
    rw [hz,add_zero]
    exact C.other e true k
  have hz : (C.D.A e false).eval (C.D.z e u k) *
      (C.D.A e true).eval (C.D.z e u k) = 0 := by
    cases u <;> simp only [D,C.M.root,mul_zero,zero_mul]
  simp only [J,eval_add,eval_mul,eval_X]
  cases e
  · rw [hz,mul_zero,zero_mul,zero_add, mul_assoc (C.D.z false u k)]
    exact (hs.left h).mul he
  rw [hz,mul_zero,zero_mul,add_zero]
  exact hs.mul he

theorem band_sign (e u : Bool) (k : Fin 4) (h : live e u k) :
    Signed (tint (!e) k.rev == !u) (C.base.eval (C.A.z e u k)) := by
  have hp := C.src e u k h
  rw [A,Data.flip,C.turn hp]
  exact (C.joint_band (!e) u k.rev hp).left (pow_pos (inv_pos.mpr hp) _)

end Chart

end
end SPR.N9.EndPair
