import SPR.N9.Terminal.Weak

/-!
# The sign table for all terminal transitions
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Frame
variable (C : Frame)

theorem sign0 : Signed true (C.base.eval 0) := by
  rw [base,taylor_eval,zero_add]
  exact at_H C.ok false 0

theorem signω : Signed false (C.base.eval C.ω) := by
  rw [base,taylor_eval,ω,sub_add_cancel]
  exact at_H C.ok true 0

theorem signα : Signed false (C.base.eval C.α) := by
  rw [base,taylor_eval,α,sub_add_cancel]
  exact at_F C.ok C.lop false 0



theorem signρ : Signed true (C.base.eval C.ρ) := by
  rw [base,taylor_eval,ρ,sub_add_cancel]
  exact at_F C.ok C.lop true 0

theorem signη : Signed true (C.base.eval C.η) := by
  rw [base,taylor_eval,η,sub_add_cancel]
  exact at_H C.ok true 1

theorem signξ : Signed false (C.base.eval C.ξ) := by
  rw [base,taylor_eval,ξ,sub_add_cancel]
  exact at_H C.ok false 1

theorem signπ : Signed false (C.base.eval C.π) := by
  rw [base,taylor_eval,π,sub_add_cancel]
  exact at_F C.ok C.lop true 1

theorem signu : Signed false (C.base.eval C.u) := by
  rw [base,taylor_eval,u,sub_add_cancel]
  exact contact C.ok C.four

theorem signi : Signed true (C.base.eval C.i) := by
  rw [base,taylor_eval,i,sub_add_cancel]
  exact at_F C.ok C.lop false 1

theorem signK : Signed true (C.base.eval C.K) := by
  rw [base,taylor_eval,K,sub_add_cancel]
  exact at_H C.ok false 2

theorem signv : Signed false (C.base.eval C.v) := by
  rw [base,taylor_eval,v,sub_add_cancel]
  exact contact C.ok C.fourH

theorem signx : Signed true (C.base.eval C.x) := by
  rw [base,taylor_eval,x,sub_add_cancel]
  exact contact C.ok C.five

theorem signk : Signed false (C.base.eval C.k) := by
  rw [base,taylor_eval,k,sub_add_cancel]
  exact at_H C.ok true 2

theorem signY : Signed false (C.base.eval C.Y) := by
  rw [base,taylor_eval,Y,sub_add_cancel]
  exact at_F C.ok C.lop false 2

theorem signγ : Signed true (C.base.eval C.γ) := by
  rw [base,taylor_eval,γ,sub_add_cancel]
  exact at_F C.ok C.lop true 2

theorem signn : Signed true (C.base.eval C.n) := by
  rw [base,taylor_eval,n,sub_add_cancel]
  exact at_H C.ok true 3

theorem signy : Signed false (C.base.eval C.y) := by
  rw [base,taylor_eval,y,sub_add_cancel]
  exact contact C.ok C.six

theorem signp : Signed true (C.base.eval C.p) := by
  rw [base,taylor_eval,p,sub_add_cancel]
  exact contact C.ok C.seven

theorem signN : Signed false (C.base.eval C.N) := by
  rw [base,taylor_eval,N,sub_add_cancel]
  exact at_H C.ok false 3

theorem signδ : Signed false (C.base.eval C.δ) := by
  rw [base,taylor_eval,δ,sub_add_cancel]
  exact at_F C.ok C.lop true 3

theorem signq : Signed true (C.base.eval C.q) := by
  rw [base,taylor_eval,q,sub_add_cancel]
  exact contact C.ok C.sevenH

end Frame

end
end SPR.N9.Terminal
