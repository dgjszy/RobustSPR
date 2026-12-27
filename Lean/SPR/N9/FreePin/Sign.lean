import SPR.N9.FreePin.Forbid

/-!
# Isolating the three readings with competing signs
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

def Q (t : ℝ) := (C.sheet false true).eval t

theorem hi_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ C.Q t := by
  rw [Q,sheet,taylor_eval]
  exact (C.ok.sheet _ _).nonneg _ (add_nonneg ht C.pos.le)

theorem same {t : ℝ} (h : (C.H true).eval t = 0 ∨ (C.F false).eval t = 0) :
    C.toll t = C.base.eval t := by
  rw [← C.old_read,bid,old,eval_mul]
  rcases h with h|h <;> simp [h]

theorem sign_test {W : ℝ[X]} (hw : W.natDegree ≤ 8)
    (start : W.eval 0 = 0) (first : W.eval C.ω = 0) (third : W.eval C.α = 0)
    (hz : 0 ≤ W.eval C.z) (hη : 0 ≤ W.eval C.η)
    (front : W.eval C.π = 0) (middle : W.eval C.K = 0) (hx : W.eval C.x = 0)
    (hY : W.eval C.Y = 0) (hγ : W.eval C.γ = 0)
    (hN : W.eval C.N ≤ 0) (hδ : W.eval C.δ ≤ 0)
    (ha : C.bid W C.a ≤ 0) (hv : C.bid W C.v ≤ 0) (hy : C.bid W C.y ≤ 0) :
    C.Tests W := by
  have hηp := C.zpos.trans (C.za.trans C.aη)
  have hp := hηp.trans (C.ηπ.trans (C.πK.trans (C.Kx.trans
    (C.xk.trans (C.kY.trans (C.Yγ.trans C.γN))))))
  refine ⟨hw,?_,?_,?_,?_,ha,?_,?_,?_,hv,?_,?_,?_,hy,?_,?_⟩
  · simp [bid,start,toll,C.Hplus]
  · rw [bid,C.same (.inl (by simp [C.Hminus])),first,zero_mul,add_zero]
    exact le_of_lt C.signω
  · rw [bid,C.same (.inr (by simp [F,taylor_eval,α,C.ok.root])),third,zero_mul,add_zero]
    exact le_of_lt C.signα
  · have h : (C.sheet true false).eval C.z = 0 := by
      rw [sheet,taylor_eval,z,sub_add_cancel]
      exact C.first.zero _ _ (by decide) (by decide)
    rw [bid,toll,h,mul_zero,zero_add]
    exact mul_nonneg hz (C.hi_nonneg _ C.zpos.le)
  · rw [bid,C.same (.inl (by simp [C.Hminus]))]
    exact add_nonneg (le_of_lt C.signη) (mul_nonneg hη (C.hi_nonneg _ hηp.le))
  · simp [bid,front,toll,C.Fplus]
  · simp [bid,middle,toll,C.Hplus]
  · have h : (C.sheet true false).eval C.x = 0 := by
      rw [sheet,taylor_eval,x,sub_add_cancel]
      exact C.five.zero _ _ (by decide) (by decide)
    simp [bid,hx,toll,h]
  · rw [bid,C.same (.inr (by simp [F,taylor_eval,Y,C.ok.root])),hY,zero_mul,add_zero]
    exact le_of_lt C.signY
  · simp [bid,hγ,toll,C.Fplus]
  · rw [bid,toll,show (C.H false).eval C.N = 0 by simp [C.Hplus],
      zero_mul,zero_mul,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg hN (C.hi_nonneg _ hp.le)
  · rw [bid,toll,show (C.F true).eval C.δ = 0 by simp [C.Fplus],
      mul_zero,zero_mul,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg hδ (C.hi_nonneg _ (hp.trans C.Nδ).le)

end
end SPR.N9.FreePin.Layout
