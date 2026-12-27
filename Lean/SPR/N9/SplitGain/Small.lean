import SPR.N9.SplitGain.Grid
import SPR.N9.SplitGain.Gap

/-!
# The static comparisons written in actual root distances
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


def τ := L.r / L.a
def m := L.a - L.r
def x := L.s - L.a
def w := L.v - L.u
def β := (L.v - L.a) * (L.u - L.r) - L.τ * L.m * L.x
def Υ := L.τ * L.m ^ 2 * L.x
def β₀ := L.x * L.β - L.Υ
def T₀ := (L.u - L.r) * (1 + L.r) * (L.r * L.β + L.β₀)
def D₀ := (L.u - L.s) * (2 + L.a + L.w) * (L.r * L.β + L.β₀) + (L.v - L.m) * L.s * L.β₀
def J₀ := (L.β - L.Υ) * L.D₀ - (L.u - L.s) * L.β * L.T₀
def C₀ := L.r * L.m * (L.v - L.a) * (L.s - L.r)

theorem mp : 0 < L.m := sub_pos.mpr L.ra
theorem xp : 0 < L.x := sub_pos.mpr L.as
theorem wp : 0 < L.w := sub_pos.mpr L.uv
theorem τp : 0 < L.τ := div_pos L.rp L.ap
theorem τ1 : L.τ < 1 := (div_lt_one L.ap).mpr L.ra
theorem x1 : L.x < 1 := by
  change L.s - L.a < 1
  linarith only [L.su,show L.u = L.a + 1 from L.stepEq]
theorem at_eq : L.a * L.τ = L.r := by rw [τ,mul_div_cancel₀ _ L.ap.ne']
theorem meq : L.a * (1 - L.τ) = L.m := by rw [mul_sub,mul_one,L.at_eq,m]
theorem vm : L.v - L.m = 1 + L.w + L.r := by
  unfold m w
  linarith only [show L.u = L.a + 1 from L.stepEq]
theorem vm_pos : 0 < L.v - L.m := by
  rw [L.vm]
  exact add_pos (add_pos one_pos L.wp) L.rp

theorem static (ha : L.a ≤ 2) :
    L.Υ ^ 2 * L.D₀ ≤ L.β₀ * L.J₀ ∧
    (L.C₀ * L.D₀ * (L.T₀ - L.D₀) ≤ L.s * (L.u - L.s) * L.J₀ * L.T₀ ∨
     L.C₀ * (L.v - L.a) ^ 2 * L.m * ((L.u - L.r) * L.D₀ - (L.u - L.s) * L.T₀) ≤
       L.s * L.β₀ * L.J₀ * (L.v - L.r)) := by
  have he := Cap.grid L.ap ha L.τp L.τ1 L.xp L.x1 L.wp
  have hu : L.u = L.a + 1 := L.stepEq
  have hm : 1 + L.m = L.u - L.r := by unfold m; linarith only [hu]
  have hv : 1 + L.w = L.v - L.a := by unfold w; linarith only [hu]
  have hxr : L.m + L.x = L.s - L.r := by unfold m x; ring
  have hx : 1 - L.x = L.u - L.s := by unfold x; linarith only [hu]
  have hvr : L.u - L.r + L.w = L.v - L.r := by unfold w; ring
  have hvm : L.v - L.a + L.r = L.v - L.m := by unfold m; ring
  have ha' : L.a + L.x = L.s := by unfold x; ring
  simp only [Cap.H₀,Cap.H₁,Cap.H₂,Cap.C,Cap.J,Cap.D,Cap.T,Cap.b,Cap.B,Cap.Y,Cap.m,
    Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat,L.at_eq,L.meq,hm,hv,hxr,hx,hvr,hvm,ha',
    sub_nonneg] at he
  exact he

end Frame

end
end SPR.N9.SplitGain

