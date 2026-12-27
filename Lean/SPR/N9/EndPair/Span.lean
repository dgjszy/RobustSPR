import SPR.N9.EndPair.Remote
import SPR.N9.EndPair.Product

/-!
# Normalized moving pole and the reciprocal frame of the last two contacts
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

open RightEven SecPair

def span : Span := ⟨C.p,C.q,C.pq⟩
abbrev S (t : ℝ) := C.span.shift t
theorem pp : 0 < C.p := C.xp 2 (by decide)
theorem αi : C.α < C.i := C.band false false false false 0 1 (by decide) (by decide)
theorem iY : C.i < C.Y := C.band false false false false 1 2 (by decide) (by decide)
theorem ip : 0 < C.i := C.origin.trans C.αi
theorem ξp : 0 < C.ξ := C.zp true true 0 (by decide)
theorem πi : C.π < C.i := C.πu.trans (C.us.trans (C.sv.trans C.vi))
theorem ξK : C.ξ < C.K := C.ξπ.trans (C.πi.trans C.iK)
theorem Kγ : C.K < C.γ := C.Kf.trans (C.fY.trans C.Yγ)
theorem mD : 0 < 2*C.Y-C.i := by linarith only [C.ip,C.iY]
def m := C.Y^2/(2*C.Y-C.i)
theorem im : C.i ≤ C.m := by
  rw [m,le_div_iff₀ C.mD]
  linarith only [sq_nonneg (C.Y-C.i)]
theorem mY : C.m < C.Y := by
  rw [m,div_lt_iff₀ C.mD]
  linarith only [mul_pos (C.ip.trans C.iY) (sub_pos.mpr C.iY)]
theorem m_eq : C.m*(C.m-C.i) = (C.Y-C.m)^2 := by
  have h : C.m*(2*C.Y-C.i) = C.Y^2 := div_mul_cancel₀ _ C.mD.ne'
  linarith only [h]

def P : Frame :=
  ⟨C.span,C.α,C.i,C.Y,C.γ,C.N,C.δ,C.W,C.m,C.origin,C.αi,C.iY,C.Yγ,C.γp,C.pN,
    C.Nδ,C.δq,C.qW,C.im,C.mY.trans (C.Yγ.trans C.γp)⟩

theorem joint : Down (C.S C.h * C.S C.m * (C.S C.g)⁻¹ * (C.S C.L)⁻¹) :=
  Contraction.joint C.span (C.gB.trans C.Bh) C.hL (C.Lw.trans (C.wj.trans C.jp))
    (C.pay C.mY C.m_eq)

end Chart

end
end SPR.N9.EndPair
