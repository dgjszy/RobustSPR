import SPR.N8.TailPeak.Frame
import SPR.N8.TailPeak.Maximum

/-!
# Fixing a common interior point for the two derivative tests
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five Set Filter Topology

/-- No strictness at the maximum is assumed. -/
structure Point extends Frame where
  t : ℝ
  mt : m < t
  tp : t < p
  peak : IsLocalMax (fun z => toFrame.K z/toFrame.W z) t

theorem Frame.obtain_point (F : Frame) : ∃ P : Point, P.toFrame = F := by
  have hp (x : ℝ) (hx : x ∈ Icc F.m F.p) : 0 < F.W x := F.wp (F.jm.trans_le hx.1)
  have hc : ContinuousOn (fun z => F.K z/F.W z) (Icc F.m F.p) := by
    apply ContinuousOn.div₀
    · unfold K Layout.S Layout.R Layout.V core Layout.X Twin.Pair.val Twin.quad
      fun_prop
    · unfold W
      fun_prop
    · exact fun x hx => (hp x hx).ne'
  obtain ⟨t,⟨ha,hb⟩,hm⟩ := interior F.mp hc
    (by rw [K,F.zm,zero_div]) (by rw [K,F.zp,zero_div])
    (fun x hx => div_nonneg (F.right x (F.pm'.trans_le hx.1)) (hp _ hx).le)
  exact ⟨⟨F,t,ha,hb,hm⟩,rfl⟩

namespace Point

variable (P : Point)

theorem tl : P.t < P.l := P.tp.trans P.pl
theorem jt : P.j < P.t := P.jm.trans P.mt
theorem ht : P.h < P.t := P.hm.trans P.mt
theorem yt : P.y < P.t := P.ym.trans P.mt
theorem xt : P.x < P.t := P.xm.trans P.mt
theorem dt : P.d < P.t := P.dx.trans P.xt
theorem st : P.s < P.t := P.sv.trans (P.vm.trans P.mt)
theorem ct : P.c < P.t := P.cs.trans P.st
theorem rt : P.r < P.t := P.ra.trans (P.ac.trans P.ct)
theorem τt : P.τ < P.t := P.τr.trans P.rt
theorem pos : 0 < P.t := P.pm'.trans P.mt
theorem spos' : 0 < P.S P.L P.t := P.sp P.ht P.tl
theorem lp : 0 < P.L.val P.t := pos_of_mul_pos_right
  (pos_of_mul_pos_right P.spos' (sq_nonneg _)) (sq_nonneg _)

end Point

end
end SPR.N8.TailPeak
