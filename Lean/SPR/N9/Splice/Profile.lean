import SPR.N9.Splice.Two

/-!
# A common strictly increasing width profile with a variable constant
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {u : Run K b} {v : Run J f}

structure Profile where
  F : ℝ[X]
  H : Bool → ℝ[X]
  W : ℝ → ℝ
  inc : StrictMonoOn W (Ici 0)

structure Fits (M : Profile) (x : ℝ) (u : Run K b) (a : ℝ) : Prop where
  low : u.A false false = M.F
  odd : ∀ m, u.A true m = M.H m
  pos : 0 < a
  price : ∀ t, (u.A false true).eval t = M.F.eval t + a * (M.W t - x)

namespace Fits

variable {M : Profile} {x y a c : ℝ}

theorem shared (h : Fits M x u a) (j : Fits M y v c) : Shared u v :=
  ⟨h.low.trans j.low.symm,fun m ↦ (h.odd m).trans (j.odd m).symm⟩

theorem falling (h : Fits M x u a) (j : Fits M y v c)
    (hn : x ≠ y) (ha : c ≤ a) {s t : ℝ} (hs : 0 ≤ s) (hlt : s < t)
    (hz : gap u v s ≤ 0) : gap u v t < 0 := by
  have hw := M.inc hs (hs.trans hlt.le) hlt
  rw [gap,h.price,j.price] at hz ⊢
  rcases ha.eq_or_lt with he|hp
  · subst c
    apply lt_of_le_of_ne (by linarith only [hz])
    intro eq
    exact hn (mul_left_cancel₀ h.pos.ne' (by linarith only [eq] : a * x = a * y))
  linarith only [hz,mul_pos (sub_pos.mpr hp) (sub_pos.mpr hw)]

end Fits

end
end SPR.N9.Splice
