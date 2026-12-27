import SPR.N8.Reverse567.Frame
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Simple weak roots cannot coincide with a selected endpoint

The two nonnegative spectra would have the same interior minimum.
Their difference would then have zero derivative despite a simple zero.
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open Set Filter

namespace Frame

variable {B : Frame} (H : B.Data)

private theorem common {x : ℝ} (hx : 0 < x) {P Q F : ℝ → ℝ}
    (hp : ∀ t, 0 < t → 0 ≤ P t) (hq : ∀ t, 0 < t → 0 ≤ Q t)
    (dp : DifferentiableAt ℝ P x) (dq : DifferentiableAt ℝ Q x)
    (df : DifferentiableAt ℝ F x) (he : ∀ t, P t - Q t = (x - t) * F t)
    (hn : F x ≠ 0) (hz : P x = 0) : False := by
  have hz' : Q x = 0 := by simpa [hz] using he x
  have mp : IsLocalMin P x := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [hz]
    exact hp _ ht
  have mq : IsLocalMin Q x := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [hz']
    exact hq _ ht
  have h₁ := dp.hasDerivAt.sub dq.hasDerivAt
  rw [mp.hasDerivAt_eq_zero dp.hasDerivAt,mq.hasDerivAt_eq_zero dq.hasDerivAt] at h₁
  have h₂ := ((hasDerivAt_const x x).sub (hasDerivAt_id' x)).mul df.hasDerivAt
  have hf : P - Q = fun t => (x-t)*F t := funext he
  change HasDerivAt (P - Q) _ x at h₁
  rw [hf] at h₁
  apply hn
  simpa using (h₁.unique h₂).symm

theorem differentiable (B : Frame) (e o : Bool) (t : ℝ) :
    DifferentiableAt ℝ (B.corner e o) t := by
  cases e <;> cases o <;>
    unfold corner even odd Layout.X Layout.T <;>
    simp only [Bool.false_eq_true,↓reduceIte,Layout.lowE,Layout.highE,Layout.lowH,Layout.highH] <;>
    fun_prop

include H

theorem atC : B.highE B.c ≠ 0 := by
  intro hz
  let F := fun t => t * (B.d-t) * (B.j-t) * B.D t
  refine common B.cp (H.nn true true) (H.nn true false)
    (B.differentiable _ _ _) (B.differentiable _ _ _) (F := F) ?_ ?_ ?_ ?_
  · unfold F D Layout.highH Layout.lowH
    fun_prop
  · intro t
    simp only [F,corner,Layout.T,odd,D,Bool.false_eq_true,↓reduceIte]
    ring
  · have hd := sub_pos.mpr B.cd
    have hj := sub_pos.mpr (B.cd.trans B.dj)
    exact (mul_pos (mul_pos (mul_pos B.cp hd) hj) (H.dp _ B.cp)).ne'
  · simp [corner,even,Layout.T,hz]

theorem atH : B.lowH B.h ≠ 0 := by
  intro hz
  let F := fun t => (B.r-t) * (B.s-t) * (B.l-t) * B.E t
  refine common B.hp (H.nn true false) (H.nn false false)
    (B.differentiable _ _ _) (B.differentiable _ _ _) (F := F) ?_ ?_ ?_ ?_
  · unfold F E Layout.highE Layout.lowE
    fun_prop
  · intro t
    simp only [F,corner,Layout.X,even,E,Bool.false_eq_true,↓reduceIte]
    ring
  · exact (mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (B.rs.trans B.sh))
      (sub_neg.mpr B.sh)) (sub_pos.mpr B.hl)) (H.ep _ B.hp)).ne'
  · simp [corner,odd,Layout.X,hz]

theorem Data.strict_ρc : B.ρ < B.c := by
  apply lt_of_le_of_ne B.ρc
  intro he
  apply atC H
  simp [Layout.highE,he]

theorem Data.strict_cπ : B.c < B.π := by
  apply lt_of_le_of_ne B.cπ
  intro he
  apply atC H
  simp [Layout.highE,he]

theorem Data.strict_kh : B.k < B.h := by
  apply lt_of_le_of_ne B.kh
  intro he
  apply atH H
  simp [Layout.lowH,he]

theorem Data.strict_hn : B.h < B.n := by
  apply lt_of_le_of_ne B.hn
  intro he
  apply atH H
  simp [Layout.lowH,he]

end Frame

end
end SPR.N8.Reverse567
