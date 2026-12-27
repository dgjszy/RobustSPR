import SPR.N8.Orientation.Roots
import SPR.N8.Orientation.Signs
import SPR.N8.Early.Exclusion

/-!
# Reading the four-contact exclusion on a physical witness

The test uses selected indices only. The weak cells fix the actual corners
and signs; the source cells fix the complementary signs. There is no
condition on unselected contacts or on the gaps not used by the argument.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View

namespace Early

/-- The last row in the test can be omitted if the opposite weak end
has degree loss. Otherwise two distinct late double roots are required. -/
def Pattern (k : PhaseChart) (p q : ℕ) (d : Bool) (a b u v w y : Fin k.rows) : Prop :=
  startLoss k d = 0 ∧ a < b ∧ b < u ∧ u < v ∧ v < w ∧
  cell k p q d a = 1 ∧ cell k p q d b = 1 ∧ cell k p q d u = 2 ∧ cell k p q d v = 2 ∧
  cell k p q d w = 6 ∧ source k p q d b = 2 ∧ source k p q d u = 1 ∧
  source k p q d v = 3 ∧ (finishLoss k d = 1 ∨ w < y ∧ cell k p q d y = 6)

instance (k : PhaseChart) (p q : ℕ) (d : Bool) (a b u v w y : Fin k.rows) :
    Decidable (Pattern k p q d a b u v w y) := by unfold Pattern; infer_instance

end Early

namespace Witness

variable {K : Box 8} (W : Witness K)

theorem upper_zero_at (d : Bool) (i : Fin W.chart.rows)
    (hc : cell W.chart W.left W.right d i = 2 ∨ cell W.chart W.left W.right d i = 6) :
    (View.spectrum K W.poly d true true).eval (W.atNode d i) = 0 := by
  have hh := W.atNode_zero d i
  dsimp only at hh
  rcases hc with h | h <;> rw [h] at hh <;> exact hh

theorem ray (d e o : Bool) (h : startLoss W.chart d = 0) :
    Early.Ray (View.spectrum K W.poly d e o) := by
  refine ⟨W.spectrum_zero d e o h, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | hp
  · exact (W.spectrum_zero d e o h).le
  · exact W.spectrum_nonneg _ _ _ _ hp

/-- A common obstruction once the upper spectrum supplies a tangent bound. -/
theorem no_paid (d : Bool) {a b u v : Fin W.chart.rows} (hab : a < b) (huv : u < v)
    (ca : cell W.chart W.left W.right d a = 1) (cb : cell W.chart W.left W.right d b = 1)
    (cu : cell W.chart W.left W.right d u = 2) (cv : cell W.chart W.left W.right d v = 2)
    (sb : source W.chart W.left W.right d b = 2) (su : source W.chart W.left W.right d u = 1)
    (sv : source W.chart W.left W.right d v = 3)
    (hpaid : Early.Paid (View.spectrum K W.poly d true true)
      (W.atNode d a) (W.atNode d b) (W.atNode d u) (W.atNode d v)) : False := by
  let x := W.atNode d
  let L := View.spectrum K W.poly d true false
  let P := od d (oddAxis W.poly)
  have hz₁ (i : Fin W.chart.rows) (h : cell W.chart W.left W.right d i = 1) :
      L.eval (x i) = 0 := by
    have hh := W.atNode_zero d i
    dsimp only at hh
    rw [h] at hh
    exact hh
  have hm : StrictMono x := W.atNode_mono d
  have hp : 0 < P.eval (x b) := by
    have h := W.weak_odd d b
    rw [cb] at h
    exact h
  have hb : (H K d false).eval (x b) < 0 := by
    have h := W.actual_odd d b
    rw [cb,sb] at h
    exact h
  have hu : 0 < (H K d true).eval (x u) := by
    have h := W.actual_odd d u
    rw [cu,su] at h
    exact h
  have hv : (H K d true).eval (x v) < 0 := by
    have h := W.actual_odd d v
    rw [cv,sv] at h
    exact h
  obtain ⟨c₁,c₂,c₃,hbc,hcu,hvc,hcc,h₁,h₂,h₃⟩ := W.odd_roots d cb cu cv
  obtain ⟨z,hvz,hz⟩ := W.later_odd d v cv sv
  have hdb : (H K d true).eval (x b) < (D K d).eval (x b) := by
    rw [← eval_gap]
    linarith only [hb]
  have hdz : (D K d).eval z ≤ (H K d true).eval z := by
    rw [← eval_gap,hz,sub_zero]
  have hd : P.natDegree ≤ 3 := od_degree d (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  exact Early.exclude (W.atNode_pos d a) (hm hab) hbc hcu (hm huv) hvc hcc hvz hd hp h₁ h₂ h₃
    (D_degree K d) (D_nonneg K d) (H_degree K d true) (H_top K d W.stable true)
    hdb hu hv hdz (W.spectrum_nonneg d true false)
    (fun t _ ↦ spectrum_gap K d _ true t) (hz₁ a ca) (hz₁ b cb)
    hpaid

/-- The common two-corner spectrum contradiction applies in either
orientation, including an omitted physical endpoint. -/
theorem no_early (d : Bool) (a b u v w y : Fin W.chart.rows) :
    ¬ Early.Pattern W.chart W.left W.right d a b u v w y := by
  rintro ⟨hstart,hab,hbu,huv,hvw,ca,cb,cu,cv,cw,sb,su,sv,ht⟩
  let x := W.atNode d
  let S := View.spectrum K W.poly d true true
  have hm : StrictMono x := W.atNode_mono d
  have htail : Early.Tail S (x v) (x w) := by
    refine ⟨hm hvw,W.upper_zero_at d w (Or.inr cw),?_⟩
    have hd : S.natDegree + finishLoss W.chart d ≤ 8 := W.spectrum_degree _ _ _
    rcases ht with h | ⟨h,cy⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,x y,hm h,W.upper_zero_at d y (Or.inr cy)⟩
  apply W.no_paid d hab huv ca cb cu cv sb su sv
  intro k hk
  exact Early.residual_of_contacts (W.ray d true true hstart) (W.atNode_pos d a) (hm hab)
    (hm hbu) (hm huv) (W.upper_zero_at d u (Or.inl cu)) (W.upper_zero_at d v (Or.inl cv))
    htail hk

end Witness
end SPR.N8
