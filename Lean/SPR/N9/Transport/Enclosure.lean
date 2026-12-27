import SPR.N9.Transport.Box
import SPR.N9.Transport.Stability

/-!
# Between the original shifted endpoints, every independent choice is stable
-/

namespace SPR.N9.Transport

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

open Set

variable {a : ℝ[X]} {c r : ℝ} (h : Reference K b)

/-- The true lower even first root, before translation. -/
def start (h : Reference K b) := root h.stable false false 0

theorem start_pos : 0 < start h := root_pos _ _ _ _

theorem least (e u : Bool) (i : Fin 4) : start h ≤ root h.stable e u i := by
  cases e
  · refine le_trans ?_ ((root_order h.stable false u).monotone (Fin.zero_le i))
    cases u
    · exact le_rfl
    exact (band_order h.stable h false 0).le
  exact (before_odd h.stable false u (Fin.zero_le i)).le

/-- Enclosing the graph is sufficient even at a closed interval endpoint. -/
def trapped (K : Box 9) (c : ℝ) (a : ℝ[X]) : Prop :=
  ∀ e t, 0 ≤ t → (edge K e false).eval (t+c) ≤ (axial e a).eval t ∧
    (axial e a).eval t ≤ (edge K e true).eval (t+c)

theorem root_inside (hc : c ≤ start h) (ha : trapped K c a)
    (e : Bool) (i : Fin 4) :
    ∃ t ∈ Icc (root h.stable e (early i) i-c) (root h.stable e (!early i) i-c),
      (axial e a).eval t = 0 := by
  have hp (u : Bool) := sub_nonneg.mpr (hc.trans (least h e u i))
  have hl := (ha e _ (hp false)).1
  have hu := (ha e _ (hp true)).2
  rw [sub_add_cancel,root_eval] at hl hu
  have hs := sub_le_sub_right (band_order h.stable h e i).le c
  cases he : early i
  · rw [he] at hs
    exact intermediate_value_Icc' hs (axial e a).continuous.continuousOn ⟨hu,hl⟩
  rw [he] at hs
  exact intermediate_value_Icc hs (axial e a).continuous.continuousOn ⟨hu,hl⟩

theorem stable_member (hc : c ≤ start h) (hz : c = start h → 0 < a.coeff 0)
    (hm : a.Monic) (hd : a.natDegree = 9) (ht : 0 < a.coeff 8)
    (ha : trapped K c a) : IsHurwitz a := by
  choose e he heval using root_inside h hc ha false
  choose o ho hoval using root_inside h hc ha true
  have h₁ (i j) (hij : i ≤ j) : e i < o j :=
    (he i).2.trans_lt ((sub_lt_sub_right (before_odd h.stable _ _ hij) c).trans_le (ho j).1)
  have h₂ (i j) (hij : i < j) : o i < e j :=
    (ho i).2.trans_lt ((sub_lt_sub_right (before_even h.stable _ _ hij) c).trans_le (he j).1)
  have hp (i) : 0 < e i := by
    have hx : start h ≤ root h.stable false (early i) i := least h false _ _
    rcases hc.eq_or_lt with h₀|h₀
    · apply lt_of_le_of_ne ((sub_nonneg.mpr (hc.trans hx)).trans (he i).1)
      intro hf
      have hh : (evenAxis a).eval (e i) = 0 := heval i
      rw [← hf,← coeff_zero_eq_eval_zero,coeff_evenAxis] at hh
      simp [(hz h₀).ne'] at hh
    exact (sub_pos.mpr (h₀.trans_le hx)).trans_le (he i).1
  exact stable_of_bands hm hd ht e o hp h₁ h₂ heval hoval

theorem trap (hs : K.Stable) (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : (box K hc hr).Contains a) : trapped K c a := by
  intro e t ht
  have hh := edge_bounds ha e ht
  rw [physical hs,physical hs,lower_end,upper_end,eval_add,eval_mul,eval_C,
    taylor_eval,taylor_eval] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hp := eval_mono_of_coeff (a := 0) (b := width K e)
    (by intro i; rw [coeff_zero]; exact width_nonneg _ _ _) (add_nonneg ht hc)
  rw [eval_zero] at hp
  have hm : (if e then (1 : ℝ) else r) ≤ 1 := by split <;> first | rfl | exact hu
  have hi := mul_le_of_le_one_left hp hm
  rw [width,eval_sub] at hi ⊢
  linarith only [hi]

theorem pos_eight (hs : K.Stable) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (ha : (box K hc hr).Contains a) : 0 < a.coeff 8 := by
  have h₈ := (coeff_bounds ha false 4).1
  rw [physical hs,lower_end,quartic hs,axial_coeff] at h₈
  norm_num at h₈
  exact (edge_lead hs _ _).trans_le h₈

theorem stable (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hl : c < start h) : (box K hc hr).Stable := by
  intro a ha
  exact stable_member h hl.le (fun he ↦ (hl.ne he).elim) ha.1 ha.2.1
    (pos_eight h.stable hc hr ha) (trap h.stable hc hr hu ha)

end
end SPR.N9.Transport

