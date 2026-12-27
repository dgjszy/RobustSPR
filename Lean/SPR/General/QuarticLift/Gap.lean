import SPR.General.QuarticLift.Source

/-!
# Uniform gap for the old pair of highest coefficients
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)} {R P : ℝ}

/-- The quartic gap at the root of the odd part. -/
def Gap (J : RawBox (m + 1)) (R P : ℝ) : Prop :=
  ∀ v ∈ Icc J.lower J.upper, top (rest v) < top v * (R - P * top v)

def residual (R P : ℝ) (v : RowSpace (m + 1)) (w x : ℂ) : ℂ :=
  (top v : ℂ) * (R - P * top v) - back (rest v) w - (R - 2 * P * top v) * x - P * x ^ 2

theorem residual_continuous (R P : ℝ) :
    Continuous (fun p : (ℂ × ℂ) × RowSpace (m + 1) ↦ residual R P p.2 p.1.1 p.1.2) := by
  have hb : Continuous (fun p : (ℂ × ℂ) × RowSpace (m + 1) ↦ back (rest p.2) p.1.1) :=
    continuous_back.comp ((continuous_rest.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_fst))
  unfold residual
  fun_prop

set_option maxHeartbeats 1000000 in
theorem Gap.bound (hg : Gap J R P) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Icc J.lower J.upper, ∀ w x : ℂ, ‖w‖ < r →
      ‖x‖ ≤ ‖w * residual R P v w 0‖ →
      2 * ‖x‖ < top v ∧ 0 < (residual R P v w x).re := by
  have hc := residual_continuous (m := m) R P
  have ho : IsOpen {y : ℂ × ℂ | ∀ v ∈ Icc J.lower J.upper,
      2 * ‖y.2‖ < top v ∧ 0 < (residual R P v y.1 y.2).re} :=
    isOpen_universal_compact
      (p := fun y : (ℂ × ℂ) × RowSpace (m + 1) ↦
        2 * ‖y.1.2‖ < top y.2 ∧ 0 < (residual R P y.2 y.1.1 y.1.2).re)
      (isCompact_Icc (a := J.lower) (b := J.upper))
      ((isOpen_lt (show Continuous (fun y : (ℂ × ℂ) × RowSpace (m+1) ↦
          2 * ‖y.1.2‖) by fun_prop) (continuous_top.comp continuous_snd)).inter
        (isOpen_lt (continuous_const (y := (0 : ℝ))) (Complex.continuous_re.comp hc)))
  have h0 : (0, 0) ∈ {y : ℂ × ℂ | ∀ v ∈ Icc J.lower J.upper,
      2 * ‖y.2‖ < top v ∧ 0 < (residual R P v y.1 y.2).re} := by
    intro v hv
    have ht : 0 < top v := (J.positive _).trans_le (hv.1 _)
    simpa [residual, ← Complex.ofReal_mul, ← Complex.ofReal_sub, sub_pos] using
      And.intro ht (hg v hv)
  obtain ⟨d, hd, hs⟩ := Metric.isOpen_iff.mp ho (0, 0) h0
  have hr : Continuous (fun p : ℂ × RowSpace (m + 1) ↦ residual R P p.2 p.1 0) :=
    hc.comp (f := fun p : ℂ × RowSpace (m + 1) ↦ ((p.1, 0), p.2))
      (show Continuous (fun p : ℂ × RowSpace (m + 1) ↦ ((p.1, 0), p.2)) by fun_prop)
  have hu : IsOpen {w : ℂ | ∀ v ∈ Icc J.lower J.upper, ‖w * residual R P v w 0‖ < d} :=
    isOpen_universal_compact (isCompact_Icc (a := J.lower) (b := J.upper))
      (isOpen_lt (continuous_fst.fun_mul hr).norm (continuous_const (y := d)))
  obtain ⟨r, hr, he⟩ := Metric.isOpen_iff.mp hu 0 (by intro v _; simpa using hd)
  refine ⟨min r d, lt_min hr hd, fun v hv w x hw hx ↦ ?_⟩
  have hmem : w ∈ Metric.ball (0 : ℂ) r := by simpa using (lt_min_iff.mp hw).1
  have hxb : ‖x‖ < d := hx.trans_lt (he hmem v hv)
  have hpair : (w, x) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) d := by
    simpa [Metric.mem_ball, Prod.dist_eq] using And.intro (lt_min_iff.mp hw).2 hxb
  exact hs hpair v hv

end
end SPR.General.QuarticLift
