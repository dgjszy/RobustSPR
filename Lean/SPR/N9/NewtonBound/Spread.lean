import SPR.N9.NewtonBound.Rate
import SPR.N9.PinCone.Early

/-!
# Four removals leave two powers

Pay for the two early roots at the first repeated node w. Each
remaining removal lowers the allowed number of powers by one.
-/
namespace SPR.N9.NewtonBound
noncomputable section
open Set Polynomial PinCone
variable {p r s w v h : ℝ} {f g d : ℝ → ℝ} {P : ℝ[X]}

theorem absorb (hf : Form p 4 d f) (hr : r < w) (hs : s < w) (hw : w ∈ Ioo 0 p) :
    ∃ a b, ContinuousOn a (Ioo 0 p) ∧ Form p 4 d b ∧
      Step 0 p w (fun t => (t - r) * (t - s) * f t) a ∧ Step 0 p w a b := by
  obtain ⟨u, hu, eu⟩ := hf.step hw
  obtain ⟨y, hy, ey⟩ := hu.step hw
  let a := fun t => (t - s + (w - r)) * f t + (w - r) * (w - s) * u t
  have ha : ContinuousOn a (Ioo 0 p) :=
    (((continuousOn_id.sub continuousOn_const).add continuousOn_const).mul hf.continuous).add
      (continuousOn_const.mul hu.continuous)
  have hb := (hu.relax (m := 4) (by decide) (fun _ _ => le_rfl)).scale _
    (add_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hr.le))
  have hc := (hy.relax (m := 4) (by decide) (fun _ _ => le_rfl)).scale _
    (mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hs.le))
  refine ⟨a, _, ha, (hf.add hb).add hc, ?_, ?_⟩
  · intro t ht
    unfold a
    linear_combination (w - r) * (w - s) * eu t ht
  · intro t ht
    unfold a
    linear_combination (w - s + (w - r)) * eu t ht + (w - r) * (w - s) * ey t ht

theorem spread (hd : P.natDegree ≤ 4) (hf : Form p 4 d f)
    (hr : r < w) (hs : s < w) (hg : ContinuousOn g (Ioo 0 p))
    (hw : w ∈ Ioo 0 p) (hv : v ∈ Ioo 0 p)
    (he : ∀ t ∈ Ioo 0 p, P.eval t =
      (h - t) * ((t - r) * (t - s) * f t) + ((t - w) * (t - v)) ^ 2 * g t) :
    ∃ c R, Form p 2 d R ∧ ∀ t ∈ Ioo 0 p, g t = c + (t - h) * R t := by
  obtain ⟨a, b, ha, hb, ea, eb⟩ := absorb hf hr hs hw
  have e (t : ℝ) (ht : t ∈ Ioo 0 p) :
      P.eval t = (h - t) * ((t - r) * (t - s) * f t) +
        (t - w) * ((t - w) * ((t - v) * ((t - v) * g t))) := by
    rw [he _ ht]
    ring
  have cv := (continuousOn_id.sub (continuousOn_const (c := v))).mul hg
  have cvv := (continuousOn_id.sub (continuousOn_const (c := v))).mul cv
  have cw := (continuousOn_id.sub (continuousOn_const (c := w))).mul cvv
  obtain ⟨A, d₁, _, e₁⟩ := remove_step (n := 3) hd ea ha cw hw e
  obtain ⟨B, d₂, _, e₂⟩ := remove_step (n := 2) d₁ eb hb.continuous cvv hw e₁
  obtain ⟨u, hu, eu⟩ := hb.step hv
  obtain ⟨R, hR, eR⟩ := hu.step hv
  obtain ⟨C', d₃, _, e₃⟩ := remove_step (n := 1) d₂ eu hu.continuous cv hv e₂
  obtain ⟨D, d₄, _, e₄⟩ := remove_step (n := 0) d₃ eR hR.continuous hg hv e₃
  refine ⟨D.coeff 0, R, hR, ?_⟩
  intro t ht
  have eq : D.eval t = D.coeff 0 := by
    calc
      _ = (C (D.coeff 0)).eval t := congrArg (eval t) (eq_C_of_natDegree_le_zero d₄)
      _ = _ := eval_C
  linarith only [eq, e₄ t ht]

end
end SPR.N9.NewtonBound
