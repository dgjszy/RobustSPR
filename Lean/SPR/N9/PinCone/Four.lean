import SPR.N9.PinCone.Divide

/-!
# Newton extrapolation through two contact pairs

The remaining ratio has the form C + (t-h) R(t). The constant strictly
exceeds the quartic coefficient and every Newton difference of R is
positive. The statement allows the two locations to coincide.
-/
namespace SPR.N9.PinCone
open Set Polynomial
noncomputable section
variable {s p h w v : ℝ} {f g : ℝ → ℝ} {P : ℝ[X]}

theorem expand_steps {a b : ℝ → ℝ} (hd : P.natDegree ≤ 4)
    (ha : ContinuousOn a (Ioo s p)) (hb : Strong s p b)
    (ea : Step s p w f a) (eb : Step s p w a b)
    (hg : ContinuousOn g (Ioo s p)) (hw : w ∈ Ioo s p) (hv : v ∈ Ioo s p)
    (he : ∀ t ∈ Ioo s p, P.eval t = (h - t) * f t + ((t - w) * (t - v)) ^ 2 * g t) :
    ∃ (u r : ℝ → ℝ), Strong s p u ∧ Strong s p r ∧
      Step s p v b u ∧ Step s p v u r ∧
      ∀ t ∈ Ioo s p, g t = P.coeff 4 + u v + (t - h) * r t := by
  have e (t : ℝ) (ht : t ∈ Ioo s p) :
      P.eval t = (h-t) * f t + (t-w) * ((t-w) * ((t-v) * ((t-v) * g t))) := by
    rw [he _ ht]
    ring
  have cv : ContinuousOn (fun t => (t-v) * g t) (Ioo s p) :=
    (continuousOn_id.sub continuousOn_const).mul hg
  have cvv : ContinuousOn (fun t => (t-v) * ((t-v) * g t)) (Ioo s p) :=
    (continuousOn_id.sub continuousOn_const).mul cv
  have cw : ContinuousOn (fun t => (t-w) * ((t-v) * ((t-v) * g t))) (Ioo s p) :=
    (continuousOn_id.sub continuousOn_const).mul cvv
  obtain ⟨A,d₁,c₁,e₁⟩ := remove_step (n := 3) hd ea ha cw hw e
  obtain ⟨B,d₂,c₂,e₂⟩ := remove_step (n := 2) d₁ eb hb.cont cvv hw e₁
  obtain ⟨u,h₃,e₃'⟩ := hb.step hv
  obtain ⟨r,h₄,e₄'⟩ := h₃.step hv
  obtain ⟨C',d₃,c₃,e₃⟩ := remove_step (n := 1) d₂ e₃' h₃.cont cv hv e₂
  obtain ⟨D,d₄,c₄,e₄⟩ := remove_step (n := 0) d₃ e₄' h₄.cont hg hv e₃
  have ht₀ : D.coeff 0 = P.coeff 4 + u v := by
    rw [c₄,c₃,c₂,c₁]
    simp
  refine ⟨u,r,h₃,h₄,e₃',e₄',?_⟩
  intro t ht
  have ht' := e₄ t ht
  have eq : D.eval t = D.coeff 0 := by
    calc
      _ = (C (D.coeff 0)).eval t := congrArg (eval t) (eq_C_of_natDegree_le_zero d₄)
      _ = _ := eval_C
  rw [eq,ht₀] at ht'
  linear_combination -ht'

theorem four_steps {a b : ℝ → ℝ} (hd : P.natDegree ≤ 4)
    (ha : ContinuousOn a (Ioo s p)) (hb : Strong s p b)
    (ea : Step s p w f a) (eb : Step s p w a b)
    (hg : ContinuousOn g (Ioo s p)) (hw : w ∈ Ioo s p) (hv : v ∈ Ioo s p)
    (he : ∀ t ∈ Ioo s p, P.eval t = (h - t) * f t + ((t - w) * (t - v)) ^ 2 * g t) :
    ∃ (c : ℝ) (u : ℝ → ℝ), P.coeff 4 < c ∧ Strong s p u ∧
      ∀ t ∈ Ioo s p, g t = c + (t - h) * u t := by
  obtain ⟨u,r,hu,hr,_,_,e⟩ := expand_steps hd ha hb ea eb hg hw hv he
  exact ⟨_,r,lt_add_of_pos_right (P.coeff 4) (hu.pos hv),hr,e⟩

theorem four (hd : P.natDegree ≤ 4) (hf : Strong s p f)
    (hg : ContinuousOn g (Ioo s p)) (hw : w ∈ Ioo s p) (hv : v ∈ Ioo s p)
    (he : ∀ t ∈ Ioo s p, P.eval t = (h - t) * f t + ((t - w) * (t - v)) ^ 2 * g t) :
    ∃ (c : ℝ) (u : ℝ → ℝ), P.coeff 4 < c ∧ Strong s p u ∧
      ∀ t ∈ Ioo s p, g t = c + (t - h) * u t := by
  obtain ⟨a,ha,ea⟩ := hf.step hw
  obtain ⟨b,hb,eb⟩ := ha.step hw
  exact four_steps hd ha.cont hb ea eb hg hw hv he

end
end SPR.N9.PinCone
