import SPR.N9.PinCone.Four
import SPR.N9.PinCone.Bill

/-!
# Extending to the entire positive interval before the late pair

The two early roots need not lie left of the point of evaluation. They
are absorbed by the first two differences taken at the same later node.
-/
namespace SPR.N9.PinCone
open Set Polynomial
noncomputable section
variable {r s p q l k w v h : ℝ} {f g : ℝ → ℝ} {P E : ℝ[X]}

theorem Strong.plus (hf : Strong s p f) (hg : Strong s p g) {c : ℝ} (hc : 0 < c) :
    Strong s p (fun t => f t + c*g t) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨_,ha.add ((Cone.constant c hc.le).mul hb),?_⟩
  intro t ht
  refine ⟨add_pos (ea t ht).1 (mul_pos hc (eb t ht).1),?_⟩
  dsimp only
  rw [(ea t ht).2,(eb t ht).2]
  ring

/-- Retain the two early Newton coefficients. Their positivity
will be used again for an upper bound at the last cubic root. -/
theorem early_steps (hf : Strong 0 p f)
    (hr : r < w) (hs : s < w) (hw : w ∈ Ioo 0 p) :
    ∃ a b, ContinuousOn a (Ioo 0 p) ∧ Strong 0 p b ∧ 0 < a w ∧
      Step 0 p w (fun t => (t - r) * (t - s) * f t) a ∧ Step 0 p w a b := by
  obtain ⟨u,hu,eu⟩ := hf.step hw
  obtain ⟨y,hy,ey⟩ := hu.step hw
  let a := fun t => (t-s+(w-r))*f t + (w-r)*(w-s)*u t
  have ha : ContinuousOn a (Ioo 0 p) :=
    (((continuousOn_id.sub continuousOn_const).add continuousOn_const).mul hf.cont).add
      (continuousOn_const.mul hu.cont)
  have hb := (hf.plus hu (add_pos (sub_pos.mpr hs) (sub_pos.mpr hr))).plus hy
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs))
  refine ⟨a,_,ha,hb,?_,?_,?_⟩
  · have h₁ := sub_pos.mpr hs
    have h₂ := sub_pos.mpr hr
    have h₃ := hf.pos hw
    have h₄ := hu.pos hw
    unfold a
    positivity
  · intro t ht
    unfold a
    linear_combination (w-r)*(w-s) * eu t ht
  · intro t ht
    unfold a
    linear_combination (w-s+(w-r)) * eu t ht + (w-r)*(w-s) * ey t ht

theorem early (hd : P.natDegree ≤ 4) (hf : Strong 0 p f)
    (hr : r < w) (hs : s < w) (hg : ContinuousOn g (Ioo 0 p))
    (hw : w ∈ Ioo 0 p) (hv : v ∈ Ioo 0 p)
    (he : ∀ t ∈ Ioo 0 p, P.eval t =
      (h - t) * ((t - r) * (t - s) * f t) + ((t - w) * (t - v)) ^ 2 * g t) :
    ∃ c u, P.coeff 4 < c ∧ Strong 0 p u ∧
      ∀ t ∈ Ioo 0 p, g t = c + (t - h) * u t := by
  obtain ⟨a,b,ha,hb,_,ea,eb⟩ := early_steps hf hr hs hw
  exact four_steps hd ha hb ea eb hg hw hv he

def plain (k l p q : ℝ) (E : ℝ[X]) (t : ℝ) :=
  k*(l-t)*E.eval t / ((p-t)*(q-t))^2

theorem base (hk : 0 < k) (hpq : p ≤ q) (hql : q ≤ l)
    (hc : ∀ i, 0 ≤ E.coeff i) (he : ∀ t, 0 < t → 0 < E.eval t) :
    Strong 0 p (plain k l p q E) := by
  have u := Cone.pole (s := 0) q hpq
  have a := (Cone.constant (s := 0) (p := p) 1 zero_le_one).add
    ((Cone.constant _ (sub_nonneg.mpr hql)).mul u)
  have b := (Cone.constant (s := 0) (p := p) k hk.le).mul (ordinary le_rfl hc)
  refine ⟨_,((b.mul a).mul u).mul (.pole p le_rfl),?_⟩
  intro t ht
  have h₁ := sub_pos.mpr ht.2
  have h₂ := sub_pos.mpr (ht.2.trans_le hpq)
  have h₃ := sub_nonneg.mpr hql
  have h₄ := he t ht.1
  constructor
  · positivity
  · unfold plain
    field_simp
    ring

end
end SPR.N9.PinCone
