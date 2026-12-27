import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic

/-!
# Positive Newton differences from generators

On an open interval close constants, positive translates and poles to
the right under addition and multiplication. Taking a Newton remainder
at any interior point preserves the resulting cone. This includes
repeated nodes without a limiting argument for the inequalities.
-/
namespace SPR.N9.PinCone
open Set
noncomputable section

inductive Cone (s p : ℝ) : (ℝ → ℝ) → Prop
  | constant (c : ℝ) (hc : 0 ≤ c) : Cone s p (fun _ => c)
  | linear (a : ℝ) (ha : a ≤ s) : Cone s p (fun t => t-a)
  | pole (b : ℝ) (hb : p ≤ b) : Cone s p (fun t => 1/(b-t))
  | add {f g} : Cone s p f → Cone s p g → Cone s p (fun t => f t + g t)
  | mul {f g} : Cone s p f → Cone s p g → Cone s p (fun t => f t * g t)

variable {s p z : ℝ} {f g : ℝ → ℝ}

theorem Cone.nn (hf : Cone s p f) {t : ℝ} (ht : t ∈ Ioo s p) : 0 ≤ f t := by
  induction hf with
  | constant _ h => exact h
  | linear _ h => exact sub_nonneg.mpr (h.trans ht.1.le)
  | pole _ h => exact (one_div_pos.mpr (sub_pos.mpr (ht.2.trans_le h))).le
  | add _ _ a b => exact add_nonneg a b
  | mul _ _ a b => exact mul_nonneg a b

theorem Cone.cont (hf : Cone s p f) : ContinuousOn f (Ioo s p) := by
  induction hf with
  | constant => exact continuousOn_const
  | linear => exact continuousOn_id.sub continuousOn_const
  | pole _ h =>
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun _ ht => (sub_pos.mpr (ht.2.trans_le h)).ne')
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

/-- No division by the distance between consecutive nodes. -/
def Step (s p z : ℝ) (f g : ℝ → ℝ) :=
  ∀ t ∈ Ioo s p, f t = f z + (t-z)*g t

theorem Cone.step (hf : Cone s p f) (hz : z ∈ Ioo s p) :
    ∃ g, Cone s p g ∧ Step s p z f g := by
  induction hf with
  | constant c _ =>
    exact ⟨_,.constant 0 le_rfl,fun _ _ => by simp⟩
  | linear a _ =>
    exact ⟨_,.constant 1 zero_le_one,fun _ _ => by ring⟩
  | pole b hb =>
    have hv := sub_pos.mpr (hz.2.trans_le hb)
    refine ⟨_,(Cone.constant _ (one_div_pos.mpr hv).le).mul (.pole b hb),?_⟩
    intro t ht
    have hu := sub_pos.mpr (ht.2.trans_le hb)
    dsimp only
    field_simp
    ring
  | add _ _ a b =>
    obtain ⟨u,hu,eu⟩ := a
    obtain ⟨v,hv,ev⟩ := b
    refine ⟨_,hu.add hv,?_⟩
    intro t ht
    dsimp only
    rw [eu t ht,ev t ht]
    ring
  | @mul f g hf hg a b =>
    obtain ⟨u,hu,eu⟩ := a
    obtain ⟨v,hv,ev⟩ := b
    refine ⟨_,(hu.mul hg).add ((.constant _ (hf.nn hz) : Cone s p _).mul hv),?_⟩
    intro t ht
    dsimp only
    rw [eu t ht,ev t ht]
    ring

end
end SPR.N9.PinCone
