import SPR.N9.PinCone.Cone
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A Newton cone with a derivative budget

The natural index counts remaining powers of the positive variable.
The second index accounts for the poles, with repetitions. Removing
a node never enlarges the pole budget.
-/
namespace SPR.N9.NewtonBound
open Set PinCone
noncomputable section

/-- Positive sums with a bound on the number of powers and the pole cost. -/
inductive Form (p : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | const (c : ℝ) (hc : 0 ≤ c) : Form p 0 (fun _ => 0) (fun _ => c)
  | add {n r f g} : Form p n r f → Form p n r g → Form p n r (fun t => f t + g t)
  | scale {n r f} (a : ℝ) (ha : 0 ≤ a) : Form p n r f → Form p n r (fun t => a * f t)
  | times {n r f} : Form p n r f → Form p (n + 1) r (fun t => t * f t)
  | pole {n r f} (b : ℝ) (hb : p ≤ b) : Form p n r f →
      Form p n (fun t => r t + 1 / (b - t)) (fun t => f t / (b - t))
  | relax {n m r u f} (h : n ≤ m) (hs : ∀ t ∈ Ioo 0 p, r t ≤ u t) :
      Form p n r f → Form p m u f

namespace Form
variable {p x z : ℝ} {r f : ℝ → ℝ} {n : ℕ}

theorem nn (h : Form p n r f) (hx : x ∈ Ioo 0 p) : 0 ≤ f x := by
  induction h with
  | const _ h => exact h
  | add _ _ i j => exact add_nonneg i j
  | scale _ h _ i => exact mul_nonneg h i
  | times _ i => exact mul_nonneg hx.1.le i
  | pole _ hb _ i => exact div_nonneg i (sub_nonneg.mpr (hx.2.le.trans hb))
  | relax _ _ _ i => exact i

theorem cost (h : Form p n r f) (hx : x ∈ Ioo 0 p) : 0 ≤ r x := by
  induction h with
  | const => exact le_rfl
  | add _ _ i _ | scale _ _ _ i | times _ i => exact i
  | pole _ hb _ i => exact add_nonneg i (one_div_pos.mpr (sub_pos.mpr (hx.2.trans_le hb))).le
  | relax _ hs _ i => exact i.trans (hs _ hx)

theorem step (h : Form p n r f) (hz : z ∈ Ioo 0 p) :
    ∃ g, Form p (n - 1) r g ∧ Step 0 p z f g := by
  induction h with
  | const c hc => exact ⟨_, const 0 le_rfl, fun _ _ => by simp⟩
  | add _ _ a b =>
    obtain ⟨f, hf, ef⟩ := a
    obtain ⟨g, hg, eg⟩ := b
    refine ⟨_, hf.add hg, fun t ht => ?_⟩
    dsimp only
    linear_combination ef _ ht + eg _ ht
  | scale a ha _ i =>
    obtain ⟨g, hg, eg⟩ := i
    refine ⟨_, hg.scale a ha, fun t ht => ?_⟩
    dsimp only
    linear_combination a * eg _ ht
  | times hf i =>
    obtain ⟨g, hg, eg⟩ := i
    refine ⟨_, hf.add ((hg.relax (Nat.sub_le _ _) (fun _ _ => le_rfl)).scale z hz.1.le),
      fun t ht => ?_⟩
    dsimp only
    linear_combination z * eg _ ht
  | @pole n r f b hb hf i =>
    obtain ⟨g, hg, eg⟩ := i
    have hp := sub_pos.mpr (hz.2.trans_le hb)
    have hc : Form p (n - 1) r (fun _ => f z / (b - z)) :=
      (const _ (div_nonneg (hf.nn hz) hp.le)).relax (Nat.zero_le _) (fun _ => hf.cost)
    refine ⟨_, (hg.add hc).pole b hb, fun t ht => ?_⟩
    have ht' := sub_pos.mpr (ht.2.trans_le hb)
    dsimp only
    rw [eg _ ht]
    field_simp
    ring
  | relax h hs _ i =>
    obtain ⟨g, hg, eg⟩ := i
    exact ⟨g, hg.relax (Nat.sub_le_sub_right h 1) hs, eg⟩

end Form
end
end SPR.N9.NewtonBound
