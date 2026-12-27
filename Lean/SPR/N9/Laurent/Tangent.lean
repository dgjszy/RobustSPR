import SPR.N9.Laurent.Other

/-!
# An actual zero identifies both value and derivative of the divided functions
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


open Filter Topology

theorem equal {b : Bool} {g S : ℝ → ℝ} {t a d : ℝ} (ht : F.A.y < t)
    (hf : HasDerivAt g a t) (hg : HasDerivAt (F.test b) d t)
    (he : ∀ z, F.A.y < z → F.divs b z * g z = S (z - F.I.ρ))
    (hp : ∀ z, 0 < z → 0 ≤ S z + F.B.δ * F.B.X z * F.B.E.eval z)
    (hz : S (t - F.I.ρ) + F.B.δ * F.B.X (t - F.I.ρ) * F.B.E.eval (t - F.I.ρ) = 0) :
    g t = F.test b t ∧ a = d := by
  have h₀ : g t = F.test b t := by
    apply mul_left_cancel₀ (F.divPos (b := b) ht).ne'
    rw [he t ht,F.testEq b _ ht,F.Xeq,F.evalE]
    linarith only [hz]
  have hm : IsLocalMin (fun z => g z - F.test b z) t := by
    filter_upwards [lt_mem_nhds ht] with z hu
    simp only [h₀,sub_self,sub_nonneg]
    apply le_of_mul_le_mul_left _ (F.divPos (b := b) hu)
    rw [he z hu,F.testEq b _ hu,F.Xeq,F.evalE]
    linarith only [hp _ (F.B.ypos.trans (F.moved hu))]
  exact ⟨h₀,sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hf.sub hg))⟩

theorem equalLeft (b : Bool) {a d : ℝ}
    (hf : HasDerivAt (fun t => F.G b t * F.Z t ^ 2) a F.A.m)
    (hg : HasDerivAt (F.test b) d F.A.m) :
    F.G b F.A.m * F.Z F.A.m ^ 2 = F.test b F.A.m ∧ a = d := by
  apply F.equal (S := F.B.S F.B.L) F.A.ym hf hg (fun _ => F.first b) F.B.left
  rw [show F.A.m - F.I.ρ = F.B.m from add_sub_cancel_right _ _]
  exact F.left

theorem equalRight (b : Bool) (H : F.Factor) {a d : ℝ}
    (hf : HasDerivAt (fun t => F.G b t * F.line t ^ 2 + F.J b H.C H.σ t) a F.A.p)
    (hg : HasDerivAt (F.test b) d F.A.p) :
    F.G b F.A.p * F.line F.A.p ^ 2 + F.J b H.C H.σ F.A.p = F.test b F.A.p ∧ a = d := by
  apply F.equal (S := F.B.q) F.A.yp hf hg (fun _ => F.second b H) F.B.right
  rw [show F.A.p - F.I.ρ = F.B.p from add_sub_cancel_right _ _]
  exact F.B.end_at

end Frame

end
end SPR.N9.Laurent

