import SPR.N9.FreeTable.Pages
import SPR.N8.Panels.Interpret

/-!
# Restore the real inputs to the coefficient formula
-/

noncomputable section
namespace SPR.N9.FreeTable
open SPR.N8 Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open Panels (vec)

def Tier.real (s : Tier) (m : ℝ) : Rates ℝ :=
  ⟨if s.t = 0 then m else s.t,s.v,s.r,s.k,s.j⟩

private abbrev numeral (i : ℕ) : OfNat ℝ i := ⟨(i : ℝ)⟩

set_option maxHeartbeats 1200000 in
theorem actual (s : Tier) (z : Zone) (C b m o a : ℝ) :
    (raw z s.args).eval (vec C b m o a) = formula z (s.real m) C b m o a := by
  have h (i : ℕ) [h : OfNat ℝ i] (e : (i : ℝ) = OfNat.ofNat i) : numeral i = h := by
    cases h
    exact congrArg OfNat.mk e
  have he : (raw z s.args).eval (vec C b m o a) =
      @formula ℝ _ _ _ (numeral 1) (numeral 2) z (s.real m) C b m o a := by
    unfold Tier.real raw Tier.args
    split <;> cases z <;> rfl
  rw [h 1 Nat.cast_one,h 2 (by norm_num)] at he
  exact he

def Sound (r : Row ℝ) := r.I - r.J - r.K ≤ 2 * Real.sqrt (r.J * r.K)

theorem source_sound (p : Page) (s : Tier) (C b m o a : ℝ)
    (h : ((p.source s).eval (vec C b m o a)).Good) :
    Sound (formula p.zone (s.real m) C b m o a) := by
  rw [← actual]
  unfold Page.source at h
  dsimp only at h
  split at h
  · refine le_trans ?_ (show 0 ≤ _*Real.sqrt _ by positivity)
    have hh := h.2.2
    simpa only [Row.eval,value,Nat.cast_zero,mul_zero,Real.sqrt_zero,sub_zero] using! hh
  exact h.2.2


end SPR.N9.FreeTable
end
