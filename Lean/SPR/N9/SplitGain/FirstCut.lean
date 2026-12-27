import SPR.N9.SplitGain.FirstPoles

/-!
# The entire first pole expansion with its cubic residual
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open PolePair

def lowPair (t : ℝ) := L.P₁ / (L.r - t) - L.P₂ / (L.s - t)
def lowNext := L.P₁ * (L.r - 2 * L.u - 2 * L.v) - L.P₂ * (L.s - 2 * L.u - 2 * L.v)

theorem first_cut :
    ∃ S : Atom L.u L.k L.h, Cut L.u L.v L.r L.s L.k
      (fun t ↦ -M L.ξ L.A t * L.Z t) (fun t ↦ L.lowPair t + S.f t)
      (L.P₁ - L.P₂ + S.m) (L.lowNext + S.next L.v) := by
  obtain ⟨S,hS⟩ := L.high₀
  have er : M L.ξ L.A L.r = value L.u L.v L.ξ L.A L.r * PolePair.W L.u L.v L.r :=
    (div_mul_cancel₀ _ (wp L.ru.ne L.rv.ne).ne').symm
  have es : M L.ξ L.A L.s = value L.u L.v L.ξ L.A L.s * PolePair.W L.u L.v L.s :=
    (div_mul_cancel₀ _ (wp L.su.ne L.sv.ne).ne').symm
  have hr := (Cut.single (r := L.r) (s := L.s) (k := L.k)
    (fun _ _ h _ ↦ h) er).scale (SplitGain.low L.r L.c L.s L.d L.k L.h)
  have hs := (Cut.single (r := L.r) (s := L.s) (k := L.k)
    (fun _ _ _ h ↦ h) es).scale (second L.r L.c L.s L.d L.k L.h)
  refine ⟨S,((hr.plus hs).plus hS).change ?_ ?_ ?_ ?_⟩
  · intro t ht h₁ h₂
    dsimp only
    rw [Z,decompose L.rs (L.sv.trans L.vk) h₁ h₂ ht L.kh,tail,scale₀,scale₀,
      ← neg_sub L.r,← neg_sub L.s]
    simp only [div_neg_eq_neg_div]
    ring
  · intro t _ _ _
    dsimp only [lowPair,P₁,P₂]
    ring
  · rw [P₁,P₂]
    ring
  rw [lowNext,P₁,P₂]
  ring

end Frame

end
end SPR.N9.SplitGain

