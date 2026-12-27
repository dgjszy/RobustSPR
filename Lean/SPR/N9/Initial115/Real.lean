import SPR.N9.Initial115.Growth

/-!
# Both first prices and the first-root shift in physical coordinates
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

def increase (t : ℝ) := (M.z-M.ω)*(t-M.α)/((M.z-M.α)*(t-M.ω))

structure Front : Prop where
  half : 2*(M.r-M.z) < M.a-M.z
  first : (M.a-M.z)*(M.b-M.z)*(M.δ-M.z)^2 < 2*((M.a-M.r)*(M.b-M.r))*(M.δ-M.r)^2
  second : (M.a-M.z)*(M.b-M.z)*(M.δ-M.z)^2 < 2*((M.a-M.s)*(M.b-M.s))*(M.δ-M.s)^2
  gain : 1/(M.a-M.z) < 1/(M.z-M.α)-1/(M.z-M.ω)
  mass : ∀ t, M.a ≤ t → 1+(M.z-M.α)/(M.a-M.z) < M.increase t

theorem front : M.Front := by
  obtain ⟨R,h⟩ := M.obtain_tail
  obtain ⟨L,hv,_⟩ := h.compare
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (M.moved L).S t :=
    nonneg_of_mul_nonneg_right (M.lower_nonneg L ht) M.factor_pos
  obtain ⟨ha,hb,_,hr,hs⟩ := M.prices L hv
  have hg := (M.moved L).opening_gain hv hn ha hb
  have hh (t : ℝ) (ht : M.a ≤ t) :=
    (M.moved L).displacement_gain hg (sub_le_sub_right ht M.ω)
  have he (a b : ℝ) : a-M.ω-(b-M.ω) = a-b := by ring
  unfold Twelve.Frame.cost Twelve.Frame.old at hg
  simp only [Twelve.Frame.displacement,moved,he] at ha hr hs hg hh
  exact ⟨ha,hr,hs,hg,hh⟩

end
end SPR.N9.FreePin.Layout
