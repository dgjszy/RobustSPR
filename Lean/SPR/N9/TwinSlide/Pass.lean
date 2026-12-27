import SPR.N9.TwinSlide.Credit
import SPR.N9.TwinSlide.Sequence

/-!
# The two endpoint logarithms and an unused true pole
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45 Ratio
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

def Room (a ρ u v p n o : ℝ) : Prop :=
  ρ < a → a < u → u < v → v < n → n < p → p < o →
    step u v a - step u v ρ < step u v o - step u v p

def Credit (M : Model d) : Prop :=
  Room (M.t 8)⁻¹ (M.D.z true true 3)⁻¹ (M.t 6)⁻¹ (M.t 5)⁻¹
    (M.t 1)⁻¹ (M.D.z false true 1)⁻¹ (M.D.z false true 0)⁻¹

theorem pass {a r u v p n o : ℝ} {A R U V P N W : ℕ → ℝ}
    (ha : Tendsto A atTop (𝓝 a)) (hr : Tendsto R atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v))
    (hp : Tendsto P atTop (𝓝 p)) (hn : Tendsto N atTop (𝓝 n))
    (ho : Tendsto W atTop (𝓝 o))
    (hs : ∀ j, let f := step (U j) (V j)
        f (A j) - f (R j) + (f (P j) - f (N j)) < f (W j) - f (P j)) :
    Room a r u v p n o := by
  intro ra au uv vn np po
  have step_limit {t : ℝ} {T : ℕ → ℝ} (h : Tendsto T atTop (𝓝 t))
      (h₁ : u ≠ t) (h₂ : v ≠ t) :
      Tendsto (fun j ↦ step (U j) (V j) (T j)) atTop (𝓝 (step u v t)) :=
    ((hv.sub h).log (sub_ne_zero.mpr h₂)).sub ((hu.sub h).log (sub_ne_zero.mpr h₁))
  have av := au.trans uv
  have ln := step_limit hn (uv.trans vn).ne vn.ne
  have vp := vn.trans np
  have lp := step_limit hp (uv.trans vp).ne vp.ne
  have lo := step_limit ho (uv.trans (vp.trans po)).ne (vp.trans po).ne
  have la := step_limit ha au.ne' av.ne'
  have lr := step_limit hr (ra.trans au).ne' (ra.trans av).ne'
  exact (lt_add_of_pos_right _ (sub_pos.mpr (step_right uv vn np))).trans_le
    (le_of_tendsto_of_tendsto ((la.sub lr).add (lp.sub ln)) (lo.sub lp)
      (Eventually.of_forall fun j ↦ (hs j).le))

end
end SPR.N9.TwinSlide
