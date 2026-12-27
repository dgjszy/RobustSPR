import SPR.N9.Limit.Index
import SPR.N9.Limit.Gaps

/-!
# A monotone lift from residues pins all ten actual cells
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

private theorem lift_unique (f g : Fin 10 → ℕ) (hf : Monotone f) (hg : Monotone g)
    (h₀ : g 0 ≤ 1) (h₉ : 7 ≤ g 9) (hu : f 9 < 9)
    (hs : ∀ i : Fin 9, g i.succ ≤ g i.castSucc + 2)
    (hr : ∀ i, f i % 4 = g i % 4) : f = g := by
  let δ (i : Fin 10) : ℤ := f i - (g i : ℤ)
  have hm : Monotone δ := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h₁ := hf (Fin.castSucc_lt_succ (i := i)).le
    have h₂ := hg (Fin.castSucc_lt_succ (i := i)).le
    have h₃ := hr i.castSucc
    have h₄ := hr i.succ
    have h₅ := hs i
    dsimp only [δ]
    omega
  have hl := hr 0
  have ht := hr 9
  funext i
  have h₁ := hm (Fin.zero_le i)
  have h₂ := hm (show i ≤ 9 from Fin.le_last i)
  dsimp only [δ] at h₁ h₂
  omega

namespace Run

variable (u : Run K b)

theorem preserved (i : Fin 10) : u.idx i = u.d.cell i :=
  congrFun (lift_unique u.idx (fun i ↦ u.d.cell i) u.idx_mono u.cell_mono
    u.gaps.1 u.gaps.2.1 ((u.idx_lt 9).trans_le u.weak_degree) u.gaps.2.2 u.mod_four) i

theorem chamber {i : Fin 10} (hi : 0 < u.t i) :
    InPhaseCell (u.d.cell i) (u.phase.angle (Real.sqrt (u.t i))) := by
  rw [← u.preserved]
  exact u.actual hi

theorem at_zero (i : Fin 10) (hz : u.t i = 0) : i = 0 ∧ u.d.cell i = 0 := by
  refine ⟨u.initial_zero i hz,?_⟩
  rw [← u.preserved,idx,if_pos hz]

theorem full_degree (ht : u.d.cell 9 = 8) : u.weak.natDegree = 9 := by
  have h := u.idx_lt 9
  rw [u.preserved] at h
  change u.d.cell 9 < u.weak.natDegree at h
  exact u.weak_degree.antisymm (by omega)

theorem no_origin (hl : u.d.cell 0 = 0) : u.phase.origin = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  rcases (u.nonneg 0).eq_or_lt with hz|hp
  · have h := u.x_first hz.symm
    change 0 < (evenAxis u.weak).eval 0 at h
    rw [← coeff_zero_eq_eval_zero,coeff_evenAxis] at h
    simpa using h.ne' (by simpa using u.phase.hasOrigin.mp he)
  have h := (u.chamber hp).index_le
    (u.phase.angle_bounds u.ref.min_degree (Real.sqrt_pos.mpr hp)).1.le
  rw [he,if_pos rfl] at h
  change 1 ≤ u.d.cell 0 at h
  omega

end Run
end
end SPR.N9.Limit

