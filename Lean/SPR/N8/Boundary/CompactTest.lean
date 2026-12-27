import SPR.N8.Translation.Box
import SPR.General.CompactScalar

/-!
# Uniform perturbation on the compact frequency interval

We use the degree-three and degree-four compact evaluations separately.
The odd product needs one extra factor of the distance to infinity.
All parameters here are real and neither width nor translation is required
to be strictly positive for the continuity argument.
-/

namespace SPR.N8.Shift

open Polynomial Set Filter SPR.General
open scoped Topology

noncomputable section

/-- A fixed small positive multiple of g removes every zero of f, for
both possible odd ends. The perturbation works on the closed interval. -/
theorem small_multiple {f : ℝ → ℝ} {g : Bool → ℝ → ℝ} (hf : Continuous f)
    (hg : ∀ v, Continuous (g v)) (hn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    (hp : ∀ v y, y ∈ Icc (0 : ℝ) 1 → f y = 0 → 0 < g v y) :
    ∃ η : ℝ, 0 < η ∧ ∀ v y, y ∈ Icc (0 : ℝ) 1 → 0 < f y + η * g v y := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ v y, y ∈ Icc (0 : ℝ) 1 →
      0 < g v y ∨ 0 < f y + r * g v y := by
    rw [eventually_all]
    intro v
    have ho : IsOpen {r : ℝ | ∀ y ∈ Icc (0 : ℝ) 1,
        0 < g v y ∨ 0 < f y + r * g v y} := by
      apply isOpen_universal_compact isCompact_Icc
        (p := fun x : ℝ × ℝ ↦ 0 < g v x.2 ∨ 0 < f x.2 + x.1 * g v x.2)
      have hc := (hg v).comp (continuous_snd (X := ℝ))
      exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hc).union
        (isOpen_lt (continuous_const (y := (0 : ℝ)))
          ((hf.comp continuous_snd).add (continuous_fst.mul hc)))
    apply mem_nhdsWithin_of_mem_nhds (ho.mem_nhds _)
    intro y hy
    rcases (hn y hy).eq_or_lt with hz | h
    · exact Or.inl (hp v y hy hz.symm)
    · exact Or.inr (by simpa using h)
  obtain ⟨r, hr, hx⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨r, hx, fun v y hy ↦ ?_⟩
  exact (hr v y hy).elim (fun hh ↦ add_pos_of_nonneg_of_pos (hn y hy) (mul_pos hx hh)) id

theorem continuous_scalar {Y : Type*} [TopologicalSpace Y] {p : Y → ℝ[X]} {u : Y → ℝ}
    (hp : ∀ j, Continuous (fun x ↦ (p x).coeff j)) (hu : Continuous u) (d : ℕ) :
    Continuous (fun x ↦ compactScalarEval d (p x) (u x)) := by
  unfold compactScalarEval
  exact continuous_finsetSum _ fun j _ ↦
    ((hp j).mul (hu.pow _)).mul ((continuous_const.sub hu).pow _)

variable (K : Box 8) (G M : ℝ[X])

/-- The divided pairing on a compactified frequency y. -/
def divided (η c r : ℝ) (u v : Bool) (y : ℝ) : ℝ :=
  compactScalarEval 3 G y * compactScalarEval 4 (even K c r u) y +
    η * ((1-y) * compactScalarEval 3 M y * compactScalarEval 3 (odd K c v) y)

theorem continuous_divided (η : ℝ) (u v : Bool) :
    Continuous (fun x : (ℝ × ℝ) × ℝ ↦ divided K G M η x.1.1 x.1.2 u v x.2) := by
  have he (j : ℕ) : Continuous
      (fun x : (ℝ × ℝ) × ℝ ↦ (even K x.1.1 x.1.2 u).coeff j) := by
    cases u
    · simp only [even_lower, taylor_coeff]
      fun_prop
    · simp only [even_upper, coeff_add, coeff_C_mul, taylor_coeff]
      fun_prop
  have ho (j : ℕ) : Continuous
      (fun x : (ℝ × ℝ) × ℝ ↦ (odd K x.1.1 v).coeff j) := by
    simp only [odd, taylor_coeff]
    fun_prop
  have hh (P : ℝ[X]) : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ compactScalarEval 3 P x.2) :=
    continuous_scalar (p := fun _ ↦ P) (fun _ ↦ continuous_const) continuous_snd _
  exact ((hh G).mul (continuous_scalar he continuous_snd 4)).add
    ((continuous_const (y := η)).mul ((((continuous_const (y := (1:ℝ))).sub continuous_snd).mul (hh M)).mul
      (continuous_scalar ho continuous_snd 3)))

/-- Strictness of all four compactified pairings persists jointly in c and r. -/
theorem divided_open (η : ℝ) (u v : Bool) :
    IsOpen {p : ℝ × ℝ | ∀ y ∈ Icc (0 : ℝ) 1, 0 < divided K G M η p.1 p.2 u v y} := by
  apply isOpen_universal_compact isCompact_Icc (p := fun x : (ℝ × ℝ) × ℝ ↦
    0 < divided K G M η x.1.1 x.1.2 u v x.2)
  exact isOpen_lt continuous_const (continuous_divided K G M η u v)

/-- Return to the physical axis without a sign loss at any finite frequency. -/
theorem physical_divided (hG : G.natDegree ≤ 3) (hM : M.natDegree ≤ 3)
    (η c r : ℝ) (u v : Bool) {t : ℝ} (ht : 0 ≤ t) :
    divided K G M η c r u v (t/(1+t)) =
      (G.eval t * (even K c r u).eval t + η * M.eval t * (odd K c v).eval t) /
        (1+t)^7 := by
  rw [divided, compactScalarEval_at_physical hG ht,
    compactScalarEval_at_physical (even_degree K c r u) ht,
    compactScalarEval_at_physical hM ht, compactScalarEval_at_physical (odd_degree K c v) ht]
  field_simp
  ring

end
end SPR.N8.Shift
