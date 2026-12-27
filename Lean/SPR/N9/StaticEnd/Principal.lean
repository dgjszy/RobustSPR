import SPR.N9.StaticEnd.Sharp

/-!
# The leading four by four section is nonsingular

Equivalently a cubic orthogonal to all cubic monomials vanishes.
The last equation on the quartic can be replaced by its own
quadratic value. No eigenvalue or matrix inverse is used.
-/
namespace SPR.N9.StaticEnd.Grid
noncomputable section
open Polynomial
variable {L : Grid} {G Z : ℝ[X]}

theorem symmetric (L : Grid) (p q : ℝ[X]) : L.form p q = L.form q p := by
  apply Finset.sum_congr rfl
  intro i _
  unfold mass
  ring

def firstFour (L : Grid) (Z : ℝ[X]) :=
  ∀ k : ℕ, k < 4 → L.form Z (X ^ k) = 0

theorem fourth (hz : L.firstFour Z) (hg : G.natDegree = 4) :
    L.form Z G = G.coeff 4 * L.form Z (X ^ 4) := by
  have he : L.form Z G = ∑ k ∈ Finset.range 5, G.coeff k * L.form Z (X ^ k) := by
    simp only [form, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hg.le), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [eval_pow, eval_X]
    ring
  rw [he, Finset.sum_range_succ]
  have h₀ : ∑ k ∈ Finset.range 4, G.coeff k * L.form Z (X ^ k) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hz k (Finset.mem_range.mp hk), mul_zero]
  rw [h₀, zero_add]

theorem finish (hz : L.firstFour Z) (hg : G.natDegree = 4)
    (he : L.form Z G = 0) : L.kernel Z := by
  have hn : G.coeff 4 ≠ 0 := by
    rw [← hg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hg)
  rw [fourth hz hg] at he
  intro k hk
  rcases hk.eq_or_lt with h|h
  · subst k
    exact (mul_eq_zero.mp he).resolve_left hn
  exact hz k h

theorem principal (hs : L.sharp G) (hd : Z.natDegree ≤ 3)
    (hz : L.firstFour Z) : Z = 0 := by
  have hh : L.form Z G = 0 := (L.symmetric Z G).trans
    (L.lift hs.1.2.2 (hd.trans (by decide)))
  obtain ⟨c,rfl⟩ := hs.2.2 Z (hd.trans (by decide)) (finish hz hs.2.1 hh)
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul]
  rw [natDegree_C_mul hc, hs.2.1] at hd
  omega

/-- The system is a nonsingular four-equation solve followed by one
scalar equality and the ten strict signs. -/
def test (L : Grid) (G : ℝ[X]) :=
  G.natDegree = 4 ∧ L.firstFour G ∧ L.form G G = 0 ∧
    (∀ i, 0 < L.mass G i) ∧
    ∀ Z : ℝ[X], Z.natDegree ≤ 3 → L.firstFour Z → Z = 0

theorem sharp_test (hs : L.sharp G) : L.test G :=
  ⟨hs.2.1,fun k hk => hs.1.2.2 k hk.le,L.lift hs.1.2.2 hs.1.1,hs.1.2.1,
    fun _ hd hz => principal hs hd hz⟩

theorem test_admits (h : L.test G) : L.admits G :=
  ⟨h.1.le,h.2.2.2.1,finish h.2.1 h.1 h.2.2.1⟩

theorem exact_test :
    ¬ SPR.General.P 9 ↔ ∃ (L : Grid) (G : ℝ[X]), L.test G := by
  constructor
  · intro hf
    obtain ⟨L,G,hs⟩ := sharp_criterion.mp hf
    exact ⟨L,G,sharp_test hs⟩
  rintro ⟨L,G,h⟩
  exact hankel_criterion.mpr ⟨L,G,test_admits h⟩

end
end SPR.N9.StaticEnd.Grid
