import SPR.N9.StaticEnd.Failure

/-!
# Eliminate one quartic and recover a single set of ten positive weights

The two node arrays are true corner readings. The unknown polynomial
is needed only on the second axis. Its five equations are linear.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General

/-- Locations and labels alone. The two endpoints of a physical
coefficient are never chosen separately for different nodes. -/
structure Grid where
  M : Pack
  rev : Bool
  t : Fin 10 → ℝ
  ordered : StrictMono t
  start : 0 ≤ t 0
  e : Fin 10 → Bool
  o : Fin 10 → Bool

namespace Grid
variable (L : Grid)

def a (i : Fin 10) := (L.M.axes L.rev false (L.e i)).eval (L.t i)
def b (i : Fin 10) := L.t i * (L.M.axes L.rev true (L.o i)).eval (L.t i)

def den (i : Fin 10) := nodeDenominator L.t i

theorem nz (i : Fin 10) : L.den i ≠ 0 :=
  nodeDenominator_ne_zero L.ordered.injective i

def mass (G : ℝ[X]) (i : Fin 10) := G.eval (L.t i) / (L.a i * L.den i)

/-- Bilinear form of a Hankel matrix of order five. -/
def form (G p : ℝ[X]) :=
  ∑ i, L.mass G i * L.b i * p.eval (L.t i)

def kernel (G : ℝ[X]) := ∀ k : ℕ, k ≤ 4 → L.form G (X ^ k) = 0

def admits (G : ℝ[X]) :=
  G.natDegree ≤ 4 ∧ (∀ i, 0 < L.mass G i) ∧ L.kernel G

theorem lift {G : ℝ[X]} (hk : L.kernel G) {p : ℝ[X]} (hd : p.natDegree ≤ 4) :
    L.form G p = 0 := by
  calc
    _ = ∑ i, ∑ k ∈ Finset.range 5,
        p.coeff k * (L.mass G i * L.b i * (L.t i) ^ k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k h
      rw [← Finset.mul_sum]
      have hh := hk k (Nat.le_of_lt_succ (Finset.mem_range.mp h))
      simp only [form, eval_pow, eval_X] at hh
      rw [hh, mul_zero]

variable {L} {F G : ℝ[X]}

theorem first_equation (hg : G.natDegree ≤ 4) (ha : ∀ i, L.a i ≠ 0)
    {p : ℝ[X]} (hd : p.natDegree ≤ 4) :
    ∑ i, L.mass G i * L.a i * p.eval (L.t i) = 0 := by
  have he : (G * p).natDegree ≤ 8 := natDegree_mul_le.trans (Nat.add_le_add hg hd)
  refine Eq.trans ?_ (sum_eval_div_nodeDenominator (k := 8) L.ordered.injective he)
  apply Finset.sum_congr rfl
  intro i _
  rw [mass, eval_mul]
  change _ = _ / L.den i
  have h := ha i
  field_simp

theorem balance (hg : L.admits G) {E O : ℝ[X]}
    (he : E.natDegree ≤ 4) (ho : O.natDegree ≤ 4) :
    ∑ i, L.mass G i * (L.a i * E.eval (L.t i) + L.b i * O.eval (L.t i)) = 0 := by
  have ha (i : Fin 10) : L.a i ≠ 0 := by
    intro hz
    have hh := hg.2.1 i
    simp [mass, hz] at hh
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
  exact (congrArg₂ (· + ·) (first_equation hg.1 ha he) (L.lift hg.2.2 ho)).trans (zero_add _)

/-- An explicit null vector of the five by five system is sufficient
even if no first-loss polynomial pair is given. -/
theorem reject (hg : L.admits G) {E O : ℝ[X]}
    (he : E.natDegree ≤ 4) (ho : O.natDegree ≤ 4)
    (hp : ∀ i, 0 < L.a i * E.eval (L.t i) + L.b i * O.eval (L.t i)) : False :=
  (Finset.sum_pos (s := Finset.univ) (fun i _ => mul_pos (hg.2.1 i) (hp i))
    Finset.univ_nonempty).ne' (balance hg he ho)

theorem obstruction (hg : L.admits G) : ¬ L.M.box.HasSPR := by
  intro hs
  obtain ⟨b,hd,h₀,h₉,hb⟩ := Box.exists_numerator_of_strictRows L.M.stable
    (Box.strictRows_of_hasSPR L.M.stable hs)
  have hh : (RadiusBound.evenAxis b).natDegree ≤ 4 := RadiusBound.evenAxis_degree_le hd.le
  have ho : (RadiusBound.oddAxis b).natDegree ≤ 4 := RadiusBound.oddAxis_degree_le hd.le
  have ht (i : Fin 10) := L.start.trans (L.ordered.monotone (Fin.zero_le i))
  cases hr : L.rev
  · apply reject hg hh ho
    intro i
    rw [a, Grid.b, hr]
    exact direct_prices L.M h₀ hb _ _ (ht i)
  · apply reject hg (SPR.N8.View.ev_degree true ho) (SPR.N8.View.ev_degree true hh)
    intro i
    rw [a, Grid.b, hr]
    exact reverse_prices L.M hd h₉ hb _ _ (ht i)

end Grid
end
end SPR.N9.StaticEnd
