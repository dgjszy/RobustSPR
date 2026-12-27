import SPR.N9.StaticEnd.Recover

/-!
# Ten finite signed rows with no dual weight or global weak polynomial test

A row is a point of agreement between two projective pairs, with a sign.
The polynomial used against a putative strict numerator has degree at most
eight. We include zero among the allowed arguments of the ten readings.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound
open Bands SPR.N8.View

def Pack.axes (M : Pack) (rev : Bool) (e u : Bool) :=
  if rev then (M.A (!e) u).reflect 4 else M.A e u

/-- One corner at one physical squared frequency. -/
def hit (A : Bool → Bool → ℝ[X]) (F G : ℝ[X]) (i : ℕ) (t : ℝ) :=
  ∃ e o : Bool,
    (A false e).eval t * F.eval t + t * (A true o).eval t * G.eval t = 0 ∧
    0 < (-1 : ℝ) ^ i * (-((A false e).eval t * G.eval t))

/-- The constant term of one trial polynomial may vanish. No auxiliary
root or positivity requirements are placed on the trial pair. -/
structure Circuit where
  M : Pack
  rev : Bool
  F : ℝ[X]
  G : ℝ[X]
  t : Fin 10 → ℝ
  degreeF : F.natDegree ≤ 4
  degreeG : G.natDegree ≤ 4
  ordered : StrictMono t
  start : 0 ≤ t 0
  rows : ∀ i : Fin 10, hit (M.axes rev) F G i.val (t i)

theorem scalar {a b f g e o s : ℝ} (he : a * f + b * g = 0)
    (hs : 0 < s * (-(a * g))) (hp : 0 < a * e + b * o) :
    0 < s * (f * o - g * e) := by
  have hn : a ≠ 0 := by
    intro hz
    simp [hz] at hs
  apply pos_of_mul_pos_left _ (sq_nonneg a)
  have h₁ := mul_pos hs hp
  calc
    _ = s * (-(a * g)) * (a * e + b * o) := by
      linear_combination s * a * o * he
    _ > 0 := h₁

theorem no_alternation {t : Fin 10 → ℝ} (hm : StrictMono t) {p : ℝ[X]}
    (hd : p.natDegree ≤ 8) (hs : ∀ i, 0 < (-1 : ℝ) ^ i.val * p.eval (t i)) : False := by
  have hn (i : Fin 10) : p.eval (t i) / nodeDenominator t i < 0 := by
    have hh := signed_nodeDenominator_pos hm i
    have he : (-1 : ℝ) ^ (10 - 1 - i.val) = -((-1 : ℝ) ^ i.val) := by
      fin_cases i <;> norm_num
    rw [he, neg_mul, neg_pos] at hh
    rw [← mul_div_mul_left _ _ (pow_ne_zero i.val (by norm_num : (-1 : ℝ) ≠ 0))]
    exact div_neg_of_pos_of_neg (hs i) hh
  have h := Finset.sum_neg (s := Finset.univ) (fun i _ => hn i) Finset.univ_nonempty
  exact h.ne (sum_eval_div_nodeDenominator (k := 8) hm.injective hd)

namespace Circuit
variable (C : Circuit)

/-- A counterexample to the ten-row test would be a strict positive
reading at the selected corners. It need not work between the nodes. -/
theorem reject {E O : ℝ[X]} (he : E.natDegree ≤ 4) (ho : O.natDegree ≤ 4)
    (h : ∀ e o i, 0 < (C.M.axes C.rev false e).eval (C.t i) * E.eval (C.t i) +
      C.t i * (C.M.axes C.rev true o).eval (C.t i) * O.eval (C.t i)) : False := by
  let p := C.F * O - C.G * E
  have hd : p.natDegree ≤ 8 := (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add C.degreeF ho))
      (natDegree_mul_le.trans (Nat.add_le_add C.degreeG he)))
  apply no_alternation C.ordered hd
  intro i
  obtain ⟨e,o,h₁,h₂⟩ := C.rows i
  simp only [p, eval_sub, eval_mul]
  exact scalar h₁ h₂ (h e o i)

end Circuit
end
end SPR.N9.StaticEnd
