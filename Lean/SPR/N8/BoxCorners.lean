import SPR.N8.Widths

/-!
# The four physical corners of an eighth-order box

At a positive squared frequency the two parity coordinates range over
independent closed intervals. Their bounds are attained by fixed
ordinary coefficient vertices, including singletons among the intervals.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- An actual vertex selecting the lower or upper parity axis independently.
The sign of (i^j), after splitting off the odd factor, alternates every two indices. -/
def parityCorner (K : Box 8) (e o : Bool) : ℝ[X] :=
  monicPoly fun j : Fin 8 =>
    let h := if (j : ℕ) % 2 = 0 then e else o
    if h == ((j : ℕ) / 2 % 2 == 0) then K.upper j else K.lower j

/-- The selected ordinary endpoint at a nonleading coefficient. -/
theorem parityCorner_coeff (K : Box 8) (e o : Bool) (j : Fin 8) :
    (parityCorner K e o).coeff j =
      if (if (j : ℕ) % 2 = 0 then e else o) == ((j : ℕ) / 2 % 2 == 0)
      then K.upper j else K.lower j := coeff_monicPoly _ j

theorem parityCorner_mem (K : Box 8) (e o : Bool) : K.Contains (parityCorner K e o) := by
  apply K.contains_monicPoly
  intro j
  dsimp only
  split_ifs <;> first | exact ⟨K.ordered j, le_rfl⟩ | exact ⟨le_rfl, K.ordered j⟩

/-- The lower or upper even axis, attained independently of the odd choice. -/
def evenEnd (K : Box 8) (e : Bool) : ℝ[X] := evenAxis (parityCorner K e false)

/-- The lower or upper odd axis, attained independently of the even choice. -/
def oddEnd (K : Box 8) (o : Bool) : ℝ[X] := oddAxis (parityCorner K false o)

theorem evenAxis_parityCorner (K : Box 8) (e o : Bool) :
    evenAxis (parityCorner K e o) = evenEnd K e := by
  ext j
  rw [evenEnd, coeff_evenAxis, coeff_evenAxis]
  congr 1
  rcases lt_trichotomy (2 * j) 8 with hj | hj | hj
  · let k : Fin 8 := ⟨2 * j, hj⟩
    change (parityCorner K e o).coeff k = (parityCorner K e false).coeff k
    unfold parityCorner
    rw [coeff_monicPoly _ k, coeff_monicPoly _ k]
    have hk : (k : ℕ) % 2 = 0 := by dsimp [k]; omega
    simp only [if_pos hk]
  · rw [hj]
    have h (o : Bool) : (parityCorner K e o).coeff 8 = 1 := by
      have hm := parityCorner_mem K e o
      exact (congrArg (parityCorner K e o).coeff hm.2.1.symm).trans hm.1.leadingCoeff
    rw [h o, h false]
  · rw [coeff_eq_zero_of_natDegree_lt ((parityCorner_mem K e o).2.1 ▸ hj),
      coeff_eq_zero_of_natDegree_lt ((parityCorner_mem K e false).2.1 ▸ hj)]

theorem oddAxis_parityCorner (K : Box 8) (e o : Bool) :
    oddAxis (parityCorner K e o) = oddEnd K o := by
  ext j
  rw [oddEnd, coeff_oddAxis, coeff_oddAxis]
  congr 1
  rcases lt_trichotomy (2 * j + 1) 8 with hj | hj | hj
  · let k : Fin 8 := ⟨2 * j + 1, hj⟩
    change (parityCorner K e o).coeff k = (parityCorner K false o).coeff k
    unfold parityCorner
    rw [coeff_monicPoly _ k, coeff_monicPoly _ k]
    have hk : (k : ℕ) % 2 ≠ 0 := by dsimp [k]; omega
    simp only [if_neg hk]
  · omega
  · rw [coeff_eq_zero_of_natDegree_lt ((parityCorner_mem K e o).2.1 ▸ hj),
      coeff_eq_zero_of_natDegree_lt ((parityCorner_mem K false o).2.1 ▸ hj)]

theorem eval_evenAxis_eight {a : ℝ[X]} (ha : a.natDegree ≤ 8) (x : ℝ) :
    (evenAxis a).eval x = a.coeff 0 - a.coeff 2 * x + a.coeff 4 * x ^ 2 - a.coeff 6 * x ^ 3 +
      a.coeff 8 * x ^ 4 := by
  rw [eval_eq_sum_range' (show (evenAxis a).natDegree < 5 from
    (evenAxis_degree_le ha).trans_lt (by decide))]
  norm_num [Finset.sum_range_succ, coeff_evenAxis]
  ring

theorem eval_oddAxis_eight {a : ℝ[X]} (ha : a.natDegree ≤ 8) (x : ℝ) :
    (oddAxis a).eval x = a.coeff 1 - a.coeff 3 * x + a.coeff 5 * x ^ 2 - a.coeff 7 * x ^ 3 := by
  rw [eval_eq_sum_range' (show (oddAxis a).natDegree < 4 from
    (oddAxis_degree_le ha).trans_lt (by decide))]
  norm_num [Finset.sum_range_succ, coeff_oddAxis]
  ring

/-- The actual independent parity rectangle bounds every member. -/
theorem parityEnd_bounds {K : Box 8} {a : ℝ[X]} (ha : K.Contains a)
    {x : ℝ} (hx : 0 ≤ x) :
    (evenEnd K false).eval x ≤ (evenAxis a).eval x ∧
    (evenAxis a).eval x ≤ (evenEnd K true).eval x ∧
    (oddEnd K false).eval x ≤ (oddAxis a).eval x ∧
    (oddAxis a).eval x ≤ (oddEnd K true).eval x := by
  have hdeg (e o : Bool) : (parityCorner K e o).natDegree ≤ 8 := (parityCorner_mem K e o).2.1.le
  have htop (e o : Bool) : (parityCorner K e o).coeff 8 = 1 := by
    have hm := parityCorner_mem K e o
    exact (congrArg (parityCorner K e o).coeff hm.2.1.symm).trans hm.1.leadingCoeff
  have ha₈ : a.coeff 8 = 1 := (congrArg a.coeff ha.2.1.symm).trans ha.1.leadingCoeff
  have hcoeff (e o : Bool) (k : Fin 8) :
      (parityCorner K e o).coeff k =
        if (if (k : ℕ) % 2 = 0 then e else o) == ((k : ℕ) / 2 % 2 == 0)
        then K.upper k else K.lower k :=
    coeff_monicPoly _ _
  have hc (i : Fin 8) : K.lower i ≤ a.coeff i ∧ a.coeff i ≤ K.upper i := ha.2.2 i
  unfold evenEnd oddEnd
  rw [eval_evenAxis_eight (hdeg false false), eval_evenAxis_eight (hdeg true false),
    eval_evenAxis_eight ha.2.1.le, eval_oddAxis_eight (hdeg false false),
    eval_oddAxis_eight (hdeg false true), eval_oddAxis_eight ha.2.1.le,
    htop, htop, ha₈]
  have hc000 : (parityCorner K false false).coeff 0 = K.lower 0 :=
    hcoeff false false (0 : Fin 8)
  have hc002 : (parityCorner K false false).coeff 2 = K.upper 2 :=
    hcoeff false false (2 : Fin 8)
  have hc004 : (parityCorner K false false).coeff 4 = K.lower 4 :=
    hcoeff false false (4 : Fin 8)
  have hc006 : (parityCorner K false false).coeff 6 = K.upper 6 :=
    hcoeff false false (6 : Fin 8)
  have hc100 : (parityCorner K true false).coeff 0 = K.upper 0 :=
    hcoeff true false (0 : Fin 8)
  have hc102 : (parityCorner K true false).coeff 2 = K.lower 2 :=
    hcoeff true false (2 : Fin 8)
  have hc104 : (parityCorner K true false).coeff 4 = K.upper 4 :=
    hcoeff true false (4 : Fin 8)
  have hc106 : (parityCorner K true false).coeff 6 = K.lower 6 :=
    hcoeff true false (6 : Fin 8)
  have hc001 : (parityCorner K false false).coeff 1 = K.lower 1 :=
    hcoeff false false (1 : Fin 8)
  have hc003 : (parityCorner K false false).coeff 3 = K.upper 3 :=
    hcoeff false false (3 : Fin 8)
  have hc005 : (parityCorner K false false).coeff 5 = K.lower 5 :=
    hcoeff false false (5 : Fin 8)
  have hc011 : (parityCorner K false true).coeff 1 = K.upper 1 :=
    hcoeff false true (1 : Fin 8)
  have hc013 : (parityCorner K false true).coeff 3 = K.lower 3 :=
    hcoeff false true (3 : Fin 8)
  have hc015 : (parityCorner K false true).coeff 5 = K.upper 5 :=
    hcoeff false true (5 : Fin 8)
  have hc007 : (parityCorner K false false).coeff 7 = K.upper 7 :=
    hcoeff false false (7 : Fin 8)
  have hc017 : (parityCorner K false true).coeff 7 = K.lower 7 :=
    hcoeff false true (7 : Fin 8)
  rw [hc000, hc002, hc004, hc006, hc100, hc102, hc104, hc106, hc001, hc003,
    hc005, hc011, hc013, hc015, hc007, hc017]
  have hb0 : K.lower 0 ≤ a.coeff 0 ∧ a.coeff 0 ≤ K.upper 0 := hc 0
  have hb1 : K.lower 1 ≤ a.coeff 1 ∧ a.coeff 1 ≤ K.upper 1 := hc 1
  have hb2 : K.lower 2 ≤ a.coeff 2 ∧ a.coeff 2 ≤ K.upper 2 := hc 2
  have hb3 : K.lower 3 ≤ a.coeff 3 ∧ a.coeff 3 ≤ K.upper 3 := hc 3
  have hb4 : K.lower 4 ≤ a.coeff 4 ∧ a.coeff 4 ≤ K.upper 4 := hc 4
  have hb5 : K.lower 5 ≤ a.coeff 5 ∧ a.coeff 5 ≤ K.upper 5 := hc 5
  have hb6 : K.lower 6 ≤ a.coeff 6 ∧ a.coeff 6 ≤ K.upper 6 := hc 6
  have hb7 : K.lower 7 ≤ a.coeff 7 ∧ a.coeff 7 ≤ K.upper 7 := hc 7
  have h₂ : 0 ≤ x ^ 2 := sq_nonneg x
  have h₃ : 0 ≤ x ^ 3 := pow_nonneg hx _
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hb0.1, mul_le_mul_of_nonneg_right hb2.2 hx,
      mul_le_mul_of_nonneg_right hb4.1 h₂, mul_le_mul_of_nonneg_right hb6.2 h₃]
  · linarith only [hb0.2, mul_le_mul_of_nonneg_right hb2.1 hx,
      mul_le_mul_of_nonneg_right hb4.2 h₂, mul_le_mul_of_nonneg_right hb6.1 h₃]
  · linarith only [hb1.1, mul_le_mul_of_nonneg_right hb3.2 hx,
      mul_le_mul_of_nonneg_right hb5.1 h₂, mul_le_mul_of_nonneg_right hb7.2 h₃]
  · linarith only [hb1.2, mul_le_mul_of_nonneg_right hb3.1 hx,
      mul_le_mul_of_nonneg_right hb5.2 h₂, mul_le_mul_of_nonneg_right hb7.1 h₃]
end

end SPR.N8
