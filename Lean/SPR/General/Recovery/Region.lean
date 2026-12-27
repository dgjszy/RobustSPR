import SPR.General.Recovery.Sides

/-!
# Two regions with opposite signs on the even axis
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {t v : ℝ}

/-- Both component signs are known from the tests themselves. -/
def Region (K : RawBox n) (t v : ℝ) : Prop := Accept K t v 0 ∧ Accept K t 0 1

theorem Region.move (hr : Region K t v) (h : Same K J t) : Region J t v :=
  ⟨(h _ _).mp hr.1,(h _ _).mp hr.2⟩

theorem Region.pair (hr : Region K t v) (ha : K.Contains a) :
    0 < v * (evenAxis a).eval t ∧ 0 < (oddAxis a).eval t := by
  constructor
  · simpa using hr.1 a ha
  simpa using hr.2 a ha

private theorem low (K : RawBox n) (hn : 1 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → t < r → Region K t 1 := by
  let p := point K (-1) (-1)
  have hp : K.Contains p := point_mem K (by norm_num) (by norm_num)
  have hE := axis_zero hn (p := 0) (by decide) hp
  have hO := axis_zero hn (p := 1) le_rfl hp
  simp only [axisPoly, ite_true, Nat.one_ne_zero, ite_false] at hE hO
  have ho : IsOpen {t : ℝ | 0 < (evenAxis p).eval t ∧ 0 < (oddAxis p).eval t} :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (evenAxis p).continuous).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) (oddAxis p).continuous)
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp ho 0 ⟨hE, hO⟩
  refine ⟨r,hr,fun t ht hu ↦ ?_⟩
  have hf := @hh t (show t ∈ Metric.ball (0 : ℝ) r by
    simpa [Metric.mem_ball, Real.dist_eq,abs_of_pos ht] using hu)
  change 0 < (evenAxis p).eval t ∧ 0 < (oddAxis p).eval t at hf
  have h₁ : Pick 1 (-1) := Or.inl ⟨zero_le_one,rfl⟩
  have h₀ : Pick 0 (-1) := Or.inl ⟨le_rfl,rfl⟩
  exact ⟨(accept_iff (K := K) hn ht h₁ h₀).mpr (by simpa only [one_mul, zero_mul, add_zero, zero_add, p] using! hf.1),
    (accept_iff (K := K) hn ht h₀ h₁).mpr (by simpa only [one_mul, zero_mul, add_zero, zero_add, p] using! hf.2)⟩

/-- Any sufficiently small rational step gives n distinct readings. -/
theorem initial (K : RawBox n) (hn : 1 ≤ n) :
    ∃ t : Fin n → ℚ, Function.Injective (fun i ↦ (t i : ℝ)) ∧
      ∀ i, 0 < t i ∧ Region K (t i) 1 := by
  obtain ⟨r,hr,h⟩ := low K hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨q,hq,hu⟩ := exists_rat_btwn (div_pos hr hn')
  let t (i : Fin n) := q * (i.val + 1 : ℚ)
  have ht (i : Fin n) : (t i : ℝ) = q * (i.val + 1 : ℝ) := by simp [t]
  refine ⟨t,?_,fun i ↦ ?_⟩
  · intro i j hij
    simp only [ht] at hij
    have hi := add_right_cancel (mul_left_cancel₀ hq.ne' hij)
    exact Fin.ext (Nat.cast_injective hi)
  have hp : 0 < (t i : ℝ) := by rw [ht]; positivity
  refine ⟨by exact_mod_cast hp, h _ hp ?_⟩
  rw [ht]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt : (i.val : ℝ) + 1 ≤ n)
    hq.le).trans_lt ((lt_div_iff₀ hn').mp hu)

private theorem two (K : RawBox 2) : ∃ t : ℚ, 0 < t ∧ Region K t (-1) := by
  obtain ⟨q,hq,_⟩ := exists_rat_btwn (lt_add_one (K.upper 0 / K.lower 2))
  have hq' := (div_pos ((K.positive 0).trans_le (K.ordered 0)) (K.positive 2)).trans hq
  refine ⟨q,by exact_mod_cast hq',?_,?_⟩
  · intro a ha
    have hd : (evenAxis a).natDegree < 2 := Nat.lt_succ_of_le (evenAxis_degree_le ha.1.le)
    rw [eval_eq_sum_range' hd]
    norm_num [Finset.sum_range_succ,coeff_evenAxis]
    have h₀ : a.coeff 0 ≤ K.upper 0 := (ha.2 0).2
    have h₂ : K.lower 2 ≤ a.coeff 2 := (ha.2 2).1
    linarith only [(div_lt_iff₀ (K.positive 2)).mp hq,h₀,mul_le_mul_of_nonneg_left h₂ hq'.le]
  intro a ha
  have hd : (oddAxis a).natDegree < 1 := Nat.lt_succ_of_le (oddAxis_degree_le ha.1.le)
  rw [eval_eq_sum_range' hd]
  norm_num [Finset.sum_range_succ,coeff_oddAxis]
  exact K.coeff_pos ha 1

/-- A single rational separator after the first even root band and
before the first odd root band. Degree two uses the final interval. -/
theorem middle (hn : 2 ≤ n) (hs : K.Stable) : ∃ t : ℚ, 0 < t ∧ Region K t (-1) := by
  rcases hn.eq_or_lt with he | h
  · subst n
    exact two K
  have hn' : 1 ≤ n := by omega
  obtain ⟨d,hp,hm,hg⟩ := rational_cuts hn' hs
  let G : Grid ℝ (n - 2) 0 := ⟨fun j ↦ d j,0,0⟩
  have hr : G.Regular := by
    refine ⟨fun i ↦ by dsimp [G]; exact_mod_cast hp i,fun i j hij ↦ ?_,fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
    dsimp [G]
    exact_mod_cast hm hij
  let i : Fin (n - 2) := ⟨0,by omega⟩
  refine ⟨d i,hp i,?_,?_⟩
  · intro a ha
    have hh := (hg 0 0 0 0 (by decide)).signed hn' (by decide) hr ha i
    norm_num [sign,axisPoly,i,G] at hh ⊢
    exact hh
  intro a ha
  have hh := (hg 0 0 0 1 (by decide)).signed hn' (by decide) hr ha i
  norm_num [sign,axisPoly,i,G] at hh ⊢
  exact hh

end
end SPR.General.Recovery
