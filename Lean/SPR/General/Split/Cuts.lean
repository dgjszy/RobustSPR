import SPR.General.Split.Factors
import SPR.General.Regular.Roots

/-!
# Common rational separators from stability

For the two diagonal extremal polynomials, adjacent roots on opposite
axes can always be compared by taking a mixed polynomial from the box.
A single rational number separates the two bands. This works also when
either axis is frozen or the leading coefficient is a moving endpoint.
-/

namespace SPR.General.Split

open Polynomial WideBoxes RadiusBound Regular

noncomputable section

variable {n : ℕ} {K : RawBox n} {a : ℝ[X]}

/-- All roots in their physical order, with zero-based ranks. -/
def level (R : Reading n a) (k : Fin (n - 1)) : ℝ :=
  if h : k.val % 2 = 0 then R.even ⟨k.val / 2, by omega⟩
  else R.odd ⟨k.val / 2, by omega⟩

theorem level_pos (R : Reading n a) (k : Fin (n - 1)) : 0 < level R k := by
  unfold level
  split
  · exact R.even_pos _
  · exact R.odd_pos _

theorem level_even (R : Reading n a) (j : Fin (n / 2)) :
    level R ⟨2 * j.val, by omega⟩ = R.even j := by
  simp only [level, Nat.mul_mod_right, ↓reduceDIte]
  congr 1
  ext
  simp

theorem level_odd (R : Reading n a) (j : Fin ((n - 1) / 2)) :
    level R ⟨2 * j.val + 1, by omega⟩ = R.odd j := by
  unfold level
  rw [dif_neg (by simp)]
  congr 1
  ext
  simp
  omega

private def side (b : Bool) : ℝ := if b then 1 else -1

private theorem bound (b : Bool) : |side b| ≤ 1 := by cases b <;> norm_num [side]

private def tip (K : RawBox n) (b : Bool) := point K (side b) (side b)

private theorem tip_mem (K : RawBox n) (b : Bool) : K.Contains (tip K b) :=
  point_mem K (bound b) (bound b)

private theorem cross (hn : 1 ≤ n) (hs : K.Stable)
    (R : ∀ b, Reading n (tip K b)) (b c : Bool) :
    (∀ i j, i.val ≤ j.val → (R b).even i < (R c).odd j) ∧
    (∀ i j, j.val < i.val → (R c).odd j < (R b).even i) := by
  obtain ⟨M⟩ := Reading.exists_of_mem hn hs (point_mem K (bound b) (bound c))
  have he : evenAxis (tip K b) = evenAxis (point K (side b) (side c)) := by
    apply Polynomial.funext
    intro t
    exact (point_eval hn (p := 0) (by decide) K (side b) (side b) t).trans
      (point_eval hn (p := 0) (by decide) K (side b) (side c) t).symm
  have ho : oddAxis (tip K c) = oddAxis (point K (side b) (side c)) := by
    apply Polynomial.funext
    intro t
    exact (point_eval hn (p := 1) (by decide) K (side c) (side c) t).trans
      (point_eval hn (p := 1) (by decide) K (side b) (side c) t).symm
  rw [(R b).same_even M he, (R c).same_odd M ho]
  exact ⟨M.even_before_odd, fun i j ↦ M.odd_before_even j i⟩

private theorem adjacent (hn : 1 ≤ n) (hs : K.Stable)
    (R : ∀ b, Reading n (tip K b)) (b c : Bool) (k l : Fin (n - 1))
    (he : l.val = k.val + 1) : level (R b) k < level (R c) l := by
  have h1 := cross hn hs R b c
  have h2 := cross hn hs R c b
  unfold level
  split <;> split
  · omega
  · exact h1.1 _ _ (by dsimp; omega)
  · exact h2.2 _ _ (by dsimp; omega)
  · omega

private theorem level_mono (hn : 1 ≤ n) (hs : K.Stable)
    (R : ∀ b, Reading n (tip K b)) (b : Bool) : StrictMono (level (R b)) := by
  have aux {m : ℕ} (f : Fin m → ℝ)
      (h : ∀ i j, j.val = i.val + 1 → f i < f j) : StrictMono f := by
    cases m with
    | zero => exact fun i ↦ Fin.elim0 i
    | succ m => exact Fin.strictMono_iff_lt_succ.mpr (fun _ ↦ h _ _ rfl)
  exact aux _ (adjacent hn hs R b b)

private theorem rational_pair (x y : Bool → ℝ) (h : ∀ b c, x b < y c) :
    ∃ d : ℚ, ∀ b, x b < d ∧ (d : ℝ) < y b := by
  have hh : max (x false) (x true) < min (y false) (y true) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨h _ _, h _ _⟩, h _ _, h _ _⟩
  obtain ⟨d, hd, hd'⟩ := exists_rat_btwn hh
  exact ⟨d, fun b ↦ by cases b
                       · exact ⟨(max_lt_iff.mp hd).1, (lt_min_iff.mp hd').1⟩
                       · exact ⟨(max_lt_iff.mp hd).2, (lt_min_iff.mp hd').2⟩⟩

/-- A rational cut lies between the two ranks on each of the two extreme members. -/
private theorem separators (hn : 1 ≤ n) (hs : K.Stable)
    (R : ∀ b, Reading n (tip K b)) :
    ∃ d : Fin (n - 2) → ℚ, (∀ k, 0 < d k) ∧ StrictMono d ∧
      ∀ k b (j : Fin (n - 1)), (j.val ≤ k.val → level (R b) j < d k) ∧
        (k.val < j.val → (d k : ℝ) < level (R b) j) := by
  let l (k : Fin (n - 2)) : Fin (n - 1) := ⟨k.val, by omega⟩
  let u (k : Fin (n - 2)) : Fin (n - 1) := ⟨k.val + 1, by omega⟩
  choose d hd using fun k ↦ rational_pair (fun b ↦ level (R b) (l k))
    (fun b ↦ level (R b) (u k)) (fun b c ↦ adjacent hn hs R b c _ _ rfl)
  refine ⟨d, fun k ↦ ?_, ?_, ?_⟩
  · exact (Rat.cast_pos (K := ℝ)).mp ((level_pos _ _).trans (hd k false).1)
  · intro i j hij
    have hx : u i ≤ l j := Fin.le_def.mpr hij
    exact (Rat.cast_lt (K := ℝ)).mp
      (((hd i false).2.trans_le ((level_mono hn hs R false).monotone hx)).trans (hd j false).1)
  · intro k b j
    have hm := (level_mono hn hs R b).monotone
    exact ⟨fun h ↦ (hm (show j ≤ l k from h)).trans_lt (hd k b).1,
      fun h ↦ (hd k b).2.trans_le (hm (show u k ≤ j from h))⟩

theorem axis_zero (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ 1) (ha : K.Contains a) :
    0 < (axisPoly p a).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, axis_coeff hp, pow_zero, one_mul]
  exact K.coeff_pos ha ⟨_, by omega⟩

private theorem signs_at_cut (R : Reading n a) (ha : K.Contains a)
    {k : Fin (n - 2)} {t : ℝ}
    (ht : ∀ j : Fin (n - 1), (j.val ≤ k.val → level R j < t) ∧
      (k.val < j.val → t < level R j)) (p : ℕ) (hp : p ≤ 1) :
    0 < sign p k.val * (axisPoly p a).eval t := by
  have hz := axis_zero R.order hp ha
  have hd := axis_le hp ha.1.le
  unfold sign
  interval_cases p
  · apply sign_of_count hz hd R.even_pos R.even_order R.root_even
    · omega
    · intro j hj
      rw [← level_even R j]
      exact (ht _).1 (by dsimp; omega)
    · intro j hj
      rw [← level_even R j]
      exact (ht _).2 (by dsimp; omega)
  · apply sign_of_count hz hd R.odd_pos R.odd_order R.root_odd
    · omega
    · intro j hj
      rw [← level_odd R j]
      exact (ht _).1 (by dsimp; omega)
    · intro j hj
      rw [← level_odd R j]
      exact (ht _).2 (by dsimp; omega)

theorem abs_sign (p k : ℕ) : |sign (R := ℝ) p k| = 1 := by simp [sign, abs_pow]

private theorem worst (p k : ℕ) : ∃ b, sign (R := ℝ) p k * side b = -1 := by
  rcases eq_or_eq_neg_of_abs_eq (abs_sign p k) with h | h
  · exact ⟨false, by simp [h, side]⟩
  · exact ⟨true, by simp [h, side]⟩

/-- Every stable box admits simultaneous strictly ordered rational cuts,
independently of the subsequent choice of tests and weights. -/
theorem rational_cuts (hn : 1 ≤ n) (hs : K.Stable) :
    ∃ d : Fin (n - 2) → ℚ, (∀ k, 0 < d k) ∧ StrictMono d ∧
      ∀ (r : ℕ) (t w : Fin r → ℝ) (p : ℕ), p ≤ 1 →
        Separated ⟨fun k ↦ d k, t, w⟩ K p := by
  let R (b : Bool) := Classical.choice (Reading.exists_of_mem hn hs (tip_mem K b))
  obtain ⟨d, hd, hm, hc⟩ := separators hn hs R
  refine ⟨d, hd, hm, ?_⟩
  intro r t w p hp k
  obtain ⟨b, hb⟩ := worst p k.val
  have h := signs_at_cut (R b) (tip_mem K b) (hc k b) p hp
  rw [tip, point_eval hn hp, ite_self, mul_add, ← mul_assoc, hb, neg_one_mul, ← sub_eq_add_neg]
    at h
  exact h

end

end SPR.General.Split
