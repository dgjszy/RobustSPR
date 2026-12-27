import SPR.N8.Alternation
import SPR.N8.Translation.StrictTest
import SPR.N8.ContactWord

/-!
# A finite obstruction using only axis evaluations and ordered positive nodes

At a selected corner a strict solution would force the sign of a polynomial
of degree at most seven. Nine alternating signs are impossible. With eight
signs starting positive the necessary negative seventh coefficient contradicts
the endpoint determinant. No weights or assumed lack of a solution occur
in the certificate.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- A physical alternating configuration. Entries are the squared frequencies
and real heights. Only the two polynomial readings at each entry are used. -/
structure AlternatingRows (K : Box 8) (b : ℝ[X]) (k : PhaseChart) (p q : ℕ) where
  x : Fin k.rows → ℝ
  h : Fin k.rows → ℝ
  pos : ∀ i, 0 < x i
  ordered : StrictMono x
  sign : ∀ i : Fin k.rows, Signed (!(k.up i)) (h i)
  even : ∀ i : Fin k.rows, (evenEnd K (quadrantEvenNegative (k.cell p q i))).eval (x i) =
    -(x i) * (oddAxis b).eval (x i) * h i
  odd : ∀ i : Fin k.rows, (oddEnd K (quadrantOddNegative (k.cell p q i))).eval (x i) =
    (evenAxis b).eval (x i) * h i

namespace AlternatingRows

variable {K : Box 8} {b : ℝ[X]} {k : PhaseChart} {p q : ℕ}

private theorem signed_det (R : AlternatingRows K b k p q) (hs : K.Stable)
    {g : ℝ[X]} (hg : ∀ a, K.Contains a → ∀ w, 0 < ratioRe a g w) (i : Fin k.rows) :
    Signed (!(k.up i)) ((contactDeterminant b g).eval (R.x i)) := by
  let e := quadrantEvenNegative (k.cell p q i)
  let o := quadrantOddNegative (k.cell p q i)
  have ha := parityCorner_mem K e o
  have h := (Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mp (hg _ ha) (Real.sqrt (R.x i))
  rw [pairing_axes,Real.sq_sqrt (R.pos i).le,evenAxis_parityCorner,
    oddAxis_parityCorner,R.even i,R.odd i] at h
  have ht : 0 < R.h i * (contactDeterminant b g).eval (R.x i) := by
    apply pos_of_mul_pos_right _ (R.pos i).le
    rw [contactDeterminant,eval_sub,eval_mul,eval_mul]
    linarith only [h]
  have hv := R.sign i
  cases hz : !(k.up i)
  · rw [hz] at hv
    exact pos_of_mul_pos_right ht (show 0 < R.h i from hv).le
  · rw [hz] at hv
    exact neg_of_mul_pos_right ht (show R.h i < 0 from hv).le

private theorem ninth {P : ℝ[X]} (hd : P.natDegree ≤ 7) {x : Fin 9 → ℝ}
    (hm : StrictMono x) (hx : 0 < x 0)
    (h : ∀ i, Signed (i.val % 2 == 1) (P.eval (x i))) : False := by
  have hs : Saturates P 8 (x (Fin.last 8)) x :=
    ⟨hd.trans (by decide),hm,hx.le,le_rfl,h⟩
  have he := hs.estimates.1
  rw [amplitude,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 7 < 8)),mul_zero] at he
  exact he.false

private theorem sign_eq (k : PhaseChart) (i : ℕ) :
    (!k.up i) = if k = .negative then !(i % 2 == 1) else (i % 2 == 1) := by
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with h | h <;> cases k <;> simp [PhaseChart.up,h]

/-- Nine positive nodes in either orientation already preclude strict synthesis. -/
theorem regular (R : AlternatingRows K b k p q) (hs : K.Stable) (hd : b.natDegree ≤ 8)
    (hk : k = .positive ∨ k = .negative) : ¬ K.HasSPR := by
  rintro ⟨g,hg,hw⟩
  have hD := contactDeterminant_degree_le hd hg.le
  rcases hk with rfl | rfl
  · apply ninth hD R.ordered (R.pos ⟨0,by decide⟩)
    intro i
    have h := R.signed_det hs hw i
    rw [sign_eq,if_neg (by decide : PhaseChart.positive ≠ .negative)] at h
    exact h
  · apply ninth (P := -contactDeterminant b g) (by rwa [natDegree_neg]) R.ordered
      (R.pos ⟨0,by decide⟩)
    intro i
    have h := R.signed_det hs hw i
    rw [sign_eq,if_pos rfl] at h
    rw [eval_neg]
    cases hi : (i.val % 2 == 1) <;> rw [hi] at h
    · exact neg_pos.mpr h
    · exact neg_neg_of_pos h

/-- Eight finite nodes and the true leading-term sign give a contradiction too. -/
theorem infinity (R : AlternatingRows K b .infinity p q) (hs : K.Stable)
    (hd : b.natDegree ≤ 8) (h₈ : b.coeff 8 = 0) (h₇ : 0 < b.coeff 7) : ¬ K.HasSPR := by
  rintro ⟨g,hg,hw⟩
  have ha := parityCorner_mem K false false
  have hp := (Shift.strict_test_hurwitz ha.1 ha.2.1 (hs _ ha) hg (hw _ ha)).2
  have htop : 0 < g.coeff 8 := by rw [← hg]; exact hp
  have hs' : Saturates (contactDeterminant b g) 7 (R.x (Fin.last 7)) R.x := by
    refine ⟨contactDeterminant_degree_le hd hg.le,R.ordered,(R.pos ⟨0,by decide⟩).le,le_rfl,?_⟩
    intro i
    have h := R.signed_det hs hw i
    rw [sign_eq,if_neg (by decide : PhaseChart.infinity ≠ .negative)] at h
    exact h
  have h := hs'.estimates.1
  rw [amplitude,contactDeterminant_coeff_seven hd hg.le,h₈,zero_mul,sub_zero] at h
  norm_num at h
  exact h.not_ge (mul_pos h₇ htop).le

end AlternatingRows
end
end SPR.N8
