import SPR.N8.Orientation.FullRoots
import SPR.N8.Middle.Tangency
import SPR.N8.ThreePairs.Ratios
import SPR.N8.Head.Propagation

/-!
# The physical quartic residual at the upper corner

Extract exactly the two specified squares. The leading coefficient
of the quotient is the product of the two even leading coefficients,
which may depend on the orientation. They will cancel at the weak root.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View Middle Early Chord

noncomputable section

theorem Middle.Four.top {P : ℝ[X]} {r s h k : ℝ} (hf : Four P r s h k)
    (h₀ : 0 < P.eval 0) (hr : 0 < r) :
    0 < P.leadingCoeff ∧ P.coeff 4 = P.leadingCoeff := by
  have hn : P ≠ 0 := by intro h; simp [h] at h₀
  have hp := hr.trans hf.rs
  have hq := hp.trans hf.sh
  have he : P = C P.leadingCoeff * ((X-C r)*(X-C s)*(X-C h)*(X-C k)) := by
    apply Polynomial.funext
    intro t
    rw [hf.factor hn]
    simp only [eval_mul,eval_C,eval_X,eval_sub]
    ring
  constructor
  · rw [hf.factor hn] at h₀
    simp only [sub_zero] at h₀
    exact pos_of_mul_pos_left (pos_of_mul_pos_left (pos_of_mul_pos_left
      (pos_of_mul_pos_left h₀ (hq.trans hf.hk).le) hq.le) hp.le) hr.le
  · have hd : P.natDegree = 4 := by
      conv_lhs => rw [he]
      rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hn)]
      have m₁ := (monic_X_sub_C r).mul (monic_X_sub_C s)
      have m₂ := m₁.mul (monic_X_sub_C h)
      simp only [natDegree_mul m₂.ne_zero (monic_X_sub_C k).ne_zero,
        natDegree_mul m₁.ne_zero (monic_X_sub_C h).ne_zero,
        natDegree_mul (monic_X_sub_C r).ne_zero (monic_X_sub_C s).ne_zero,natDegree_X_sub_C]
    rw [← hd,coeff_natDegree]

theorem Witness.even_four {K : Box 8} (W : Witness K) (d e : Bool) :
    Four (E K d e) (W.band d 0 e) (W.band d 2 e) (W.band d 4 e) (W.band d 6 e) := by
  refine ⟨ev_degree _ (end_degree K e).1, W.band_lt d (by cases e <;> decide),
    W.band_lt d (by cases e <;> decide),W.band_lt d (by cases e <;> decide),?_,?_,?_,?_⟩
  all_goals exact W.band_even_zero d _ e (by decide)

theorem Witness.Regular.four {K : Box 8} {W : Witness K} (R : W.Regular) (d : Bool) :
    Four (ev d (evenAxis W.poly)) (R.root d 0) (R.root d 2) (R.root d 4) (R.root d 6) :=
  ⟨ev_degree _ (evenAxis_degree_le (natDegree_numeratorPoly_le _)),
    R.root_mono _ (by decide),R.root_mono _ (by decide),R.root_mono _ (by decide),
    R.root_even _ _ (by decide),R.root_even _ _ (by decide),
    R.root_even _ _ (by decide),R.root_even _ _ (by decide)⟩

theorem Witness.spectrum_top {K : Box 8} (W : Witness K) (d e o : Bool) :
    (View.spectrum K W.poly d e o).coeff 8 =
      (ev d (evenAxis W.poly)).coeff 4 * (E K d e).coeff 4 := by
  have h₁ : (ev d (evenAxis W.poly)).natDegree ≤ 4 :=
    ev_degree _ (evenAxis_degree_le (natDegree_numeratorPoly_le _))
  have h₂ : (E K d e).natDegree ≤ 4 := ev_degree _ (end_degree K e).1
  have h₃ : (od d (oddAxis W.poly)).natDegree ≤ 3 :=
    od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  have h₄ := H_degree K d o
  have h₅ := natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add natDegree_X.le h₃)) h₄)
  rw [View.spectrum,coeff_add,coeff_eq_zero_of_natDegree_lt (h₅.trans_lt (by decide : 7 < 8)),
    add_zero, show 8 = 4+4 by rfl,coeff_mul_add_eq_of_natDegree_le h₁ h₂]

namespace Head

variable {S J : ℝ[X]} {u v : ℝ}

/-- Physical factorization, with the top coefficient tracked before normalization. -/
structure Split (S J : ℝ[X]) (u v : ℝ) : Prop where
  ray : Ray J
  degree : J.natDegree ≤ 4
  top : J.coeff 4 = S.coeff 8
  factor : ∀ t, S.eval t = J.eval t * (v-t)^2 * (u-t)^2

theorem extract (hs : Ray S) (hd : S.natDegree ≤ 8) (hu : 0 < u) (huv : u < v)
    (zu : S.eval u = 0) (zv : S.eval v = 0) : ∃ J, Split S J u v := by
  obtain ⟨U,hU,du,eu,cu⟩ := hs.remove hu zu
  obtain ⟨J,hJ,dj,ej,_⟩ := hU.remove (hu.trans huv) (cu v huv zv)
  have h₁ : J.natDegree ≤ 4 := by omega
  have hf (t : ℝ) : S.eval t = J.eval t * (v-t)^2 * (u-t)^2 := by rw [eu,ej]
  refine ⟨J,hJ,h₁,?_,hf⟩
  let R := (X-C v)^2 * (X-C u)^2
  have hm : R.Monic := ((monic_X_sub_C v).pow 2).mul ((monic_X_sub_C u).pow 2)
  have hr : R.natDegree = 4 := by
    simp only [R,natDegree_mul ((monic_X_sub_C v).pow 2).ne_zero
      ((monic_X_sub_C u).pow 2).ne_zero,natDegree_pow,natDegree_X_sub_C]
  have he : S = J * R := by
    apply Polynomial.funext
    intro t
    rw [hf]
    simp only [R,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    ring
  rw [he,show 8 = 4+4 by rfl,coeff_mul_add_eq_of_natDegree_le h₁ hr.le,
    show R.coeff 4 = 1 from hr ▸ hm.coeff_natDegree,mul_one]

theorem Split.ratio_eq (h : Split S J u v) (x y : ℝ) :
    ratio x y S = ratio x y J * Chord.dist x y v ^ 2 * Chord.dist x y u ^ 2 := by
  simp only [ratio,h.factor,abs_mul,abs_pow,Chord.dist,div_pow,← div_mul_div_comm,
    abs_sub_comm v,abs_sub_comm u]

end Head
end
end SPR.N8
