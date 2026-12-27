import SPR.General.Loss.Row
import SPR.General.FiniteContactMoment
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The exact support of first loss

A single physical certificate yields distinct compactified nodes. All its
original positive weights annihilate the tests of degree at most `n - 1`
after rescaling the rows. Interpolation forces exactly `n + 1` rows.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

theorem frequency_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : u ^ 2 / (1 + u ^ 2) = v ^ 2 / (1 + v ^ 2)) : u = v := by
  field_simp at h
  have he : u ^ 2 = v ^ 2 := by linarith
  nlinarith

private theorem rowDot_single (r : RowSpace n) (k : Fin (n + 1)) :
    rowDot r (Pi.single k 1) = r k := by
  classical
  simp [rowDot, Pi.single_apply]

/-- Coincident coordinates yield the same positive ray, also at either endpoint. -/
theorem Row.same_ray (R S : Row K b) (h : R.coord = S.coord) :
    ∃ c : ℝ, 0 < c ∧ compactRow (n := n) R.den R.coord = c • compactRow S.den S.coord := by
  have ends :
      compactRow (n := n) R.den R.coord = (R.scale / S.scale) • compactRow S.den S.coord := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← rowDot_single (compactRow R.den R.coord) j,
      ← rowDot_single (compactRow S.den S.coord) j, R.test, S.test, h, ← mul_assoc,
      div_mul_cancel₀ _ S.nz]
  rcases eq_or_lt_of_le R.axis.1 with h₀ | h₀
  · have hp := div_pos_of_neg_of_neg (R.origin h₀.symm).2 (S.origin (h₀.trans h).symm).2
    exact ⟨_,hp,ends⟩
  rcases lt_or_eq_of_le R.axis.2 with h₁ | h₁
  · obtain ⟨w,_,hw,he,_,ha,_⟩ := R.inner h₀ h₁
    obtain ⟨v,_,hv,hf,_,hc,_⟩ := S.inner (h₀.trans_eq h) (h.symm.trans_lt h₁)
    have hwv := frequency_eq hw hv (he.trans (h.trans hf.symm))
    exact ⟨1,one_pos,by rw [one_smul,ha,hc,hwv,h]⟩
  · have hp := div_pos (R.infinity h₁).2 (S.infinity (h.symm.trans h₁)).2
    exact ⟨_,hp,ends⟩

/-- A physical row description with the original index set. -/
structure Support (D : K.ContactCertificate) (b : ℝ[X]) where
  ref : Reference K b
  row : Fin D.count → Row K b
  den : ∀ i, (row i).den = D.denominator i
  coord : ∀ i, (row i).coord = D.coordinate i

namespace Support

variable {D : K.ContactCertificate}

/-- The normalized polynomial already attached to the selected rows. -/
theorem of_reference (h : Reference K (numeratorPoly D.weak)) :
    Nonempty (Support D (numeratorPoly D.weak)) := by
  have hv : (fun j : Fin (n + 1) ↦ (numeratorPoly D.weak).coeff j) = D.weak :=
    funext (coeff_numeratorPoly _)
  choose r hr using fun i ↦ h.row (D.member i) (D.coordinate_mem i) (by rw [hv, D.contact])
  exact ⟨⟨h,r,fun i ↦ (hr i).1,fun i ↦ (hr i).2⟩⟩

variable (S : Support D b)

include S

theorem injective : Function.Injective D.coordinate := by
  intro i j hij
  obtain ⟨c,hc,he⟩ := (S.row i).same_ray (S.row j) (by rw [S.coord,S.coord,hij])
  rw [S.den,S.coord,S.den,S.coord] at he
  exact D.eq_of_pos_smul_row i j hc he

theorem moment {p : ℝ[X]} (hp : p.natDegree ≤ n - 1) :
    ∑ i, (D.weight i * (S.row i).scale) * p.eval (D.coordinate i) = 0 := by
  obtain ⟨f,hfd,hf⟩ := lift_det S.ref.order S.ref.degree S.ref.inner_pos.2.ne'
    S.ref.coprime (compactPullback_degree_le (n - 1) p)
  let v : RowSpace n := fun j ↦ f.coeff j
  have hv : numeratorPoly v = f := numeratorPoly_eq_of_degree hfd
  have htest (i : Fin D.count) :
      rowDot (compactRow (D.denominator i) (D.coordinate i)) v =
        (S.row i).scale * p.eval (D.coordinate i) := by
    have h := (S.row i).test v
    rwa [S.den,S.coord,hv,hf,compactScalarEval_pullback hp (D.coordinate_mem i)] at h
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero,rowFunctional_apply,htest,mul_assoc] using
    congrArg (rowFunctional v) D.zero_rows

/-- No affine dependence on a smaller support can annihilate all scalar tests. -/
theorem count : D.count = n + 1 := by
  classical
  have hn : D.count ≠ 0 := by
    intro h
    have he : IsEmpty (Fin D.count) := by rw [h]; infer_instance
    simpa using D.weight_sum
  by_contra hne
  have hlt : D.count ≤ n := by have := D.count_le; omega
  let i : Fin D.count := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hd : (Lagrange.basis Finset.univ D.coordinate i).natDegree ≤ n - 1 := by
    rw [Lagrange.natDegree_basis S.injective.injOn (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have h := S.moment hd
  rw [Finset.sum_eq_single i] at h
  · rw [Lagrange.eval_basis_self S.injective.injOn (Finset.mem_univ i),mul_one] at h
    exact (mul_ne_zero (D.weight_pos i).ne' (S.row i).nz) h
  · intro j hj hji
    rw [Lagrange.eval_basis_of_ne hji.symm hj,mul_zero]
  · simp

theorem sorted : ∃ e : Fin (n + 1) ≃ Fin D.count, StrictMono (D.coordinate ∘ e) := by
  rw [← S.count]
  exact ⟨Tuple.sort _,(Tuple.monotone_sort _).strictMono_of_injective
    (S.injective.comp (Tuple.sort _).injective)⟩

end Support
end
end SPR.General.Loss

