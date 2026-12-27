import SPR.N8.Gram.Bounds
import SPR.N8.Gram.Clip

/-!
# The encoded evaluation and its positive coefficient part
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise
open Certificate.Radix

open MvPolynomial

variable {n b : ℕ} {d : ℕ → ℕ} {p : M}

def encoded (b n : ℕ) (d : ℕ → ℕ) (p : M) :=
  p.eval₂ (Int.castRingHom ℤ) (point d n (b + 1))

def lane (d : ℕ → ℕ) (n : ℕ) (p : M) (j : ℕ) :=
  (NatEncoding.collapse (fun m => code d m n) p).coeff j

theorem Fits.eval (h : Fits n d p) (b : ℕ) :
    encoded b n d p =
      (NatEncoding.collapse (fun m => code d m n) p).eval ((2 ^ (b + 1):ℕ):ℤ) := by
  rw [encoded, eval₂_eq, NatEncoding.collapse_eval]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Int.coe_castRingHom, Int.cast_id]
  exact congrArg (p.coeff m * ·) (point_eq d n (b + 1) m (h m hm).1)

theorem Fits.blockEq (h : Fits n d p) (b : ℕ) :
    encoded b n d p = block (2 ^ (b + 1)) (count d n) (lane d n p) := by
  classical
  rw [h.eval, NatEncoding.collapse_eval, block]
  simp only [lane, NatEncoding.collapse_coeff, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (count d n))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.sum_eq_single_of_mem (code d m n)
    (Finset.mem_range.mpr (codeBound (h m hm).2 n))]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem Fits.coeff (h : Fits n d p) {m : E} (hm : m ∈ p.support) :
    lane d n p (code d m n) = p.coeff m := by
  classical
  rw [lane, NatEncoding.collapse_coeff, Finset.sum_eq_single_of_mem m hm, if_pos rfl]
  intro j hj he
  exact if_neg fun eq => he (h.inj hj hm eq)

theorem absent {j : ℕ} (hj : ∀ m ∈ p.support, code d m n ≠ j) : lane d n p j = 0 := by
  rw [lane, NatEncoding.collapse_coeff]
  exact Finset.sum_eq_zero fun m hm => if_neg (hj m hm)

theorem Fits.lanePos (h : Fits n d p) (j : ℕ) :
    lane d n (Gram.pos p) j = max (lane d n p j) 0 := by
  classical
  by_cases he : ∃ m ∈ p.support, code d m n = j
  · obtain ⟨m, hm, rfl⟩ := he
    rw [h.coeff hm]
    by_cases hp : m ∈ (Gram.pos p).support
    · rw [h.pos.coeff hp, coeffPos]
    · have hv := not_ne_iff.mp (mt mem_support_iff.mpr hp)
      rw [← coeffPos, hv]
      apply absent
      intro u hu eq
      exact hp (h.inj (posSupport p hu) hm eq ▸ hu)
  · push Not at he
    rw [absent he, absent (fun m hm => he m (posSupport p hm)), max_self]

theorem Fits.clipEq (h : Fits n d p) (hb : coefficientMass p < 2 ^ b) :
    encoded b n d (Gram.pos p) = (clip b (count d n) (encoded b n d p) : ℤ) := by
  rw [h.pos.blockEq, h.blockEq, clip_spec (lane d n p) (fun i _ =>
    (NatEncoding.collapse_coeff_natAbs_le_mass (fun m => code d m n) p i).trans_lt hb)]
  exact congrArg (block (2 ^ (b + 1)) (count d n)) (funext h.lanePos)

end
end SPR.N8.Gram
