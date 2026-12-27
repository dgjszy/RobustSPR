import SPR.N8.Gram.Evaluation

/-!
# A kernel test for the positive part of a polynomial deficit
-/

namespace SPR.N8.Gram

noncomputable section

open SPR.N6.Tail SPR.N6.Tail.TermEncoding
open scoped Pointwise
open Certificate.Radix

/-- If f is the left side minus the two right sides, only the positive
part of f needs to be compared with the geometric mean. -/
def Safe (f j k : ℝ) : Prop :=
  0 ≤ j ∧ 0 ≤ k ∧ f ≤ 2 * Real.sqrt (j * k)

/-- Evaluate these operations only on integers. The slot width is b+1. -/
def check (b N : ℕ) (f j k : ℤ) : Bool :=
  let v := (clip b N f : ℤ)
  DigitSign.unsignedSlots (b + 1) N j && DigitSign.unsignedSlots (b + 1) N k &&
    DigitSign.unsignedSlots (b + 1) N (4 * j * k - v * v)

variable {n b : ℕ} {d : ℕ → ℕ} {p : M}

theorem Fits.nn (h : Fits n d p) (hb : coefficientMass p < 2 ^ b)
    (hc : DigitSign.unsignedSlots (b + 1) (count d n) (encoded b n d p) = true)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ p.eval₂ (Int.castRingHom ℝ) x := by
  classical
  let q := NatEncoding.collapse (fun m => code d m n) p
  rw [h.eval] at hc
  simp only [DigitSign.unsignedSlots, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have he := DigitSign.coeff_nonnegative q (b + 1) (2 ^ b - 1) (count d n)
    (Nat.one_lt_two_pow (by omega)) (fun i => by
      have ht := (NatEncoding.collapse_coeff_natAbs_le_mass (fun m => code d m n) p i).trans_lt hb
      change (q.coeff i).natAbs < 2 ^ b at ht
      rw [pow_succ]
      omega) hc.1
    (by simpa only [Nat.shiftLeft_eq, one_mul, ← Nat.pow_mul, Nat.add_sub_cancel] using hc.2)
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg _ (Finset.prod_nonneg fun j _ => pow_nonneg (hx j) _)
  have hv : 0 ≤ lane d n p (code d i n) := he _
  rw [h.coeff hi] at hv
  change 0 ≤ ((p.coeff i : ℤ) : ℝ)
  exact_mod_cast hv

def twice (p : M) := p + p
def four (p : M) := twice (twice p)

theorem massFour (p : M) : coefficientMass (four p) ≤ 4 * coefficientMass p := by
  unfold four twice
  have h := coefficientMass_add_le p p
  have h' := coefficientMass_add_le (p + p) (p + p)
  omega

def det (f j k : M) := four (j * k) - pos f * pos f

theorem fitsDet {f j k : M} (hf : Fits n d f) (hj : Fits n d j) (hk : Fits n d k) :
    Fits n (fun i => 2 * d i) (det f j k) := by
  have h₁ := hj.mul hk
  have h₂ := h₁.add h₁
  exact (h₂.add h₂).sub (hf.pos.mul hf.pos)

theorem massDet (f j k : M) : coefficientMass (det f j k) ≤
    4 * (coefficientMass j * coefficientMass k) + coefficientMass f * coefficientMass f := by
  exact (massSub _ _).trans (Nat.add_le_add
    ((massFour _).trans (Nat.mul_le_mul_left _ (massMul j k)))
    ((massMul _ _).trans (Nat.mul_le_mul (massPos f) (massPos f))))

theorem detEval {R : Type} [CommRing R] (f j k : M) (x : ℕ → R) :
    (det f j k).eval₂ (Int.castRingHom R) x =
      4 * j.eval₂ (Int.castRingHom R) x * k.eval₂ (Int.castRingHom R) x -
        (pos f).eval₂ (Int.castRingHom R) x * (pos f).eval₂ (Int.castRingHom R) x := by
  simp only [det, four, twice, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul]
  ring

/-- The extra factor of two in the exponent bounds prevents a collision
after squaring. No test of the positivity of a single sample is used. -/
theorem sound {f j k : M} (hf : Fits n d f) (hj : Fits n d j) (hk : Fits n d k)
    (hf' : coefficientMass f < 2 ^ b) (hj' : coefficientMass j < 2 ^ b)
    (hk' : coefficientMass k < 2 ^ b) (hd : coefficientMass (det f j k) < 2 ^ b)
    (hc : let D := fun i => 2 * d i
          check b (count D n) (encoded b n D f) (encoded b n D j) (encoded b n D k) = true)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Safe (f.eval₂ (Int.castRingHom ℝ) x) (j.eval₂ (Int.castRingHom ℝ) x)
      (k.eval₂ (Int.castRingHom ℝ) x) := by
  have he : ∀ i, d i ≤ 2 * d i := fun _ => by omega
  simp only [check, Bool.and_eq_true] at hc
  have h₁ := (hj.mono he).nn hj' hc.1.1 hx
  have h₂ := (hk.mono he).nn hk' hc.1.2 hx
  have hs : 0 ≤ (det f j k).eval₂ (Int.castRingHom ℝ) x := by
    apply (fitsDet hf hj hk).nn hd _ hx
    rw [encoded, detEval]
    have heq := (hf.mono he).clipEq hf'
    unfold encoded at heq
    rw [heq]
    exact hc.2
  rw [detEval] at hs
  refine ⟨h₁, h₂, (posEval f hx).trans ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg h₁ h₂)]
  linarith only [hs]

end
end SPR.N8.Gram
