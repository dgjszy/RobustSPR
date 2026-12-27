import SPR.General.Recovery.Threshold

/-!
# Two scalar equations determine the cone at one frequency
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- A unit interior normal and the intercepts on both transverse lines. -/
structure Frame where
  p : ℝ
  q : ℝ
  unit : p^2 + q^2 = 1
  l : ℝ
  r : ℝ

namespace Frame

variable (F : Frame) {J : RawBox n} {t : ℝ}

def inside (n : ℕ) (t : ℝ) := test n t F.p F.q
def left (n : ℕ) (t : ℝ) := test n t (-F.q + F.l * F.p) (F.p + F.l * F.q)
def right (n : ℕ) (t : ℝ) := test n t (F.q + F.r * F.p) (-F.p + F.r * F.q)

/-- Two homogeneous equations in the endpoints and one open inequality. -/
def FitsBox (K : RawBox n) (t : ℝ) : Prop :=
  0 < F.inside n t (ends K) ∧ F.left n t (ends K) = 0 ∧ F.right n t (ends K) = 0

theorem exists_fit (hn : 1 ≤ n) (hs : K.Stable) (ht : 0 < t) :
    ∃ F : Frame, F.FitsBox K t := by
  obtain ⟨p,q,hu,hp⟩ := pivot K hn ht hs
  obtain ⟨l,hl⟩ := cut hn ht hp (-q) p
  obtain ⟨r,hr⟩ := cut hn ht hp q (-p)
  exact ⟨⟨p,q,hu,l,r⟩,(test_pos hn ht).mpr hp,hl,hr⟩

private theorem across (hn : 1 ≤ n) (ht : 0 < t) {p q a b : ℝ}
    (hp : 0 < test n t p q (ends K)) (hz : test n t a b (ends K) = 0)
    {d : ℝ} (hd : 0 ≤ d) (e : ℝ) :
    Accept K t (d * a + e * p) (d * b + e * q) ↔ 0 < e := by
  have h₁ := (test_pos hn ht).mp hp
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := reaches K hn t a b
    have h₂ := h f hf
    apply pos_of_mul_pos_left _ (h₁ f hf).le
    linear_combination h₂ + d * (he.symm.trans hz)
  intro h f hf
  have h₂ := hz.symm.trans_le (test_le hn ht hf a b)
  have h₃ := add_pos_of_nonneg_of_pos (mul_nonneg hd h₂) (mul_pos h (h₁ f hf))
  linear_combination h₃

/-- The two half-planes, including the zero transverse coordinate. -/
theorem criterion (hn : 1 ≤ n) (ht : 0 < t) (h : F.FitsBox K t) (x y : ℝ) :
    Accept K t x y ↔
      if 0 ≤ F.p * y - F.q * x then 0 < F.p * x + F.q * y - (F.p * y - F.q * x) * F.l
      else 0 < F.p * x + F.q * y - (F.q * x - F.p * y) * F.r := by
  split
  · rename_i hd
    refine Iff.trans ?_ (across hn ht (p := F.p) (q := F.q)
      (a := -F.q + F.l * F.p) (b := F.p + F.l * F.q) h.1 h.2.1 hd _)
    apply iff_of_eq
    congr 1
    · linear_combination -x * F.unit
    linear_combination -y * F.unit
  rename_i hd
  have h' : 0 ≤ F.q * x - F.p * y := by linarith
  refine Iff.trans ?_ (across hn ht (p := F.p) (q := F.q)
    (a := F.q + F.r * F.p) (b := -F.p + F.r * F.q) h.1 h.2.2 h' _)
  apply iff_of_eq
  congr 1
  · linear_combination -x * F.unit
  linear_combination -y * F.unit

theorem same (hn : 1 ≤ n) (ht : 0 < t) (h : F.FitsBox K t) (h' : F.FitsBox J t) :
    Same K J t := by
  intro x y
  rw [F.criterion hn ht h,F.criterion hn ht h']

end Frame

end
end SPR.General.Recovery
