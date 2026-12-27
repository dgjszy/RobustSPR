import SPR.N9.Minor.Mixture

/-!
# The same repeated differences at three physical marks
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def P (r : ℝ → ℝ) := r 1 - r 0 - deriv r 0
def J (r : ℝ → ℝ) := r L.F - r 0 - L.F * deriv r 0
def U (r : ℝ → ℝ) := r L.F - r 1 - L.e * deriv r 1
def V (r : ℝ → ℝ) := r 1 - r L.F + L.e * deriv r L.F

structure Satisfies (r : ℝ → ℝ) : Prop where
  zero : DifferentiableAt ℝ r 0
  one : DifferentiableAt ℝ r 1
  last : DifferentiableAt ℝ r L.F
  pos : 0 < L.U r
  bound : L.e ^ 2 * P r ≤ L.U r
  ordered : L.F ^ 2 * P r * L.V r ≤ L.J r * L.U r

theorem compare {r : ℝ → ℝ} {j : Jet ℝ} (H : L.HasReadings r j)
    (hp : L.Reaches j) (hq : 0 ≤ mix L.e j j) : L.Satisfies r := by
  have hd := L.den_pos
  have he := L.base_pos
  have hv := hp.2
  rw [H.c] at hv
  refine ⟨H.dif₀,H.dif₁,H.dif₂,pos_of_mul_pos_right hv (sq_nonneg _),?_,?_⟩
  · have h := hp.1
    rw [H.a,H.c] at h
    apply le_of_mul_le_mul_left _ (show 0 < L.den ^ 2 * L.base ^ 2 by positivity)
    unfold P U
    linarith only [h]
  · simp only [mix,H.a,H.b,H.c,H.d,N,Nat.cast_one,sub_nonneg] at hq
    apply le_of_mul_le_mul_left _ (show 0 < L.den ^ 2 * L.base ^ 2 by positivity)
    unfold P V J U F
    unfold F at hq
    linarith only [hq]

theorem model {k : ℝ} (hk : 0 < k) {a w : ℕ → ℝ} (ha : L.Allowed a)
    (hp : 0 < sum₅ a) (hw : ∀ i < 3, 0 ≤ w i) (hh : 0 < w 0) :
    L.Satisfies (L.ratio a k w) :=
  L.compare (L.actual a k w) (L.spread hk ha hp hw hh) (L.det hk ha hw)

end Site

end
end SPR.N9.Minor

