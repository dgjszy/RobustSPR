import SPR.N9.Minor.Approved
import SPR.N9.Minor.Jet

/-!
# The paid sum is a single repeated-node minor
-/

namespace SPR.N9.Minor

noncomputable section

open Cross.Cone
open Finset

namespace Site

variable (L : Site)

def term (k : ℝ) (s i : ℕ) :=
  merge k (read s (i + 1) L.x L.y L.z L.e) (read s i L.x L.y L.z L.e)

def chunk (a : ℕ → ℝ) (k : ℝ) (s : ℕ) := blend 5 a (L.term k s)

theorem sum_terms (k : ℝ) (s t i j : ℕ) :
    tracePair s t 0 i j L.x L.y L.z L.e+
      k * tracePair s t 1 i j L.x L.y L.z L.e+
      k ^ 2 * tracePair s t 2 i j L.x L.y L.z L.e =
    mix L.e (L.term k s i) (L.term k t j) + mix L.e (L.term k t i) (L.term k s j)+
    mix L.e (L.term k s j) (L.term k t i) + mix L.e (L.term k t j) (L.term k s i) := by
  norm_num [tracePair,pair,term,merge,raw,mix]
  ring

theorem paired {s t : ℕ} (hs : s < 3) (ht : t < 3) {a : ℕ → ℝ}
    (ha : L.Allowed a) {k : ℝ} (hk : 0 < k) :
    0 ≤ mix L.e (L.chunk a k s) (L.chunk a k t) + mix L.e (L.chunk a k t) (L.chunk a k s) := by
  have hh := add_nonneg (add_nonneg (L.accepted hs ht (show 0 < 3 by decide) ha)
    (mul_nonneg hk.le (L.accepted hs ht (show 1 < 3 by decide) ha)))
    (mul_nonneg (sq_nonneg k) (L.accepted hs ht (show 2 < 3 by decide) ha))
  unfold total at hh
  rw [← quad_scale,← quad_scale,← quad_add,← quad_add] at hh
  simp only [L.sum_terms,quad_add] at hh
  rw [quad_comm a (fun i j ↦ mix L.e (L.term k s i) (L.term k t j)),
    quad_comm a (fun i j ↦ mix L.e (L.term k t i) (L.term k s j))] at hh
  rw [chunk,chunk,mixBoth,mixBoth]
  linarith only [hh]

def result (a : ℕ → ℝ) (k : ℝ) (w : ℕ → ℝ) := blend 3 w (L.chunk a k)

theorem det {k : ℝ} (hk : 0 < k) {a w : ℕ → ℝ} (ha : L.Allowed a)
    (hw : ∀ i < 3, 0 ≤ w i) :
    0 ≤ mix L.e (L.result a k w) (L.result a k w) :=
  mix_sum _ hw (fun _ hs _ ht ↦ L.paired hs ht ha hk)

end Site

end
end SPR.N9.Minor

