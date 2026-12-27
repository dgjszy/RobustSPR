import SPR.N8.Twin.Chords
import SPR.N8.Twin.Tangent

/-!
# Ordering the two components using the actual exclusion

An increasing early chord forces the later centre past a. If the other
factor had intercept at least a², both tangent bounds would apply.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Early

variable {S : ℝ[X]} {a b u v x y k : ℝ}

/-- A late centre on one component forces the other intercept below a². -/
theorem arrange {A B : Pair} (ha : 0 < a) (hab : a < b) (hk : 0 < k)
    (hn : ¬ Paid S a b u v) (hs : 0 < S.eval a) (ht : 0 < S.eval b)
    (hf : ∀ t, S.eval t = k * A.val t * B.val t * (v - t) ^ 2 * (u - t) ^ 2)
    (hl : a < B.m) : A.p < a ^ 2 := by
  have hpos (t : ℝ) (ht : 0 < t) (hz : 0 < S.eval t) : 0 < A.val t ∧ 0 < B.val t := by
    rw [hf] at hz
    have hc := pos_of_mul_pos_left (pos_of_mul_pos_left hz (sq_nonneg _)) (sq_nonneg _)
    exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_left hc (B.nn ht.le)) hk.le,
      pos_of_mul_pos_right hc (mul_nonneg hk.le (A.nn ht.le))⟩
  obtain ⟨p,q⟩ := hpos a ha hs
  obtain ⟨r,s⟩ := hpos b (ha.trans hab) ht
  exact lt_of_not_ge (fun h => hn (paid ha hab hk h hl.le p q r s hf))

/-- Physical conclusion without assuming any root is simple. -/
theorem choose (ha : 0 < a) (hab : a < b) (hb : b < x) (hxy : x < y)
    (hk : 0 < k) (hn : ¬ Paid S a b u v) (hs : 0 < S.eval a) (ht : 0 < S.eval b)
    {R : ℝ[X]} (hr : Ray R) (hd : R.natDegree ≤ 4) (htop : R.coeff 4 = k)
    (hf : ∀ t, S.eval t = R.eval t * (v - t) ^ 2 * (u - t) ^ 2)
    (he : R.eval a / a < R.eval b / b) (hl : R.eval y / y < R.eval x / x) :
    ∃ A B : Pair, A.p < a ^ 2 ∧
      ∀ t, S.eval t = k * A.val t * B.val t * (v - t) ^ 2 * (u - t) ^ 2 := by
  obtain ⟨A,B,h⟩ := Twin.split hd (htop.trans_gt hk) hr
  simp only [htop] at h
  have hh (t) : S.eval t = k*A.val t*B.val t*(v-t)^2*(u-t)^2 := by rw [hf,h]
  have hx (t) : R.eval t / t = k*product A B t := by rw [h,product,mul_assoc,mul_div_assoc]
  rw [hx,hx,mul_lt_mul_iff_right₀ hk] at he hl
  rcases late_center ha hab hb hxy he hl with h₁|h₁
  · have ht' (t) : S.eval t = k*B.val t*A.val t*(v-t)^2*(u-t)^2 := by rw [hh,mul_right_comm k]
    exact ⟨B,A,arrange ha hab hk hn hs ht ht' h₁,ht'⟩
  · exact ⟨A,B,arrange ha hab hk hn hs ht hh h₁,hh⟩

end
end SPR.N8.Twin
