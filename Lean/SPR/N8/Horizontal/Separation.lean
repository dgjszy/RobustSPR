import SPR.N8.Horizontal.Squares
import SPR.N8.Horizontal.Outer
import SPR.N8.Twin.Select

/-!
# Separation of the two residual pairs by the subleading coefficient
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Layout

variable (A : Layout)

open Twin

variable {S : ℝ[X]}

theorem ordered {L M : Pair} (hg : Gate A) (hp : 0 < S.coeff 8)
    (ht : S.coeff 7 ≤ -2 * S.coeff 8 * (A.a + A.b + A.w + A.y))
    (hn : ¬ Early.Paid S A.a A.b A.u A.v)
    (ha : 0 < S.eval A.a) (hb : 0 < S.eval A.b)
    (hf : ∀ t, S.eval t = S.coeff 8 * L.val t * M.val t * (A.v - t) ^ 2 * (A.u - t) ^ 2)
    (hm : L.m ≤ M.m) :
    L.m < A.a ∧ A.y < M.m := by
  rw [coefficient L M A.u A.v hf] at ht
  have hc : A.a+A.b+A.w+A.y ≤ L.m+M.m+A.u+A.v :=
    le_of_mul_le_mul_left (a := 2*S.coeff 8) (by linarith only [ht]) (by positivity)
  have hy : A.a < M.m := by
    linarith only [hc,hm,outer hg,A.ab,A.bw,A.wy]
  have he := arrange A.ap A.ab hp hn ha hb hf hy
  have hl : L.m < A.a := by
    by_contra! hh
    exact he.not_ge ((pow_le_pow_left₀ A.ap.le hh 2).trans (L.bound (A.ap.le.trans hh)))
  exact ⟨hl,by linarith only [hc,outer hg,hl]⟩

theorem separation (hg : Gate A) (hp : 0 < S.coeff 8)
    (ht : S.coeff 7 ≤ -2 * S.coeff 8 * (A.a + A.b + A.w + A.y))
    (hn : ¬ Early.Paid S A.a A.b A.u A.v)
    (ha : 0 < S.eval A.a) (hb : 0 < S.eval A.b)
    (hr : Early.Ray S) (hd : S.natDegree ≤ 8) (hu : S.eval A.u = 0) (hv : S.eval A.v = 0) :
    ∃ L M : Pair, (L.m < A.a ∧ A.y < M.m) ∧
      ∀ t, S.eval t = S.coeff 8 * L.val t * M.val t * (A.v - t) ^ 2 * (A.u - t) ^ 2 := by
  obtain ⟨J,hj⟩ := Head.extract hr hd A.up A.uv hu hv
  obtain ⟨L,M,h⟩ := Twin.split hj.degree (hj.top.trans_gt hp) hj.ray
  have hf (t) : S.eval t = S.coeff 8*L.val t*M.val t*(A.v-t)^2*(A.u-t)^2 := by
    rw [hj.factor,h,hj.top]
  rcases le_total L.m M.m with hm|hm
  · exact ⟨L,M,A.ordered hg hp ht hn ha hb hf hm,hf⟩
  · have h₁ (t) : S.eval t = S.coeff 8*M.val t*L.val t*(A.v-t)^2*(A.u-t)^2 := by
      rw [hf,mul_right_comm (S.coeff 8)]
    exact ⟨M,L,A.ordered hg hp ht hn ha hb h₁ hm,h₁⟩

end Layout

end
end SPR.N8.Horizontal
