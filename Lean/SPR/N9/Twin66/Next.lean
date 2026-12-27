import SPR.N9.Twin66.Gaps

/-!
# Subtract monic products before computing the next coefficient
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Five (Form)
variable {L : Frame} {I : Plot L} {P : Bridge I}

/-- Only the second product and the difference need to be tracked. -/
private structure Pair (n : ℕ) (k : ℝ) (f g : ℝ → ℝ) : Prop where
  monic : Form (n+1) 1 g
  drop : Form n k (fun t => f t - g t)

namespace Pair

private theorem start (a b : ℝ) : Pair 0 (b-a) (fun t => t-a) (fun t => t-b) := by
  refine ⟨Form.linear b, C (b-a),by simp,by simp,?_⟩
  intro t
  rw [eval_C]
  ring

private theorem next {n : ℕ} {k : ℝ} {f g : ℝ → ℝ}
    (a b : ℝ) (h : Pair n k f g) :
    Pair (n+1) (k+(b-a)) (fun t => f t*(t-a)) (fun t => g t*(t-b)) := by
  refine ⟨by simpa only [mul_one] using h.monic.mul (Form.linear b),?_⟩
  have he := (h.drop.mul (Form.linear a)).add (h.monic.times (b-a))
  simp only [mul_one] at he
  convert he using 1
  funext t
  ring

end Pair

theorem coefficient (P : Bridge I) :
    P.k = I.β-L.x+(I.W-L.y)+(0-L.τ)+(L.c-L.τ)+(L.d- -I.g)+(L.j-L.w)+(L.z-L.w) := by
  have a := Pair.start L.x I.β
  have b := Pair.next L.y I.W a
  have c := Pair.next L.τ 0 b
  have d := Pair.next L.τ L.c c
  have e := Pair.next (-I.g) L.d d
  have f := Pair.next L.w L.j e
  have g := Pair.next L.w L.z f
  have hp := L.Uf.mul P.form
  rw [one_mul] at hp
  obtain ⟨p,_,h₁,h₂⟩ := hp
  obtain ⟨q,_,h₃,h₄⟩ := g.drop
  have he : p = q := by
    apply Polynomial.funext
    intro t
    rw [← h₂,← h₄]
    dsimp only
    rw [← P.primary]
    simp only [Frame.V,Plot.Y,Frame.core,Frame.T,Plot.a,sub_zero,sub_neg_eq_add]
    rw [sub_sq_comm L.w,← neg_sub (t) I.W,mul_neg,neg_mul,← sub_eq_add_neg]
    simp only [sq,mul_assoc]
  rw [← h₁,he]
  exact h₃

theorem coefficient_bound (P : Bridge I) :
    (I.W-L.v) - 2*(L.w-L.v) < P.k := by
  rw [coefficient]
  linarith only [I.τβ,L.τc,L.vd,L.yh.trans L.hj,
    L.xy.trans (L.yl.trans L.lz),I.gp]

end
end SPR.N9.Twin66
