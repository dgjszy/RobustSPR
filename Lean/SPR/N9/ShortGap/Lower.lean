import SPR.N9.ShortGap.Joint
import SPR.N9.ShortGap.Bounds

/-!
# A certified lower rate for either remaining test
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8 SPR.N8.Stack SPR.N8.Certificate.Grid
open SPR.N8.Stack.Test (vl vh rl rh ql qh bl bh mh)
open SPR.N8.Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 val Exact exact_val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem total :
    (2 * ((b 0).hi + joint b) + ShortGap.ah b).valid 1 = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have hd : 0 < (joint b).d := by
    have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
    change 0 < 1 * ((b 0).hi.d * (joint b).d) * (ShortGap.ah b).d * 1 at hp
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp)))
  have hh := (h.together_bound hd).2
  have ht := (exact_val (b 0).hi (h.pos 0 (by decide))).2.add (exact_val _ hd).2
  have hu := ((h2.mul ht).add h.highA).check l1 he
  linarith only [hu,hh,h.hf.total]

theorem low {i : ℕ} (hc : charge b i = true) :
    ∃ l, 0 ≤ l ∧ l ≤ F.A ∧ Exact (lower b i) l := by
  have hd : 0 < (lower b i).d := by
    rcases Bool.or_eq_true_iff.mp hc with hi|ht
    · have he : i = 0 := by simpa using hi
      subst i
      exact Nat.one_pos
    exact (Stack.Test.Inside.den (Bool.and_eq_true_iff.mp ht).2).2
  let x := val (lower b i)
  have he : Exact (lower b i) x := exact_val _ hd
  refine ⟨x,he.1.nn,?_,he⟩
  rcases Bool.or_eq_true_iff.mp hc with hi|ht
  · have hh : i = 0 := by simpa using hi
    subst i
    exact (show x = 0 by change (↑(0:ℕ):ℝ)/↑(1:ℕ)=0; norm_num).trans_le F.Ap.le
  by_contra! hs
  exact Bool.false_ne_true ((h.test (he.2.weaken F.Ap.le hs.le)).symm.trans ht)

end Inside
end
end SPR.N9.ShortGap

