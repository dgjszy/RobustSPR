import SPR.N8.Stack.Ceiling

/-!
# Upper bound on the first lower even distance

Clipped subtraction also covers the case of a nonpositive coefficient.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 exact_val val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

omit h in
private theorem ratio {a b : Fr} {x y z : ℝ} (ha : Hi a x) (hb : Lo b y)
    (hz : 0 ≤ z) (he : y * z ≤ x) : Hi (a / b) z := by
  rcases hb.nn.eq_or_lt with ht|ht
  · have hn : b.n = 0 := by
      have := hb.le
      simpa [← ht] using this
    refine ⟨hz,?_⟩
    change z*(↑(a.d*b.n):ℝ) ≤ _
    simp [hn]
  · exact (ha.div hb ht).weaken hz ((le_div_iff₀ ht).mpr (by rwa [mul_comm]))

theorem low : ∃ l, 0 ≤ l ∧ l ≤ F.A ∧ Lo (lower b) l ∧ Hi (lower b) l := by
  have hd : 0 < (lower b).d := by
    unfold lower
    split
    next hv =>
      have he := (Bool.and_eq_true_iff.mp hv).2
      exact (den he).2
    · exact Nat.one_pos
  have he := exact_val _ hd
  exact ⟨_,he.1.nn,below h.lowA hd,he⟩

theorem highI : Hi (inner b) F.I := by
  obtain ⟨l,hl,ha,hl₁,hl₂⟩ := h.low
  have hd := (h.highE.sub hl₁ (ha.trans h.hf.late.le)).div
    (l1.add (((l1.div h.sh F.sp).sub h1 (sub_pos.mp F.hp).le).mul hl₁))
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg F.hp.le hl))
  change Hi (gap b) (F.D l) at hd
  have hx := (h.highQ.mul ((h1.sub h.al F.at'.le).add hd)).add
    ((h.highR.mul (h1.sub h.sl F.st.le)).mul hd)
  have hr := ratio hx (h.al.clip hd) F.Ip.le (by
    rcases le_total 0 (F.a-F.D l) with ht|ht
    · rw [max_eq_right ht]
      exact h.hf.inner l hl ha
    · rw [max_eq_left ht,zero_mul]
      exact hx.nn)
  have hj := (h4.mul h.sh).mul ((h.highV.div (l1.add ((l1.sub h.highY F.yt.le).div h2
    two_pos)) (add_pos one_pos (div_pos (sub_pos.mpr F.yt) two_pos))).pow 2)
  exact (hr.best (hj.weaken F.Ip.le h.hf.extra)).best (h1.weaken F.Ip.le F.It.le)

end Inside

end Test

end
end SPR.N8.Stack
