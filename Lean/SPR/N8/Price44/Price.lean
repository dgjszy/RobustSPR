import SPR.N8.Price44.Cost

/-!
# The affine last term needs only two endpoints
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

omit C in
theorem larger {x : ℝ} {a b : Fr} (he : a.d = b.d) (h : Hi a x ∨ Hi b x) :
    Hi (a.lower b) x := by
  by_cases hd : a.d = 0
  · apply vacuous (h.elim Hi.nn Hi.nn)
    unfold Fr.lower
    split <;> simp [← he,hd]
  have hp := Nat.pos_of_ne_zero hd
  have hp' : 0 < b.d := he ▸ hp
  unfold Fr.lower
  split
  · next hs =>
      have h₀ : val a ≤ val b :=
        (exactVal a hp).2.check (exactVal b hp').1 (Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Nat.mul_pos hp hp'),hs⟩)
      exact h.elim (fun k => (exactVal b hp').2.weaken k.nn ((above k hp).trans h₀)) id
  · next hs =>
      have h₀ : val b ≤ val a := by
        unfold val
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        change ¬ decide (a.n*b.d ≤ b.n*a.d) = true at hs
        simp at hs
        exact_mod_cast hs.le
      exact h.elim id (fun k => (exactVal a hp).2.weaken k.nn ((above k hp').trans h₀))

theorem tip {p q : Fr} (hp : Hi p A.P) (hq : 0 < q.d)
    (he : A.d + A.m * A.F * A.psi ≤ val q + (1 - (1 - A.b) * val q) * A.F * A.psi) :
    Hi (q + (1 - (1 - B c) * q) * F c * psi c p) (A.d + A.m * A.F * A.psi) := by
  have hx := exactVal q hq
  have ht := h1.clip ((l1.sub (bh C) A.b1.le).mul hx.1)
  have hs := le_max_right (0:ℝ) (1-(1-A.b)*val q)
  have hh := le_max_left (0:ℝ) (2*A.P+A.t/A.i-(1+3*A.t))
  apply (hx.2.add ((ht.mul (fH C)).mul (psiH C hp))).weaken (directH C hp).nn
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs A.fp.le) hh))

theorem priceH {p : Fr} (hp : Hi p A.P) :
    Hi (price c p) (A.d + A.V + A.m * A.F * A.psi) := by
  rw [show A.d+A.V+A.m*A.F*A.psi = A.V+(A.d+A.m*A.F*A.psi) by ring]
  apply (eH C).add
  apply (directH C hp).best
  refine larger ?_ ?_
  · rfl
  by_cases hd : 0 < (c 3).d
  · rcases le_total ((1-A.b)*A.F*A.psi) 1 with hs|hs
    · right
      apply tip C hp hd
      have ht := mul_nonneg (sub_nonneg.mpr (above (dh C) hd)) (sub_nonneg.mpr hs)
      unfold Model.m
      linarith only [ht]
    · left
      apply tip C hp hd
      have ht := mul_nonneg (sub_nonneg.mpr (below (dl C) hd)) (sub_nonneg.mpr hs)
      unfold Model.m
      linarith only [ht]
  · left
    apply vacuous (directH C hp).nn
    change (c 3).d * _ = 0
    rw [Nat.eq_zero_of_le_zero (le_of_not_gt hd),zero_mul]

end Test

end
end SPR.N8.Price44
