import SPR.N8.Horizontal.Points

/-!
# Exact endpoint arithmetic at the four corners
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

/-- The fraction has positive denominator and evaluates to its second argument. -/
structure Known (a : Fr) (x : ℝ) : Prop where
  toLo : Lo a x
  toHi : Hi a x
  pos : 0 < a.d

namespace Known

variable {a b : Fr} {x y : ℝ}

theorem read (a : Fr) (h : 0 < a.d) : Known a (val a) :=
  ⟨(exact_val a h).1,(exact_val a h).2,h⟩

theorem add (h : Known a x) (k : Known b y) : Known (a + b) (x + y) :=
  ⟨h.toLo.add k.toLo,h.toHi.add k.toHi,Nat.mul_pos h.pos k.pos⟩

theorem mul (h : Known a x) (k : Known b y) : Known (a * b) (x * y) :=
  ⟨h.toLo.mul k.toLo,h.toHi.mul k.toHi,Nat.mul_pos h.pos k.pos⟩

theorem sq (h : Known a x) : Known (a ^ 2) (x ^ 2) :=
  ⟨h.toLo.pow 2,h.toHi.pow 2,pow_pos h.pos 2⟩

theorem div (h : Known a x) (k : Known b y) (hy : 0 < y) : Known (a / b) (x / y) := by
  have hp := mul_pos hy (Nat.cast_pos (α := ℝ) |>.mpr k.pos)
  have hn : 0 < b.n := Nat.cast_pos (α := ℝ) |>.mp (hp.trans_le k.toHi.le)
  exact ⟨h.toLo.div k.toHi hy,h.toHi.div k.toLo hy,Nat.mul_pos h.pos hn⟩

theorem peak (h : Known a x) (k : Known b y) : Known (a.lower b) (max x y) := by
  unfold Fr.lower
  split
  next he =>
    have hxy := h.toHi.check k.toLo (by
      simp only [Fr.valid,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Nat.mul_pos h.pos k.pos,he⟩)
    rwa [max_eq_right hxy]
  next he =>
    have hyx := k.toHi.check h.toLo (by
      simp only [Fr.valid,Fr.le,Bool.and_eq_true,decide_eq_true_eq] at he ⊢
      exact ⟨Nat.mul_pos k.pos h.pos,(lt_of_not_ge he).le⟩)
    rwa [max_eq_left hyx]

theorem edge_cap {t : Fr} {z : ℝ} (h : Known a x) (k : Known b y)
    (e : Known t z) (hp : 0 < x) : Known (edge a b t) (cap x y z) :=
  (h.add (k.mul e)).sq.div ((h.add k).mul (h.add e))
    (mul_pos (add_pos_of_pos_of_nonneg hp k.toLo.nn) (add_pos_of_pos_of_nonneg hp e.toLo.nn))

end Known

end Test

end
end SPR.N8.Horizontal
