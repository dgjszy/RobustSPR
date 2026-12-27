import SPR.N8.Price44.Price
import SPR.N8.Price44.JointPrice

/-!
# Discharging the two price inequalities and the small-distance alternative
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

theorem factorL {p : Fr} (hp : Hi p A.P) :
    Lo (1 + (1 - M c) * (1 / p - 1)) (A.m + (1 - A.m) / A.k) := by
  have hv := (l1.div hp A.pp).weaken
    (one_div_le_one_div_of_le A.kp A.kP.le)
  have ha := (l1.sub (mh C) A.m1).mul (hv.sub h1 ((le_div_iff₀ A.kp).mpr (by
    linarith only [A.k1])))
  convert l1.add ha using 1
  ring

variable (E : Inputs A)

include E

theorem firstTest {p : Fr} (hp : Hi p A.P) :
    test c 12 p = false :=
  ((hh C).mul (priceH C hp)).reject
    (((gL C).mul (dbLow C)).mul ((factorL C hp).pow 2)) E.first

theorem secondTest {p : Fr} (hp : Hi p A.P) :
    test c 11 p = false := by
  have hu := (((((fH C).mul (hh C)).mul (lh C)).mul (h1.sub (bl C) A.b1.le)).mul (hp.pow 3))
  have ht := l1.sub ((zh C).mul (hh C)) (mul_lt_one_of_nonneg_of_lt_one_left
    A.zp.le (A.zb.trans A.b1) A.H1.le).le
  exact hu.reject ((((((l27.div h4 (by norm_num)).mul (gL C)).mul ht).mul
    (tl C)).mul (jl C)).mul (dl C)) E.second

theorem smallTest {p : Fr} (hp : Hi p A.P) :
    ((D c + e c + F c * cost c p) * I c).valid
      ((1 - I c) * ZT c (t c) * ZT c (j c)) = false := by
  have hu := ((dh C).add (eH C)).add ((fH C).mul (costH C hp))
  have ht := small E
  rw [mul_comm A.m A.F,mul_assoc A.F] at ht
  exact (hu.mul (ih C)).reject (((l1.sub (ih C) A.i1.le).mul
    (ztL C (tl C) A.one.le)).mul (ztL C (jl C) A.j1.le)) ht

theorem testFalse {p : Fr} (hp : Hi p A.P) (idx : ℕ) : test c idx p = false := by
  unfold test
  split
  · exact hp.reject (vl C) A.vP
  · exact secondTest C E hp
  · exact firstTest C E hp
  · exact smallTest C E hp

end Test

end
end SPR.N8.Price44
