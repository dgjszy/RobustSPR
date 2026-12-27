import SPR.N8.Price44.Mixed

/-!
# Simultaneous lower bounds on the two prices
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

theorem ztL {r : Fr} {x : ℝ} (hx : Lo r x) (h : x ≤ 1) :
    Lo (ZT c r) (1 - A.z * (1 - x)) :=
  l1.sub ((zh C).mul (h1.sub hx h)) (by
    linarith only [mul_nonneg A.zp.le hx.nn,A.zb,A.b1])

theorem gL : Lo (gain c) A.g := by
  have hu := (ll C).pow 2
  have ht := (l1.sub (ih C) A.i1.le)
  have ha := ((hu.mul ht).div (bh C) A.bp).weaken C.g₂
  have he := ((bl C).sub (zh C) A.zb.le).mul (l1.sub (th C) A.one.le)
  have hr := (l1.sub ((th C).mul (jh C)) (mul_lt_one_of_nonneg_of_lt_one_left
    A.tp.le A.one A.j1.le).le).add (he.mul (l1.sub (jh C) A.j1.le))
  have hs := (((hl C).mul (ztL C (tl C) A.one.le)).mul (ztL C (jl C) A.j1.le)).div
    (bh C) A.bp
  have h₀ := (((hu.weaken C.g₁).best ha).best ((ht.mul (hr.add hs)).weaken C.g₃)).div
    (ih C) A.ip
  rwa [mul_div_cancel_right₀ _ A.ip.ne'] at h₀

omit C in
theorem dbL (A : Model) : A.b ≤ A.dB := by
  unfold Model.dB
  have ht := A.bl
  have hb := A.bp
  have hh := A.b1
  rcases le_total 0 (1-2*A.b-A.l) with h|h
  · rw [max_eq_right h]
    linarith only [mul_nonneg A.bp.le h,sq_nonneg A.b,ht]
  · rw [max_eq_left h]
    linarith only [sq_nonneg (A.l-1),ht]

theorem dbLow : Lo (db c) A.dB := by
  have he := (l1.add (ll C)).pow 2
  have hx := h1.clip ((l2.mul (bl C)).add (ll C))
  rw [← sub_sub] at hx
  exact (he.sub (hx.pow 2) (by
    have hf := dbL A
    unfold Model.dB at hf
    linarith only [hf,A.bp])).div h4 (by norm_num)

end Test

end
end SPR.N8.Price44
