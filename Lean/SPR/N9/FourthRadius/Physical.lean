import SPR.N9.FourthRadius.Move
import SPR.N9.Origin115.Odd

/-!
# Two - sided first - pole test without the fourth position

The readings at c and w are from one upper quadratic. The upper bound uses
three weak poles. The lower bound uses the derivative of the actual width.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 Twelve

variable (C : Chart)

def fractionC :=
  (C.c - C.r) * (C.s - C.c) * (C.c - C.ρ) * (C.π - C.c) / ((C.c - C.a) ^ 2 * (C.c - C.b) ^ 2)

theorem cost_pos : 0 < C.fractionC :=
  div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr C.rc) (sub_pos.mpr (C.cw.trans C.ws)))
    (sub_pos.mpr C.ρc)) (sub_pos.mpr (C.cw.trans C.wπ)))
    (mul_pos (sq_pos_of_pos (sub_pos.mpr (C.ab.trans C.bc)))
      (sq_pos_of_pos (sub_pos.mpr C.bc)))

theorem cost_small (hs : C.row = 6) : C.fractionC < 1 :=
  (div_lt_one (mul_pos (sq_pos_of_pos (sub_pos.mpr (C.ab.trans C.bc)))
    (sq_pos_of_pos (sub_pos.mpr C.bc)))).mpr (C.pole_bill hs)

theorem radius_c {hs : C.row = 6} {L : Twin.Pair} (h : (C.capture hs L).Live) :
    (C.d - C.c) ^ 2 * C.fractionC < L.val C.c := by
  have cd := C.cw.trans (C.ws.trans C.sd)
  have ch := cd.trans C.dh
  have cm := ch.trans C.hm
  have cg := cm.trans (C.mγ hs)
  have cδ := cg.trans C.γδ
  have cl := cδ.trans (C.δp.trans C.pl)
  have h₀ := sub_pos.mpr cm
  have h₁ := sub_pos.mpr (C.ab.trans C.bc)
  have h₂ := sub_pos.mpr C.bc
  have h₃ := sub_pos.mpr ch
  have h₄ := sub_pos.mpr cl
  have he := h.reading (t := C.c) (by simp [Frame.odd, capture]) ch.ne cl.ne
  change L.val C.c * (C.c - C.m) ^ 2 / ((C.c - C.h) * (C.c - C.l)) *
      ((C.a - C.c) ^ 2 * (C.b - C.c) ^ 2) =
    (C.c - C.r) * (C.c - C.s) * (C.c - C.ρ) * (C.c - C.π) * ((C.c - C.γ) * (C.c - C.δ)) at he
  have exact_c : L.val C.c * (C.m - C.c) ^ 2 =
      C.fractionC * ((C.h - C.c) * (C.l - C.c)) * ((C.γ - C.c) * (C.δ - C.c)) := by
    rw [← neg_sub C.h C.c,← neg_sub C.l C.c, neg_mul_neg, sub_sq_comm C.a,
      sub_sq_comm C.b] at he
    unfold fractionC
    field_simp at he ⊢
    generalize L.val C.c = v at *
    linear_combination he
  have h₅ := sub_pos.mpr cd
  have h₆ := sub_pos.mpr cg
  have h₇ := sub_pos.mpr cδ
  have hδ := C.dh.trans (C.hm.trans ((C.mγ hs).trans C.γδ))
  have hh := mul_lt_mul (sub_lt_sub_right C.dh C.c)
    (sub_le_sub_right ((C.mγ hs).trans (C.γδ.trans (C.δp.trans C.pl))).le C.c)
    h₀ h₃.le
  have hg := mul_lt_mul (sub_lt_sub_right (C.mγ hs) C.c)
    (sub_le_sub_right hδ.le C.c) h₅ h₆.le
  have hs' := mul_lt_mul hh hg.le (mul_pos h₀ h₅) (mul_pos h₃ h₄).le
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos h₀)).mp
  rw [exact_c, mul_assoc C.fractionC]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left hs' C.cost_pos)

def minimumRadius := (C.d - C.c) * Real.sqrt C.fractionC

/-- Necessary test on both potential endpoints. No translated root is
silently shifted back to the physical origin. -/
theorem two_limits (hs : C.row = 6) :
    C.fractionC < 1 ∧ 1 < C.tollAt C.minimumRadius C.π ∧
      1 < C.tollAt C.minimumRadius C.s := by
  obtain ⟨L, h, hu⟩ := C.real_live hs
  have hd := C.cw.trans (C.ws.trans C.sd)
  have hr : 0 ≤ C.minimumRadius :=
    (mul_pos (sub_pos.mpr hd) (Real.sqrt_pos.mpr C.cost_pos)).le
  have ht : C.minimumRadius ^ 2 ≤ L.val C.c := by
    rw [minimumRadius, mul_pow, Real.sq_sqrt C.cost_pos.le]
    exact (C.radius_c h).le
  have hw := C.toll_w (hs := hs) (L := L) hu h hr ht
  exact ⟨C.cost_small hs, hw.trans (C.toll_next hr C.wπ (C.πi.trans (C.iu.trans
    (C.uv.trans C.vd)))), hw.trans (C.toll_next hr C.ws C.sd)⟩

end
end SPR.N9.Pole44.Chart
