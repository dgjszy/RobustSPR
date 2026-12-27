import SPR.N8.Five.Parabola

/-!
# A reflected even width factors through a cubic without leaving the original box
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem long (B : Data) (he : B.E.coeff 0 = 0) (h : Touch B false) : 2 * B.m < B.l := by
  have hn := B.ew.pos _ B.pm'
  obtain ⟨F,hf⟩ := X_dvd_iff.mpr he
  have hd := B.ew.degree
  have hi := B.ew.coeff
  have hp := B.ew.pos
  rw [hf] at hn hd hi hp
  have hF : F ≠ 0 := by intro hz; simp [hz] at hn
  rw [natDegree_mul X_ne_zero hF,natDegree_X] at hd
  have hw : Width F := by
    refine ⟨by omega,fun i => ?_,fun t ht => ?_⟩
    · simpa only [coeff_X_mul] using hi (i+1)
    · have hg := hp t ht
      rw [eval_mul,eval_X] at hg
      exact pos_of_mul_pos_right hg ht.le
  have hs := B.reversed h hw (by omega) (by intro t; rw [hf,eval_mul,eval_X])
  linarith only [hs,B.hm,B.mp]

end
end SPR.N8.Tail56
