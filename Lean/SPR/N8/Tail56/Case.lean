import SPR.N8.Tail56.Conclusion
import SPR.N8.Tail56.Long

/-!
# The two terminal readings are incompatible with a reflected even width
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open Five Five.Interp Middle

variable {B : Data} (I : Interp B)

theorem admissible (hm : 0 < B.H.eval B.m) (hj : B.m < B.j) :
    let T := meter I (fast B)
    if fast B then 0 ≤ T.k ∧ T.k < 4 else bound B ≤ T.k ∧ T.k < 3 := by
  dsimp only
  cases hb : fast B
  · have hs := (choice B _ hb.symm).2 rfl
    change bound B ≤ 2-mean B.D B.p ∧ 2-mean B.D B.p < 3
    exact ⟨(weight I hs hm hj).le,by linarith only [mean_nn B.dw B.dd B.ppos]⟩
  · change 0 ≤ 2-(mean B.D B.p-1) ∧ 2-(mean B.D B.p-1) < 4
    constructor
    · linarith only [mean_le B.dw B.dd B.ppos]
    · linarith only [mean_nn B.dw B.dd B.ppos]

theorem exclude (B : Data) (he : B.E.coeff 0 = 0) (h : Touch B false)
    (hj : B.m < B.j) : False := by
  obtain ⟨I⟩ := B.interp
  have hm : 0 < B.H.eval B.m ∧ B.S B.L B.m+B.δ*B.X B.m*B.E.eval B.m = 0 := h
  let b := fast B
  let T := meter I b
  have hu := compare I h rfl (positive I hm.1 hj) (curve B b B.hm B.ml)
    (curve B b (B.hm.trans B.mp) B.pl)
  have hv := Price.conclusion B h (long B he h) T.k (admissible I hm.1 hj)
  have hp : 2-T.k = T.N := by unfold Meter.k; ring
  have hc : Price.left b (z B) T.k = T.c := rfl
  have hd : Price.right b (z B) T.k = T.d := by
    rw [Price.right,hc,hp]
    rfl
  change Price.sum B b B.p 1 (2-T.k) ≤
    Price.sum B b B.m (Price.left b (z B) T.k) (Price.right b (z B) T.k) at hv
  rw [hc,hd,hp] at hv
  have h₁ := mul_le_mul_of_nonneg_left hv B.dp.le
  rw [← Price.read B b B.hm B.ml,← Price.read B b (B.hm.trans B.mp) B.pl,one_mul] at h₁
  exact hu.not_ge h₁

end
end SPR.N8.Tail56
