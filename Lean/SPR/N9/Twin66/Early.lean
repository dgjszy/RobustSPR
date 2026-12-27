import SPR.N9.Twin66.Source

/-!
# Keep the first pole in the lower bound on the early payment
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Five (Form)
variable {L : Frame} {I : Plot L} {P : Bridge I}

namespace Marked
variable (T : Marked L) (I : Plot L)

private theorem move {H N Y i : ℝ} (hp : 0 < H)
    (hn : H < N) (hl : N < 1) (hh : N < 2*Y) (hi : 2*i < 1) :
    (1-Y/H)*(1-i*H) < (1-Y/N)*(1-i*N) := by
  have ht := hp.trans hn
  have h : i*H*N < Y := by
    linarith only [mul_lt_mul_of_pos_right hi (mul_pos hp ht),
      mul_lt_mul_of_pos_right (hn.trans hl) ht,hh]
  field_simp
  linarith only [mul_pos (sub_pos.mpr hn) (sub_pos.mpr h)]

theorem early :
    let G := T.distances I
    G.δ*(1-G.i*G.H) < G.g*(G.V+G.Y)*(1+G.i*G.V) := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨F⟩ := K.shape
  let G := T.distances I
  have ht : 2*G.i < 1 := by
    have h : G.g+G.σ/G.V+2*G.w+G.q-G.i < G.ℓ := (T.budget I).price
    linarith only [h,G.l1,G.gp,div_pos G.sp G.vp,G.iw,G.iq]
  have hn : G.H < L.m-L.v := sub_lt_sub_right L.hm _
  have hu : L.m-L.v < 1 := (sub_lt_sub_right L.mp _).trans_eq T.unit
  have hy : L.m-L.v < 2*G.Y := by
    change L.m-L.v < 2*(L.y-L.v)
    linarith only [F.middle]
  refine (move G.hp hn hu hy ht).trans ?_
  change _ < (T.distances I).g * _ * _
  rw [T.g_eq]
  have h := I.paid
  unfold Plot.rate at h
  have hp := L.ypos
  have hv := sub_pos.mpr L.vm
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  simp only [G,distances,add_sub_cancel]
  field_simp at h ⊢
  linarith only [h]

end Marked

end
end SPR.N9.Twin66
