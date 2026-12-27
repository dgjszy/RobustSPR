import SPR.N8.TailPeak.Coordinates

/-!
# The reference and lower spectrum at the maximum
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

theorem reference : Log P.t P.W P.first P.second := by
  have h := ((Log.power P.pos 4).mul (Log.line P.ct.ne)).mul (Log.line P.dt.ne)
  simpa only [Frame.W,first,second,C,I,Nat.cast_ofNat] using! h

theorem residual : Log P.t P.L.val (2 * P.α) (4 * P.α ^ 2 - 2 * P.β) := by
  refine ⟨fun _ => 0,continuous_const,fun z => ?_⟩
  dsimp only
  have := P.lp
  rw [α,β]
  field_simp
  unfold Twin.Pair.val Twin.quad
  ring

theorem base :
    Relative P.t P.first P.second (P.S P.L) (P.S P.L P.t * P.slope) (P.S P.L P.t * P.curve) := by
  have h := ((Log.line P.xt.ne).mul (Log.line P.yt.ne)).sq.mul
    ((Log.line P.τt.ne).sq.mul P.residual)
  apply Relative.of_log h
  · unfold slope A B J
    ring
  · unfold curve A B J
    ring

end Point

end
end SPR.N8.TailPeak
