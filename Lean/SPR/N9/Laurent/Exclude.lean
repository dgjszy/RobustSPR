import SPR.N9.Laurent.Bound
import SPR.N9.Laurent.Growth
import SPR.N9.Laurent.Good

/-!
# Incompatible prices for the two readings of the same even width
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


theorem compare {u v : ℝ}
    (hu : HasDerivAt (F.test F.fast) u F.A.m)
    (hv : HasDerivAt (F.test F.fast) v F.A.p) :
    let T := F.meter F.fast
    T.c * u - T.d * F.test F.fast F.A.m / F.A.m <
      v - T.N * F.test F.fast F.A.p / F.A.p := by
  obtain ⟨H⟩ := F.factor
  obtain ⟨a,d,ha,hd,hh⟩ := (F.meter F.fast).order (A := F.line) F.positive
    (F.good F.positive) F.I.zp F.zpos (F.growth _) F.excess F.pay
    (F.simple _) rfl (F.extra F.fast H).2
  obtain ⟨hx,h₁⟩ := F.equalLeft F.fast ha hu
  obtain ⟨hy,h₂⟩ := F.equalRight F.fast H hd hv
  rw [← hx,← hy,← h₁,← h₂]
  exact hh

include F in
/-- Value and slope comparison forces a strict negative price, while
the shared coefficient weights give a nonnegative price. -/
theorem exclude : False := by
  let b := F.fast
  let T := F.meter b
  have hu := F.compare (F.curve b F.A.hm F.A.ml) (F.curve b (F.A.hm.trans F.A.mp) F.A.pl)
  have hv := F.conclusion T.k F.admissible
  have hp : 2 - T.k = T.N := by unfold Meter.k; ring
  have hc : Tail56.Price.left b F.z T.k = T.c := rfl
  have hd : Tail56.Price.right b F.z T.k = T.d := by
    rw [Tail56.Price.right,hc,hp]
    rfl
  change F.sum b F.A.p 1 (2 - T.k) ≤
    F.sum b F.A.m (Tail56.Price.left b F.z T.k) (Tail56.Price.right b F.z T.k) at hv
  rw [hc,hd,hp] at hv
  have h₁ := mul_le_mul_of_nonneg_left hv F.B.dp.le
  rw [← F.read b F.A.hm F.A.ml,← F.read b (F.A.hm.trans F.A.mp) F.A.pl,one_mul] at h₁
  exact hu.not_ge h₁

end Frame

end
end SPR.N9.Laurent

