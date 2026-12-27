import SPR.N9.Pane.Gain
import SPR.N9.Pane.Peak

/-!
# The second charge before and after the cubic mean
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

theorem strictCap {x y z : ℝ} {a b : ℕ} (h : Hi a x) (k : Lo b y)
    (hu : z < 1) (he : y*z < x) : z < val (cap a b) := by
  unfold cap
  split
  · rwa [vone]
  · rename_i hb
    have hp : 0 < b := Nat.pos_of_ne_zero fun e => hb (beq_iff_eq.mpr e)
    exact lt_of_lt_of_le ((lt_div_iff₀ ((val_pos hp).trans_le k.le)).mpr
      (by rwa [mul_comm])) (h.div k hp).le

def lhs (G : Geometry) := G.amp*(1-G.z*G.H)*G.l₀*G.J
def rhsCost (G : Geometry) := G.F*G.H*(1-G.b)

theorem rhsPos (G : Geometry) : 0 < rhsCost G := mul_pos (mul_pos G.Fp G.Hp) (sub_pos.mpr G.b1)

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem left : Lo r.left (lhs G) := by
  have he : G.z*G.H < 1 :=
    (mul_lt_of_lt_one_right G.zp (show G.H < 1 by linarith only [h.muH,h.μp])).trans
      (G.zb.trans G.b1)
  exact ((h.gain.mul ((h.Z.mul h.H).comp he.le)).mul h.lowL).mul h.j

theorem right : Hi r.right (rhsCost G) := h.FH.mul (h.b.comp G.b1.le)

theorem budget : G.t*G.δ < val r.budget := by
  have hu := (mul_lt_of_lt_one_right G.tpos G.δ1).trans (G.tj.trans G.J1)
  have a := (h.right.mul (h.peak.square.mul h.peak)).times 4
  have b := h.left.times 27
  norm_num only [Nat.cast_ofNat] at a b
  refine strictCap a b hu ?_
  rw [← pow_succ,← mul_assoc 4]
  exact h.scaled

theorem update {n : ℕ} (hk : Hi n G.k) : Hi (r.update n) G.k := by
  have hb := h.right.mul hk.square
  have hc := h.left.mul (h.t.mul h.d)
  have hp := mul_pos (rhsPos G) (sq_pos_of_pos G.kp)
  have hh : lhs G * (G.t*G.δ) / (rhsCost G*G.k^2) < G.P σ-G.k :=
    (div_lt_iff₀ hp).mpr (by rw [mul_comm (G.P σ-G.k)]; exact h.scaled_raw)
  exact hk.best ((h.peak.sub (hc.div hb hp) (by linarith only [G.kp,hh])).to G.kp.le
    (by linarith only [hh]))

theorem k : Hi r.k G.k :=
  h.update ((Hi.one.to G.kp.le G.kl.le).best (h.peak.to G.kp.le h.kP.le))

end Fits
end
end SPR.N9.Pane
