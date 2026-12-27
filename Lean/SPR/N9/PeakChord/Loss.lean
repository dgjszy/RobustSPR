import SPR.N9.PeakChord.Product
import SPR.N9.ThirdFloor.Slope

/-!
# Intercept loss at the actual extremizer on both axes
-/

noncomputable section
namespace SPR.N9.PeakChord
open Pencil Split Secant Chord9
open Pencil.Middle (inverseMax inv_pos)

variable {M : Face} (p : Peak M)

def g := rate p.x ((low M).A p.x)
def j := rate p.x ((low M).B p.x)

theorem raw :
    1 - g p * j p * p.x * y M < inverseMax M := by
  have ht := p.gap.le.trans (small M _).le
  have hy : 0 < y M := pp M _
  have hy' : y M ≤ 1 := (small M _).le
  have hu := (left_good M).right
  have hv := (right_good M).right
  unfold Chord9.first at hu
  unfold Chord9.second at hv
  rw [rate_eq hy] at hu hv
  have hu' := concave p.xp p.gap (Low.prod p.xp ht (low M).ci)
    (Low.prod hy hy' (low M).ci) (low M).rc (low M).cs
  have hv' := concave p.xp p.gap (Low.prod p.xp ht (low M).hi)
    (Low.prod hy hy' (low M).hi) (low M).RH (low M).HP
  have he : (low M).full p.x = inverseMax M * highPair M p.x := by
    rw [p.hit]
    exact reading M _
  have hd : inverseMax M * highPair M (y M) < (low M).full (y M) := by
    rw [y,reading]
    exact mul_lt_mul_of_pos_right (Descent.drop M) (high_pos M _)
  exact (at_peak p.xp p.gap hu hv hu' hv').trans (strict p.xp p.gap (inv_pos M) p.cap he hd)

theorem jp : 0 < j p :=
  (pair_good p.xp (true_pos M) (low M).RH (low M).HP
    (Low.prod p.xp (p.gap.le.trans (small M _).le) (low M).pi)).pos

theorem below : g p < 1 :=
  lt_trans (rate_small p.xp (low M).rc
    (Low.prod p.xp (p.gap.le.trans (small M _).le) (low M).ci)
    (Low.prod p.xp (p.gap.le.trans (small M _).le) (low M).si)) (low M).si

theorem deficit :
    (1 - inverseMax M) * (k M / i M) < j p := by
  have hu := mul_lt_of_lt_one_left (jp p) (below p)
  have hk := div_pos (RiseData.kp M) (ip M)
  have hy : 0 < y M := pp M _
  have ht : y M < 1 := small M _
  have hv := (mul_lt_of_lt_one_right (jp p) ht)
  have hw := mul_lt_mul_of_pos_right (ThirdFloor.before_pos p) (mul_pos (jp p) hy)
  change k M / i M * p.x * (j p * y M) < 1 * (j p * y M) at hw
  linarith only [hv,hw,mul_lt_mul_of_pos_right (raw p) hk,
    mul_lt_mul_of_pos_right hu (mul_pos (mul_pos p.xp hy) hk)]

end SPR.N9.PeakChord
end
