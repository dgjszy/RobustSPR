import SPR.N9.Laurent.Functions
import SPR.N9.Laurent.Secants
import SPR.N9.Laurent.Height

/-!
# Transporting the divided quadratic and all four ratios together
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


open Tail56 (shift)
open Five (frac)

theorem mainGood (b : Bool) (hc : 0 < (F.meter b).c) :
    (F.meter b).Good F.main := by
  let T := F.meter b
  have ha := T.linear hc F.bp.le F.bu.le F.A.ux.le
  have hd := T.linear hc F.A.rpos.le (F.A.ra.trans F.A.av).le F.A.vx.le
  have he := T.linear hc F.A.spos.le F.A.sv.le F.A.vx.le
  unfold main
  simp_rw [sq]
  exact T.product hc (T.product hc (T.product hc ha ha) hd) he

theorem good (hc : 0 < (F.meter F.fast).c) : (F.meter F.fast).Good (F.G F.fast) := by
  let T := F.meter F.fast
  have hr := T.linear hc F.I.rp.le F.rs.le F.A.τx.le
  have hd : T.Good (fun t => F.L t / t / shift F.fast t) := by
    change (F.meter F.fast).Good _
    cases h : F.fast
    · rw [h] at hc
      simp only [shift,Bool.false_eq_true,if_false,div_one]
      exact steady (F.meter false) rfl hc F.qnn F.pos F.upper
    · rw [h] at hc
      simp only [shift,if_true]
      have he : (fun t => F.L t / t / t) = rapidDiv F.M F.q := by
        funext t
        simp only [L,rapidDiv,div_eq_mul_inv,sq,mul_inv_rev,mul_assoc]
      rw [he]
      exact Laurent.quick (F.meter true) rfl hc F.qnn F.pos (F.quick (F.fast_iff.mp h)).2.2
  unfold G
  simp_rw [sq]
  exact T.product hc (T.product hc hd (T.product hc hr hr)) (F.mainGood _ hc)

end Frame

end
end SPR.N9.Laurent

