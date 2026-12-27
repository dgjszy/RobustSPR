import SPR.N8.Stack.Screen
import SPR.N8.Stack.Leaf
import SPR.N8.Horizontal.Points

/-!
# The four exact coordinate bounds and the first two tests
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test (h1 h2 l1 l2)

def coordinates (F : Scale) : ℕ → ℝ
  | 0 => F.a
  | 1 => F.k
  | 2 => F.s
  | _ => F.d

structure Inside (F : Scale) (b : Cell) : Prop where
  hf : Screen F
  mem : In (coordinates F) b
  pos : ∀ i, i < 4 → 0 < (b i).d

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem al : Lo (b 0).lo F.a := (h.mem 0).1
theorem ah : Hi (b 0).hi F.a := (h.mem 0).2
theorem kl : Lo (b 1).lo F.k := (h.mem 1).1
theorem kh : Hi (b 1).hi F.k := (h.mem 1).2
theorem sl : Lo (b 2).lo F.s := (h.mem 2).1
theorem sh : Hi (b 2).hi F.s := (h.mem 2).2
theorem dl : Lo (b 3).lo F.d := (h.mem 3).1
theorem dh : Hi (b 3).hi F.d := (h.mem 3).2

theorem lowV : Lo (vl b) F.V := (l1.div h.ah F.ap).sub h1 (sub_pos.mp F.vp).le
theorem highV : Hi (vh b) F.V := (h1.div h.al F.ap).sub l1 (sub_pos.mp F.vp).le
theorem lowR : Lo (rl b) F.R := (h.kl.pow 2).mul h.lowV
theorem highR : Hi (rh b) F.R := (h.kh.pow 2).mul h.highV
theorem lowQ : Lo (ql b) F.q := h.sl.mul h.lowR
theorem highQ : Hi (qh b) F.q := h.sh.mul h.highR
theorem lowB : Lo (bl b) F.b :=
  l1.sub (h1.div (l1.add h.lowQ) (add_pos one_pos F.qp)) (sub_pos.mp F.bp).le

theorem highB : Hi (bh b) F.b :=
  (((h1.sub (l1.div (h1.add h.highQ) (add_pos one_pos F.qp)) (sub_pos.mp F.bp).le).best
    (h.ah.weaken F.bp.le h.hf.ba.le)).best
    ((h1.sub h.al F.at'.le).weaken F.bp.le h.hf.ab)).best
    ((h1.div l2 two_pos).weaken F.bp.le h.hf.second)

theorem start : ((b 0).hi + 2 * bh b).valid (1 / 2) = false :=
  (h.ah.add (h2.mul h.highB)).reject (l1.div h2 two_pos) h.hf.start

theorem order : (b 0).hi.valid (bl b) = false := h.ah.reject h.lowB h.hf.ba

end Inside

end Test

end
end SPR.N8.Stack
