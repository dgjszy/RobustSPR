import SPR.N9.PinCone.Layout
import SPR.N9.PinCone.Newton

/-!
# Recovering a common upper envelope on both signs of the weak cubic

No division by a weak root difference is needed in the identity.
The quadratic is specified at c,d,j by the upper spectrum alone.
-/
namespace SPR.N9.FreePin.Layout
open Set Polynomial Shift PinCone Terminal.Frame
noncomputable section

variable (M : Layout)

def slots (t : ℝ) :=
  square M.four.t M.fourH.t t * square M.seven.t M.sevenH.t t

def baseQuad (A B C : ℝ) := quad (M.D.w 7) (M.D.w 5) A B C

def invoice (A B C t : ℝ) :=
  (M.D.Q true false).eval t - M.slots t * M.baseQuad A B C t

/-- This single envelope includes both true upper-axis roots of the weak
interval and is tangent at the two sites in cell four. -/
structure Envelope (A B C : ℝ) (r : ℝ → ℝ) : Prop where
  top : 0 < C
  strong : Strong 0 M.seven.t r
  read : ∀ t ∈ M.band, M.invoice A B C t =
    (M.D.P false).eval t * ((M.D.W false).eval t + M.slots t * r t / M.lo)

theorem root_mem {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) : M.D.w i ∈ M.band :=
  ⟨M.ok.wpos i hi (by omega),M.seven.left i hi hi'⟩

theorem weak_read (t : ℝ) :
    (M.D.P false).eval t =
      M.lo * ((t-M.D.w 7)*(t-M.D.w 5)*(t-M.D.w 3)) := by
  conv => lhs; rw [M.ok.lo_factor]
  simp only [eval_mul,eval_C,eval_sub,eval_X,lo]
  ring

theorem shift_low (t : ℝ) :
    (M.D.Q true false).eval t =
      (M.D.Q false false).eval t + (M.D.P false).eval t * (M.D.W false).eval t := by
  simp only [Data.Q,Data.W,eval_add,eval_sub,eval_mul]
  ring

variable {M} {J K : ℝ[X]}

theorem Crossing.envelope (hc : M.Crossing J K) : ∃ A B C r, M.Envelope A B C r := by
  obtain ⟨A,B,C',r,hp,hr,e⟩ := hc.same.controlled (M.root_mem (i := 7) (by decide) (by decide))
    (M.root_mem (i := 5) (by decide) (by decide)) (M.root_mem (i := 3) (by decide) (by decide))
    (M.ok.mono 6 7 (by decide) (by decide) (by decide))
  refine ⟨A,B,C',r,hp,hr,?_⟩
  intro t ht
  have eq := e t ht
  rw [ratio,div_eq_iff (regular M.order_pq ht.2).ne'] at eq
  rw [invoice,M.shift_low,hc.early.read,eq,M.weak_read,slots,baseQuad]
  have hn := M.toFrame.lop
  field_simp
  ring

namespace Envelope
variable {A B C : ℝ} {r : ℝ → ℝ} (h : M.Envelope A B C r)
include h

theorem at_root {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 7) (ho : i % 2 = 1) :
    M.invoice A B C (M.D.w i) = 0 := by
  rw [h.read _ (M.root_mem hi hi'),M.ok.weak false i hi (by omega) ho,zero_mul]

theorem bound {t : ℝ} (ht : t ∈ M.band) (hn : (M.D.P false).eval t ≠ 0)
    (hu : t ≠ M.four.t) (hv : t ≠ M.fourH.t) :
    (M.D.W false).eval t < M.invoice A B C t / (M.D.P false).eval t := by
  have hs : 0 < M.slots t := mul_pos
    (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)))
    (regular M.order_pq ht.2)
  rw [h.read _ ht,mul_div_cancel_left₀ _ hn]
  exact lt_add_of_pos_right _ (div_pos (mul_pos hs (h.strong.pos ht)) M.toFrame.lop)

end Envelope
end
end SPR.N9.FreePin.Layout
