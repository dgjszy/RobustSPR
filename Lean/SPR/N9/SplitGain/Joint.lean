import SPR.N9.SplitGain.FirstCut
import SPR.N9.PolePair.Four

/-!
# A single four-jet problem on the original Q sheet
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

open PolePair

abbrev Five := Fin 5 → Atom L.u L.k L.h

def group (S : L.Five) (t : ℝ) := L.lowPair t + ∑ i, (S i).f t
def rawQ (t : ℝ) :=
  -M L.ξ L.A t * L.Z t + L.κ / L.θ * M L.α L.i t * L.R t
def bottom (t : ℝ) :=
  L.θ * (L.h - t) * (L.k - t) * (L.j - t) * (L.z - t) * (L.N - t) * (L.W₄ - t)

theorem joined :
    ∃ S : L.Five, Cut L.u L.v L.r L.s L.k L.rawQ (L.group S)
      (L.P₁ - L.P₂ + ∑ i, (S i).m) (L.lowNext + ∑ i, (S i).next L.v) := by
  obtain ⟨T,hT⟩ := L.first_cut
  obtain ⟨U,hU⟩ := PolePair.four L.r L.s L.αu L.iv L.uv L.vk L.kh L.hj L.jl L.lz
    L.hN L.Nn L.nW₄ (div_pos L.κp L.θp)
  let V : L.Five := Fin.cons T U
  have add (g : Atom L.u L.k L.h → ℝ) : ∑ i, g (V i) = g T + ∑ i, g (U i) := by
    rw [Fin.sum_univ_succ]
    simp [V]
  refine ⟨V,(hT.plus hU).change (fun _ _ _ _ ↦ rfl) ?_ ?_ ?_⟩
  · intro t _ _ _
    dsimp only
    rw [group,add (fun x ↦ x.f t),add_assoc]
  · rw [add (fun x ↦ x.m),add_assoc]
  rw [add (fun x ↦ x.next L.v),add_assoc]

theorem bottom_pos {t : ℝ} (ht : t < L.k) : 0 < L.bottom t := by
  have h₁ := ht.trans L.kh
  have h₂ := h₁.trans L.hj
  have h₃ := h₂.trans L.jz
  have h₄ := h₁.trans L.hN
  have h₅ := h₄.trans (L.Nn.trans L.nW₄)
  have h₀ := L.θp
  rw [bottom]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h₀ (sub_pos.mpr h₁))
    (sub_pos.mpr ht)) (sub_pos.mpr h₂)) (sub_pos.mpr h₃))
    (sub_pos.mpr h₄)) (sub_pos.mpr h₅)

theorem raw_identity {t : ℝ} (ht : t < L.k) (hr : L.r ≠ t) (hs : L.s ≠ t) :
    L.bottom t * (t - L.r) * (t - L.s) * L.rawQ t = L.Q.eval t := by
  have h₁ := sub_pos.mpr (ht.trans L.kh)
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr ((ht.trans L.kh).trans L.hj)
  have h₄ := sub_pos.mpr ((ht.trans L.kh).trans (L.hj.trans L.jz))
  have h₅ := sub_pos.mpr ((ht.trans L.kh).trans L.hN)
  have h₆ := sub_pos.mpr ((ht.trans L.kh).trans (L.hN.trans (L.Nn.trans L.nW₄)))
  have h₇ := sub_ne_zero.mpr hr.symm
  have h₈ := sub_ne_zero.mpr hs.symm
  have h₉ := L.θp
  rw [Q,L.sheet,L.weakX,L.weakC,L.readF,L.readH₁,← neg_sub L.z,rawQ,bottom,M,M,Z,fraction,ψ,R]
  simp only [mul_add,mul_neg,neg_mul]
  rw [add_comm]
  congr 1 <;> field_simp

end Frame

end
end SPR.N9.SplitGain

