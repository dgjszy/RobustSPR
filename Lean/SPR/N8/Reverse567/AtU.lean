import SPR.N8.Reverse567.Secants

/-!
# Strict terminal comparison when U(u) ≤ 1
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def lead (B : Frame) (t : ℝ) := (t-B.α)*B.U t/(t-B.u)
def adjust (B : Frame) (t : ℝ) := (t-B.ρ)*(t-B.π)/((t-B.α)*(t-B.A))

theorem factor {t : ℝ} (h : B.A < t) :
    B.full B.u t = B.lead t * B.adjust t := by
  have hα := sub_pos.mpr (B.αi.trans (B.iA.trans h))
  unfold full lead adjust U
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem correction {t : ℝ} (h : B.A < t) :
    B.adjust t = 1 + (B.A - B.π - (B.ρ - B.α)) / (t - B.A) +
      (B.ρ - B.α) * (B.π - B.α) / ((t - B.α) * (t - B.A)) := by
  have ha := sub_pos.mpr h
  have hα := sub_pos.mpr (B.αi.trans (B.iA.trans h))
  unfold adjust
  field_simp
  ring

theorem adjustMono (hd : B.ρ - B.α < B.A - B.π) :
    1 < B.adjust B.q ∧ B.adjust B.q < B.adjust B.p := by
  have ha := sub_pos.mpr B.Ap'
  have hα := sub_pos.mpr (B.αi.trans (B.iA.trans B.Ap'))
  have h₁ := sub_pos.mpr hd
  have h₂ := sub_pos.mpr B.αρ
  have h₃ := sub_pos.mpr (B.αρ.trans B.ρπ)
  have hq := sub_pos.mpr (B.Ap'.trans B.pq)
  have hq' := sub_pos.mpr (B.αi.trans (B.iA.trans (B.Ap'.trans B.pq)))
  rw [correction (B.Ap'.trans B.pq),correction B.Ap']
  constructor
  · exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (by positivity)) (by positivity)
  · gcongr <;> exact B.pq

def extra (B : Frame) (t : ℝ) :=
  (1 + (B.c - B.α) / (t - B.c)) *
    (1 - B.U B.u + (B.ξ - B.r) * (B.s - B.ξ) / ((B.u - B.ξ) * (t - B.ξ)))

theorem leadEq {t : ℝ} (ht : B.u < t) :
    B.lead t = (B.u - B.α) * B.U B.u * (1 / (t - B.u)) + B.U B.u + B.extra t := by
  have hd := sub_pos.mpr (B.cs.trans (B.su.trans ht))
  have he := sub_pos.mpr ht
  let x := (1-B.U B.u+(B.ξ-B.r)*(B.s-B.ξ)/((B.u-B.ξ)*(t-B.ξ)))
  have hc : B.U t = B.U B.u + (t-B.u)/(t-B.c)*x := by
    linarith only [divU ht]
  unfold lead extra
  rw [hc]
  unfold x
  generalize (1-B.U B.u+(B.ξ-B.r)*(B.s-B.ξ)/((B.u-B.ξ)*(t-B.ξ))) = y
  field_simp
  ring

theorem leadSlope (hu : B.U B.u ≤ 1) :
    (B.u - B.α) * B.U B.u * B.diff B.u < B.lead B.p - B.lead B.q := by
  have hc := sub_pos.mpr (B.αa.trans B.ac)
  have ht := sub_pos.mpr (B.cs.trans (B.su.trans B.up'))
  have ht' := sub_pos.mpr (B.cs.trans (B.su.trans (B.up'.trans B.pq)))
  have hξ := sub_pos.mpr B.ξu
  have h₁ := sub_pos.mpr (B.ra.trans B.aξ)
  have h₂ := sub_pos.mpr B.ξs
  have h₃ := sub_pos.mpr (B.ξu.trans B.up')
  have h₄ := sub_pos.mpr (B.ξu.trans (B.up'.trans B.pq))
  have hp := sub_nonneg.mpr hu
  have he : B.extra B.q < B.extra B.p := by
    unfold extra
    gcongr <;> exact B.pq
  rw [leadEq B.up',leadEq (B.up'.trans B.pq),diff]
  linarith only [he]

include H

theorem Data.atU (hu : B.U B.u ≤ 1) : B.Steep B.u := by
  have hd : B.ρ-B.α < B.A-B.π := by linarith only [H.first,B.iA]
  obtain ⟨hq,hpq⟩ := adjustMono hd
  have hr := leadSlope hu
  have hp := mul_pos (mul_pos (sub_pos.mpr B.αu) (Upos B.su)) (dpos B.up')
  have hl := div_pos (mul_pos (sub_pos.mpr (B.αu.trans B.up'))
    (Upos (B.su.trans B.up'))) (sub_pos.mpr B.up')
  apply steepOf (.inl ⟨rfl,hu⟩) H.uPrice.le
  rw [factor B.Ap',factor (B.Ap'.trans B.pq)]
  change 0 < B.lead B.p at hl
  linarith only [hr,mul_lt_mul_of_pos_left hpq hl,
    mul_pos (hp.trans hr) (sub_pos.mpr hq)]

end Frame

end
end SPR.N8.Reverse567
