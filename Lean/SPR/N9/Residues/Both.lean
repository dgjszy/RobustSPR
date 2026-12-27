import SPR.N9.Residues.Prepend
import SPR.N9.Residues.Slots

/-!
# Eliminate the seventeen unknown roots in both slope tests
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def denom := Polynomial.X * nodeProduct L.slots
def extended := Polynomial.X * ((Polynomial.X - Polynomial.C L.ρ) *
  ((Polynomial.X - Polynomial.C L.b) * nodeProduct L.slots))

theorem ab : L.a < L.b := L.aρ.trans (L.ρη.trans L.ηb)
theorem avoid {t : ℝ} (ht : 0 < t) (hb : t ≤ L.b) :
    ∀ i, t ≠ (Fin.cons 0 L.slots : Fin 15 → ℝ) i := by
  intro i
  induction i using Fin.cases with
  | zero => simpa using ht.ne'
  | succ i => simpa using (hb.trans_lt (L.slot_right i)).ne

theorem third_test :
    third L.a L.b (frac L.compare L.denom) < 0 := by
  have he := L.alternating.cons (t := 0) (fun i => L.bp.trans (L.slot_right i))
    (by norm_num; exact L.at_zero)
  have hf := he.third_neg L.degree L.ab (L.avoid L.ap L.ab.le) (L.avoid L.bp le_rfl)
  rwa [cons_product,map_zero,sub_zero] at hf

theorem front_test :
    deriv (frac L.compare L.extended) L.a < 0 := by
  have hb := L.alternating.cons (t := L.b) L.slot_right (by norm_num; exact L.at_b)
  have hr := hb.cons (t := L.ρ) (fun i =>
    (L.ρη.trans L.ηb).trans_le (hb.mono.monotone (Fin.zero_le i)))
    (by norm_num; exact L.at_ρ)
  have ht := hr.cons (t := 0) (fun i =>
    (L.ap.trans L.aρ).trans_le (hr.mono.monotone (Fin.zero_le i)))
    (by norm_num; exact L.at_zero)
  have hf := ht.decreasing L.degree (a := L.a)
  rw [cons_product,cons_product,cons_product,map_zero,sub_zero] at hf
  apply hf
  intro i
  induction i using Fin.cases with
  | zero => simpa using L.ap.ne'
  | succ i =>
    rw [Fin.cons_succ]
    exact (L.aρ.trans_le (hr.mono.monotone (Fin.zero_le i))).ne

end Row
end
end SPR.N9.Residues
