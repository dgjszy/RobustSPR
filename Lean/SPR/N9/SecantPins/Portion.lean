import SPR.N9.SecantPins.Height

/-!
# Normalized ratio of the true width term to the four-contact square
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def part (t : ℝ) := C.Xw.eval t * (E C).eval t
def portion (t : ℝ) := part C t / big C t

theorem wn (t : ℝ) : (E C).eval t = (C.F true).eval t - (C.F false).eval t := by
  rw [Ew,Layout.W,Shift.Data.W,eval_sub]
  simp only [F,taylor_eval]

theorem residual (t : ℝ) :
    big C t = (C.sheet false false).eval t + part C t := by
  rw [big,actual,actual,part,wn]
  ring

theorem high_pos {t : ℝ} (ht : t ∈ Icc C.u C.v) : 0 < C.Xw.eval t := by
  rw [C.high]
  have hr := C.ra.trans ((au C).trans_le ht.1)
  have hs := C.su.trans_le ht.1
  have hh := ht.2.trans_lt (vh C)
  have hl := ht.2.trans_lt ((vq C).trans C.ql)
  exact mul_pos C.hp (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs)) (sub_neg.mpr hh)) (sub_neg.mpr hl))

theorem part_pos {t : ℝ} (ht : t ∈ Icc C.u C.v) : 0 < part C t :=
  mul_pos (high_pos C ht) (Wpos ht)

theorem comparison {t : ℝ} (ht : t ∈ Icc C.u C.v) : part C t ≤ big C t := by
  rw [residual]
  exact le_add_of_nonneg_left (((source C).ray false).2 t (C.zero_u.trans_le ht.1).le)

theorem big_pos {t : ℝ} (ht : t ∈ Icc C.u C.v) : 0 < big C t :=
  (part_pos C ht).trans_le (comparison C ht)

theorem bounded {t : ℝ} (ht : t ∈ Icc C.u C.v) : portion C t ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (part_pos C ht) (big_pos C ht),(div_le_one (big_pos C ht)).mpr (comparison C ht)⟩

theorem full : portion C C.v = 1 := by
  have he : big C C.v = part C C.v := by rw [big,C.up_four.1,part,Ew]
  exact (div_eq_one_iff_eq (big_pos C (right_mem_Icc.mpr C.uv.le)).ne').mpr he.symm

theorem at_K :
    (1-portion C C.K) * (C.F true).eval C.K = (C.F false).eval C.K := by
  have ht : C.K ∈ Icc C.u C.v := ⟨(uK C).le,C.Kv.le⟩
  have he : big C C.K = C.Xw.eval C.K * (C.F true).eval C.K := by
    rw [big,actual,C.Hplus]
    ring
  have hp := (big_pos C ht).ne'
  have hx := (high_pos C ht).ne'
  rw [he] at hp
  have hf := (mul_ne_zero_iff.mp hp).2
  rw [portion,part,wn,he]
  field_simp
  ring

end
end SPR.N9.SecantPins
