import SPR.N9.Bend.Budget
import SPR.N9.Bend.Cubic

/-!
# The actual descending chord with no motion of the roots
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


def Y (t : ℝ) : ℝ := (L.A - L.a) / (t - L.a)

theorem aη : L.a < L.η := L.aρ.trans L.ρη
theorem ac : L.a < L.c := L.ab.trans L.bc
theorem aξ : L.a < L.ξ := L.ac.trans (L.cu.trans L.uξ)
theorem ξA : L.ξ < L.A := L.ξπ.trans (L.πi.trans L.iA)
theorem aA : L.a < L.A := L.aξ.trans L.ξA
theorem Ad : L.A < L.d := L.Av.trans L.vd
theorem af : L.a < L.f := L.ab.trans L.bf
theorem ag : L.a < L.g := L.af.trans L.fg
theorem gZ : L.g < L.Z :=
  (L.gj.trans (L.jl.trans L.lz)).trans_le (le_max_left _ _)
theorem hZ : L.h < L.Z :=
  (L.hj.trans (L.jl.trans L.lz)).trans_le (le_max_left _ _)
theorem cf : L.c < L.f := (L.cu.trans (L.uξ.trans (L.ξA.trans L.Ad))).trans L.df
theorem ξf : L.ξ < L.f := L.ξπ.trans L.πf
theorem Bg : L.B < L.g := L.Bk.trans L.kg

theorem unit : L.Y L.A = 1 := div_self (sub_pos.mpr L.aA).ne'

theorem descending {s t : ℝ} (hs : L.a < s) (ht : s < t) : L.Y t < L.Y s :=
  div_lt_div_of_pos_left (sub_pos.mpr L.aA) (sub_pos.mpr hs) (sub_lt_sub_right ht _)

def cut : Cut where
  Z := L.Y L.Z
  H := L.Y L.h
  G := L.Y L.g
  B := L.Y L.B
  F := L.Y L.f
  D := L.Y L.d
  X := L.Y L.ξ
  C := L.Y L.c
  E := L.Y L.η
  ZH := L.descending (L.ag.trans L.gh) L.hZ
  HG := L.descending L.ag L.gh
  GB := L.descending (L.af.trans L.fB) L.Bg
  BF := L.descending L.af L.fB
  FD := L.descending (L.aA.trans L.Ad) L.df
  D1 := (L.descending L.aA L.Ad).trans_eq L.unit
  X1 := L.unit.symm.trans_lt (L.descending L.aξ L.ξA)
  XC := L.descending L.ac (L.cu.trans L.uξ)
  CE := L.descending L.aη (L.ηb.trans L.bc)

theorem project {t : ℝ} (ht : L.a < t) (hf : L.f ≠ t) (hg : L.g ≠ t) :
    L.cut.atRoot (L.Y t) = L.rate t - L.rate L.a := by
  have he (s : ℝ) (hs : L.a < s) (h : s ≠ t) :
      Real.log (L.Y s - L.Y t) = Real.log (-(L.Y t)) + (Real.log (s - t) - Real.log (s - L.a)) := by
    have hp := sub_pos.mpr hs
    have hq := sub_pos.mpr ht
    have hn : 0 < L.Y t := div_pos (sub_pos.mpr L.aA) hq
    have hu : L.Y s - L.Y t = -(L.Y t) * ((s - t) / (s - L.a)) := by
      unfold Y
      field_simp
      ring
    rw [hu,Real.log_mul (neg_ne_zero.mpr hn.ne')
      (div_ne_zero (sub_ne_zero.mpr h) hp.ne'),Real.log_div (sub_ne_zero.mpr h) hp.ne']
  change Real.log (L.Y L.g - L.Y t) - Real.log (L.Y L.f - L.Y t) = _
  rw [he L.g L.ag hg,he L.f L.af hf]
  simp only [rate,step,changeLog]
  ring

end Fan

end
end SPR.N9.Bend

