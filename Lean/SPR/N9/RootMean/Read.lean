import SPR.N9.RootMean.Pair
import SPR.N9.ThirdCost.Physical
import SPR.N9.TwoPoles.Cap

/-!
# Reading the same normalized lower spectrum at both weak roots

At a weak root the even part vanishes. The remaining odd part gives the
square of a radius times the fourth power of a geometric mean.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open SPR.N8 RootMean Twelve
variable (C : Chart)

def mean4 (t : ℝ) := RootMean.four (C.h - t) (C.γ - t) (C.l - t) (C.δ - t)

def earlyWeight (t : ℝ) := t * (C.c - t) * (C.η - t) / (t - C.τ)^2

def span (t : ℝ) := (C.x - t) * (C.y - t)

theorem span_pos {t : ℝ} (ht : t < C.d) : 0 < C.span t :=
  mul_pos (sub_pos.mpr (ht.trans C.dx)) (sub_pos.mpr ((ht.trans C.dx).trans C.xy))

theorem late_order {t : ℝ} (ht : t < C.d) :
    t < C.h ∧ t < C.γ ∧ t < C.l ∧ t < C.δ := by
  have hg := ht.trans (C.dx.trans (C.xβ.trans (C.βk.trans C.kγ)))
  have hd := hg.trans (C.γj.trans C.jδ)
  exact ⟨ht.trans C.dh, hg, hd.trans (C.δp.trans C.pl), hd⟩

theorem fourth_power {t : ℝ} (ht : t < C.d) :
    (C.mean4 t ^ 2) ^ 2 = (C.h - t) * (C.γ - t) * ((C.l - t) * (C.δ - t)) := by
  obtain ⟨hh,hg,hl,hd⟩ := C.late_order ht
  exact RootMean.power (sub_pos.mpr hh).le (sub_pos.mpr hg).le 
    (sub_pos.mpr hl).le (sub_pos.mpr hd).le

theorem mean_pos {t : ℝ} (ht : t < C.d) : 0 < C.mean4 t := by
  obtain ⟨hh,hg,hl,hd⟩ := C.late_order ht
  exact Real.sqrt_pos.mpr (mul_pos
    (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hh) (sub_pos.mpr hg)))
    (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hd))))

theorem weak_order : C.r < C.s := C.rc.trans (C.cw.trans C.ws)

theorem mean_shift : C.mean4 C.s + (C.s - C.r) ≤ C.mean4 C.r := by
  obtain ⟨hh,hg,hl,hd⟩ := C.late_order C.sd
  exact RootMean.translate C.weak_order.le hh.le hg.le hl.le hd.le

set_option maxRecDepth 2500 in
theorem read_mean (hs : C.row = 6) (L : Twin.Pair)
    {N : Twin.Pair} (hn : C.Fact N) {t : ℝ} (ht : C.τ < t) (hd : t < C.d)
    (hz : C.fiveLayout.X t = 0) :
    (C.capture hs L).shiftedLead * N.val t * C.span t ^ 2 =
      (C.capture hs L).cash t * C.earlyWeight t * (C.mean4 t ^ 2) ^ 2 := by
  have he := C.actual hn t
  rw [hz,zero_mul,zero_add] at he
  change ((t-C.x)*(t-C.y))^2*((t-C.τ)^2*N.val t) =
    t*((C.c-t)*(C.d-t)*(C.j-t))*(C.gain false*((C.η-t)*(C.β-t)*(C.ν-t))) at he
  rw [C.fourth_power hd]
  change C.gain true / C.gain false * N.val t * C.span t ^ 2 =
    C.gain true * ((C.d-t)/(C.h-t) * ((C.j-t)/(C.l-t)) *
      ((C.β-t)/(C.γ-t)) * ((C.ν-t)/(C.δ-t))) * C.earlyWeight t * _
  obtain ⟨hh,hg,hl,hδ⟩ := C.late_order hd
  have h₁ := sub_pos.mpr hh
  have h₂ := sub_pos.mpr hg
  have h₃ := sub_pos.mpr hl
  have h₄ := sub_pos.mpr hδ
  have h₅ := sub_pos.mpr ht
  have h₆ := C.gp false
  unfold earlyWeight span
  field_simp
  rw [show (t-C.x)*(t-C.y) = (C.x-t)*(C.y-t) by ring, mul_pow] at he
  convert congrArg (fun z => C.gain true * z) he using 1 <;>
    simp only [c,d,j,η,β,ν,x,y,τ] <;> ac_rfl

end
end SPR.N9.Pole44.Chart
