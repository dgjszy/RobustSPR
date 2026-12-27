import SPR.N9.Quartet.Outside

/-!
# An exact four-root product on the real line
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

structure Roots {L : Frame} {I : Plot L} (P : Bridge I) where
  f : ℝ
  g : ℝ
  a : ℝ
  b : ℝ
  fp : 0 < f
  ft : f < L.τ
  tg : L.τ < g
  gb : g < I.β
  ja : L.j < a
  al : a < L.l
  lb : L.l < b
  bz : b < L.z
  oa : I.Ω ≤ a
  bZ : b ≤ I.Z
  kp : 0 < P.k
  eq : ∀ t, P.R t = P.k * ((t - f) * (t - g) * (t - a) * (t - b))

theorem Bridge.roots {L : Frame} {I : Plot L} (P : Bridge I) : Nonempty (Roots P) := by
  obtain ⟨f,fp,ft,hf⟩ := P.form.down L.τp P.at_zero P.at_start
  obtain ⟨g,tg,gc,hg⟩ := P.form.root L.τc P.at_start P.at_c
  obtain ⟨a,ja,al,ha⟩ := P.form.down L.jl P.at_j P.at_l
  obtain ⟨b,lb,bz,hb⟩ := P.form.root L.lz P.at_l P.at_z
  have ga := gc.trans (L.cv.trans (L.vj.trans ja))
  have ab := al.trans lb
  have eq := factor₄ P.form hf hg ha hb (ft.trans tg) ga ab
  refine ⟨⟨f,g,a,b,fp,ft,tg,P.at_early tg gc hg,ja,al,lb,bz,
    (P.at_late ja (al.trans L.lz) ha).1,(P.at_late (L.jl.trans lb) bz hb).2,?_,eq⟩⟩
  have h := P.at_z
  rw [eq] at h
  have gz := ga.trans (ab.trans bz)
  exact pos_of_mul_pos_left h (mul_pos (mul_pos (mul_pos
    (sub_pos.mpr ((ft.trans tg).trans gz)) (sub_pos.mpr gz))
    (sub_pos.mpr (ab.trans bz))) (sub_pos.mpr bz)).le
end
end SPR.N9.Quartet

