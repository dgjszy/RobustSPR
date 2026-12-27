import SPR.N9.Transport.Orientation

/-!
# Normalized translated witnesses with actual finite positions
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- A sample remains a genuinely independent box. The reference has
unit norm in the physical coefficient space. -/
structure Sample (K : Box 9) where
  c : ℝ
  hc : 0 < c
  r : ℝ
  hr : 0 < r
  cap : r ≤ 1
  f : RowSpace 9
  unit : ‖f‖ = 1
  d : Pattern
  pos : d.chart = .positive
  J : Box 9
  ends : ∀ e u, edge J e u = axisEnd K c r e u
  R : Realization J (numeratorPoly f) d

namespace Sample

variable (s : Sample K)

abbrev weak := numeratorPoly s.f
abbrev t := s.R.t

theorem live (i : Fin 10) : s.d.chart.live i := live_pos s.pos i

theorem tp (i : Fin 10) : 0 < s.t i := s.R.pos (s.live i)

theorem mono : StrictMono s.t := fun i j hij ↦ s.R.order (s.live i) (s.live j) hij

theorem exists_at (R : Realization K b d) (hp : d.chart = .positive)
    {c : ℝ} (hc : 0 < c) (hl : c < start R.ref) :
    ∃ s : Sample K, s.c = c := by
  obtain ⟨r,hr,hu,hf,⟨D⟩⟩ := first_loss K hc.le R.ref hl (fails R hp hc hl)
  have H := Reference.of_certificate (by decide) (stable R.ref hc.le hr.le hu hl) hf D
  obtain ⟨p,⟨S⟩⟩ := (same_box_iff H.stable H.ne H.degree H.weak).mp hf
  have ht := orientation R.ref (R.positive_zero (by rw [hp]; rfl)) hc
    (fun _ ha ↦ trap R.ref.stable hc.le hr.le hu ha) S
  exact ⟨⟨c,hc,r,hr,hu,D.weak,D.weak_norm,p,ht,_,physical R.ref.stable hc.le hr.le,S⟩,rfl⟩

theorem last_before :
    s.t 9 < root s.R.ref.stable true (choice true (s.d.cell 9)) 3 := by
  apply s.R.before (s.live 9)
  have hi := (s.R.bounds 9).2
  rw [Pattern.source,s.pos,if_neg (by decide : ¬ Chart.positive.up (9 : Fin 10).val)]
  rw [s.pos] at hi
  change s.d.cell 9 ≤ 5+3 at hi
  change s.d.cell 9 - 1 < 8
  omega

/-- The selected odd fourth root after shifting is an old odd root
after undoing the translation. Thus the old last lower odd root bounds all rows. -/
theorem bounded (h : Reference K b) (i : Fin 10) :
    s.t i + s.c < root h.stable true false 3 := by
  let v := choice true (s.d.cell 9)
  let u := root s.R.ref.stable true v 3
  have hh := root_eval s.R.ref.stable true v 3
  rw [s.ends,odd_full,taylor_eval,root_value h.stable] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left (edge_lead h.stable _ _).ne'
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hz
  have he : u+s.c = root h.stable true v j := sub_eq_zero.mp hj
  have ht : s.t i < u := (s.mono.monotone (Fin.le_last i)).trans_lt s.last_before
  refine (add_lt_add_left ht s.c).trans_le ?_
  rw [he]
  refine ((root_order h.stable true v).monotone (Fin.le_last j)).trans ?_
  cases v
  · exact le_rfl
  exact (band_order h.stable h true 3).le

end Sample

end
end SPR.N9.Limit

