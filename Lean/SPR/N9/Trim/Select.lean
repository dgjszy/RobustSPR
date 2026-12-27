import SPR.N9.Trim.Choose
import SPR.N9.Splice.Rare

/-!
# Select a full-degree limit whenever the two adjacent pins persist
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

open Splice

theorem select (R : Realization K b d) (hp : d.chart = .positive)
    (hw : ∀ j, K.lower j < K.upper j) (h : Cut K x)
    (hc : 0 < c) (hl : c < start R.ref)
    (hf : ¬ (box h.thin hc.le zero_le_one).HasSPR)
    (hx : ¬ Bad (family R.ref hw) x) :
    ∃ (J : Box 9) (f : ℝ[X]) (u : Run J f),
      (∀ j, J.lower j < J.upper j) ∧ (Pins u → u.weak.natDegree = 9) := by
  have hlt : c < start (h.ref R.ref) := hl.trans_eq (h.same R.ref).symm
  obtain ⟨r,hr,hu,hf,⟨D⟩⟩ := first_loss h.thin hc.le (h.ref R.ref) hlt hf
  have H := Reference.of_certificate (by decide)
    (stable (h.ref R.ref) hc.le hr.le hu hlt) hf D
  obtain ⟨p,⟨S⟩⟩ := (same_box_iff H.stable H.ne H.degree H.weak).mp hf
  have ht := orientation (h.ref R.ref) (R.positive_zero (by rw [hp]; rfl)) hc
    (fun _ ha ↦ trap (h.ref R.ref).stable hc.le hr.le hu ha) S
  obtain ⟨u,_⟩ := Run.select S ht
  refine ⟨_,_,u,translated hc.le hr h.wide,?_⟩
  intro hm
  apply u.weak_degree.antisymm
  by_contra hn
  exact hx ⟨_,_,u,_,(h.stage R.ref hc.le hr).fits u hw,hm,by omega⟩

end
end SPR.N9.Trim
