import SPR.N9.FreeTable.Inverse

/-!
# Lift each comparison off its five nonnegative coordinates
-/

noncomputable section
namespace SPR.N9.FreeTable
open SPR.N8 Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open Panels (vec)

variable {s : Tier} {p : Page} {C b m o a : ℝ}

private theorem coord1 {y : ℝ} (h : y / (1 + y) = b) :
    (unit 1).pointAt (vec C y m o a) = vec C b m o a := by
  funext i
  rcases i with _|_|_|_|_|i <;>
    simp [unit,Change.pointAt,value,vec,h]

private theorem coord2 {y : ℝ} (h : y / (1 + y) = m) :
    (unit 2).pointAt (vec C b y o a) = vec C b m o a := by
  funext i
  rcases i with _|_|_|_|_|i <;>
    simp [unit,Change.pointAt,value,vec,h]

private theorem coord3 {y : ℝ} (h : y / (1 + y) = o) :
    (unit 3).pointAt (vec C b m y a) = vec C b m o a := by
  funext i
  rcases i with _|_|_|_|_|i <;>
    simp [unit,Change.pointAt,value,vec,h]

private theorem coord4 {y : ℝ} (h : y / (p.cap * (1 + y)) = a) :
    p.tail.pointAt (vec C b m o y) = vec C b m o a := by
  funext i
  rcases i with _|_|_|_|_|i <;>
    simp [Page.tail,Change.pointAt,value,vec,h]

theorem Checked.sound (h : Checked s p) (hd : InRange p C a)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (hm : m ∈ Set.Ico (0:ℝ) 1)
    (ho : o ∈ Set.Ico (0:ℝ) 1) :
    Sound (formula p.zone (s.real m) C b m o a) := by
  obtain ⟨r,hr,he⟩ := hd.distance
  obtain ⟨u,hu,h₁⟩ := invert_unit hb.1 hb.2
  obtain ⟨v,hv,h₂⟩ := invert_unit hm.1 hm.2
  obtain ⟨w,hw,h₃⟩ := invert_unit ho.1 ho.2
  obtain ⟨t,ht,h₄⟩ := invert hd.ap hd.cp hd.top
  have h₀ := h.good _ (Panels.nonneg hr hu hv hw ht)
  have hh := p.distance.spec (he u v w t).1 _ h₀
  rw [(he u v w t).2] at hh
  have h5 := (unit 1).spec (x := vec C u v w t)
    (by change 0 < ((1:ℕ):ℝ) + u; positivity) _ hh
  rw [coord1 h₁] at h5
  have h6 := (unit 2).spec (x := vec C b v w t)
    (by change 0 < ((1:ℕ):ℝ) + v; positivity) _ h5
  rw [coord2 h₂] at h6
  have h7 := (unit 3).spec (x := vec C b m w t)
    (by change 0 < ((1:ℕ):ℝ) + w; positivity) _ h6
  rw [coord3 h₃] at h7
  have h8 := p.tail.spec (x := vec C b m o t)
    (by change 0 < (p.cap:ℝ) * (((1:ℕ):ℝ) + t); exact mul_pos hd.cp (by positivity)) _ h7
  rw [coord4 h₄] at h8
  exact source_sound p s C b m o a h8


end SPR.N9.FreeTable
end
