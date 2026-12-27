import SPR.N9.StaticEnd.Interlace

/-!
# The two root lists of each primitive witness

For the nine positive rows the first low root is exactly zero.
No regular positive witness is moved to this boundary.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial Shift SPR.General SPR.General.RadiusBound

variable {D : Data} {K : Box 9} {b : ℝ[X]} {d : Pattern}

def lowRoots (D : Data) : Fin 4 → ℝ :=
  fun i => if i.val = 0 then 0 else D.w (2 * i.val + 1)

def highRoots (D : Data) : Fin 4 → ℝ := fun i => D.w (2 * i.val + 2)

theorem interleave_nine (h : D.Valid) (hp : 0 < (D.P false).coeff 3) :
    Interleave (-(X * D.P false)) (-D.P true) (lowRoots D) (highRoots D) := by
  constructor
  · intro i
    simp only [eval_neg, eval_mul, eval_X, lowRoots]
    split
    · simp
    next hi =>
      rw [h.weak false _ (by omega) (by omega) (by simp), mul_zero, neg_zero]
  · intro i
    rw [eval_neg, highRoots, h.weak true _ (by omega) (by omega) (by simp), neg_zero]
  · rw [coeff_neg, coeff_neg, neg_mul_neg, show (4 : ℕ) = 3 + 1 by rfl, coeff_X_mul]
    exact mul_pos hp h.lead
  · intro i
    unfold lowRoots highRoots
    split
    · exact h.wpos _ (by omega) (by omega)
    exact h.mono _ _ (by omega) (by omega) (by omega)
  intro i j hij
  unfold lowRoots highRoots
  rw [if_neg (by omega)]
  exact h.mono _ _ (by omega) (by omega) (by omega)

theorem interleave_ten (R : Realization K b d) (hd : d.chart = .positive) :
    Interleave (evenAxis b) (oddAxis b) (fun i => R.w (2 * i.val + 1))
      (fun i => R.w (2 * i.val + 2)) := by
  have ht : d.chart.top = false := by rw [hd]; rfl
  have hn := R.degree9 ht
  constructor
  · exact fun i => even_zero R _ (by omega) (by omega)
  · exact fun i => odd_zero R _ (by omega) (by omega) (by omega)
  · rw [coeff_evenAxis, coeff_oddAxis]
    norm_num
    exact mul_pos R.ref.inner_pos.2 (R.positive_top ht)
  · exact fun i => R.w_lt (by omega) (by omega) (by omega)
  exact fun i j hij => R.w_lt (by omega) (by omega) (by omega)

/-- Every chosen direction has a nonzero diagonal. Its sign is read
by evaluating the ten-node polynomial at the corresponding pole. -/
def Grid.diagonalized (L : Grid) (y : Fin 4 → ℝ) : Prop :=
  ∀ i, 0 < L.nodal (y i) * L.form (nodeOmit y i) (nodeOmit y i) ∧
    ∀ j, i ≠ j → L.form (nodeOmit y i) (nodeOmit y j) = 0

theorem diagonal_nine {R : Realization K b d} {rev : Bool}
    (h : D.Valid) {t : Fin 9 → ℝ} (hn : exactNine D t)
    (hl : 0 < (D.P false).coeff 3) (hx : linked R D rev) :
    ∃ L : Grid, L.M.box = K ∧ L.rev = rev ∧ L.t = Fin.cons 0 t ∧
      L.sharp (-D.P true) ∧ L.diagonalized (highRoots D) := by
  obtain ⟨C,hm,hr,ht,hf,hg⟩ := insert_at h hn _ hx.axes
  obtain ⟨L,h₁,h₂,h₃,hs⟩ := C.to_grid
  rw [hf,hg] at hs
  have ho := h.hi.antisymm (le_natDegree_of_ne_zero h.lead.ne')
  refine ⟨L,by rw [h₁,hm,same_box],h₂.trans hr,by rw [h₃,ht],
    ⟨hs.admits,by rw [natDegree_neg,ho],?_⟩,(interleave_nine h hl).directions hs⟩
  exact fun _ hz hk => hs.unique (disjoint h hl) (full h hl) hz hk

theorem diagonal_ten (R : Realization K b d) (hd : d.chart = .positive) :
    ∃ L : Grid, L.M.box = K ∧ L.rev = false ∧ L.t = R.t ∧
      L.sharp (oddAxis b) ∧ L.diagonalized (fun i => R.w (2 * i.val + 2)) := by
  obtain ⟨C,hm,hr,ht,_,hf,hg⟩ := ten R hd
  obtain ⟨L,h₁,h₂,h₃,hs⟩ := C.to_grid
  rw [hf,hg] at hs
  have h := interleave_ten R hd
  have hd₁ := hs.degreeF.antisymm (le_natDegree_of_ne_zero (left_ne_zero_of_mul h.tops.ne'))
  have hd₂ := hs.degreeG.antisymm (le_natDegree_of_ne_zero h.leading)
  exact ⟨L,by rw [h₁,hm,same_box],h₂.trans hr,h₃.trans ht,
    ⟨hs.admits,hd₂,fun _ hz hk => hs.unique R.ref.coprime hd₁ hz hk⟩,h.directions hs⟩

end
end SPR.N9.StaticEnd
