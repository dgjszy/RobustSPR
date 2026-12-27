import SPR.N9.Twin.Joint

/-!
# Avoid a collapsed inner pair by perturbing only the strict scalar tests
-/
namespace SPR.N9.Twin
noncomputable section

open RatioCost Filter Topology
def reading (x y r : ℝ) := Real.log (y - r) - Real.log (x - r)
variable {P : Panel} {S : Segment}

theorem change_cont {r : ℝ} (h : S.y ≠ r) :
    ContinuousAt (fun y => reading S.x y r) S.y :=
  ((continuousAt_id.sub continuousAt_const).log (sub_ne_zero.mpr h)).sub continuousAt_const

theorem odds_cont (h : S.y < 1) : ContinuousAt odds S.y :=
  continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr h.ne')

theorem Joint.persist (h : Joint P S) :
    ∀ᶠ y in 𝓝 S.y, amount P S.x y < balance P ∧
      0 < firstForm P (reading S.x y) ∧ 0 < lastForm P (reading S.x y) := by
  have h₀ := change_cont (S := S) S.yp.ne'
  have hh := change_cont (S := S) (h.left.trans S.xy).ne'
  have hd := change_cont (S := S) ((neg_nonpos.mpr P.dp.le).trans_lt S.yp).ne'
  have hb := change_cont (S := S) ((neg_nonpos.mpr (P.dp.trans P.db).le).trans_lt S.yp).ne'
  have hs := change_cont (S := S) (S.y1.trans P.s1).ne
  have hc := change_cont (S := S) (S.y1.trans P.c1).ne
  have ht := change_cont (S := S) h.right.ne
  have hu := change_cont (S := S) S.y1.ne
  have ha : ContinuousAt (fun y => amount P S.x y) S.y := by
    have hq := odds_cont S.y1
    unfold amount
    exact continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.add hq)).add
      (continuousAt_const.mul hq))
  have hf : ContinuousAt (fun y => firstForm P (reading S.x y)) S.y :=
    ((hd.sub hb).add (hc.sub hs)).add (ht.sub hu)
  have hl : ContinuousAt (fun y => lastForm P (reading S.x y)) S.y :=
    ((((h₀.sub hh).add (continuousAt_const.mul h₀)).sub hs).add
      (hd.sub hb)).add (continuousAt_const.mul (ht.sub hu))
  exact (ha.eventually_lt continuousAt_const h.cost).and
    ((continuousAt_const.eventually_lt hf h.first).and (continuousAt_const.eventually_lt hl h.last))

/-- The original central readings never move. Strictness permits choosing a
slightly smaller endpoint only for the three derived inequalities. -/
theorem Joint.separate (h : Joint P S) (hx : S.x < P.B) (hy : P.B < S.y) :
    ∃ T : Segment, Joint P T ∧ T.x < P.B ∧ P.B < T.y ∧
      odds T.x * odds T.y ≠ odds P.B * odds P.B := by
  by_cases he : odds S.x * odds S.y = odds P.B * odds P.B
  · have hs : ∀ᶠ y in 𝓝[<] S.y, P.B < y ∧ y < S.y ∧
        amount P S.x y < balance P ∧ 0 < firstForm P (reading S.x y) ∧
          0 < lastForm P (reading S.x y) :=
      ((lt_mem_nhds hy).filter_mono nhdsWithin_le_nhds).and
        ((show ∀ᶠ y in 𝓝[<] S.y, y < S.y from self_mem_nhdsWithin).and
          (h.persist.filter_mono nhdsWithin_le_nhds))
    obtain ⟨y,hu,hv,hc,hf,hl⟩ := hs.exists
    let T : Segment := ⟨S.x,y,S.xp,hx.trans hu,hv.trans S.y1⟩
    refine ⟨T,⟨h.left,hv.trans h.right,h.pos,hc,hf,hl⟩,hx,hu,?_⟩
    rw [← he]
    exact (mul_lt_mul_of_pos_left (odds_strict hv S.y1)
      (div_pos S.xp (sub_pos.mpr S.x1) : 0 < odds S.x)).ne
  exact ⟨S,h,hx,hy,he⟩

end
end SPR.N9.Twin
