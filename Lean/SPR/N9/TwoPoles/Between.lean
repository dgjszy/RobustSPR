import SPR.N9.TwoPoles.Coincident

/-!
# A simultaneous strict derivative between j and the last odd lower root
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

open Set

theorem between_ordered {a b : ℝ} (ha : C.h < a) (hb : b < C.δ)
    (hab : a < b) (hv : C.evenQuote a < C.evenQuote b) :
    ∃ t ∈ Ioo a b, 0 < C.changeRate t := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :=
    C.change_rate (t := t) ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hc : ContinuousOn C.evenQuote (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hd'⟩ := exists_hasDerivAt_eq_slope C.evenQuote C.changeRate hab hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨t,ht,hd'.symm ▸ div_pos (sub_pos.mpr hv) (sub_pos.mpr hab)⟩

theorem late_between {L : Twin.Pair} (h : C.Fact L) :
    ∃ t ∈ Icc (min C.j C.ν) (max C.j C.ν), 0 < C.changeRate t := by
  have hj := C.even_quote h C.hj (.inl rfl)
  have hn := C.even_quote h C.hν (.inr rfl)
  rcases lt_trichotomy C.j C.ν with he|he|he
  · rw [min_eq_left he.le,max_eq_right he.le]
    obtain ⟨t,ht,hv⟩ := C.between_ordered C.hj C.νo.2 he
      (by rw [hj,hn]; exact C.rise_from_y h (C.yh.trans C.hj) he.le he)
    exact ⟨t,Ioo_subset_Icc_self ht,hv⟩
  · exact ⟨C.j,⟨min_le_left ..,le_max_left ..⟩,C.coincident h he⟩
  · rw [min_eq_right he.le,max_eq_left he.le]
    obtain ⟨t,ht,hv⟩ := C.between_ordered C.hν C.jδ he
      (by rw [hj,hn]; exact C.rise_from_y h (C.yh.trans C.hν) le_rfl he)
    exact ⟨t,Ioo_subset_Icc_self ht,hv⟩

theorem late_bill {L : Twin.Pair} (h : C.Fact L) :
    ∃ t ∈ Icc (min C.j C.ν) (max C.j C.ν), C.discount t < C.bill t := by
  obtain ⟨t,ht,hv⟩ := C.late_between h
  have ho : C.outside t :=
    ⟨(lt_min C.hj C.hν).trans_le ht.1,ht.2.trans_lt (max_lt C.jδ C.νo.2)⟩
  have hp : 0 < C.evenQuote t := div_pos (C.even_pos ho) (C.blade_pos ho.1)
  exact ⟨t,ht,sub_pos.mp (pos_of_mul_pos_right hv hp.le)⟩

end
end SPR.N9.Pole44.Chart
