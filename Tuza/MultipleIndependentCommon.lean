import Tuza.MultipleIndependentLong

/-! # Removing the unneeded basic contact from a short provider -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r) (K : C.BlockKit)
include D h hi

theorem provider_mark_stop (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (A : C.ExteriorOption e a) : K.DuoPlan S (fun _ _ => False) (5/4) := by
  obtain ⟨k,hk⟩ := base_triangles_nonempty (hg.mono (D.gap_has_base h A))
  have he : C.OnlySingles S e := by
    intro T ht
    obtain ⟨p,hp,rfl⟩ := D.first.only ht
    obtain ⟨U,hU,hn,hm⟩ := C.base_loose_single h D.single D.third D.left D.eg.symm hk hp
      (a := r) (.inl ⟨D.first.basic.1,rfl⟩) (C.mem_basicTriangles.mp ht).1 (D.old_ne h hk).symm
    exact ⟨_,hU,hn,not_disjoint_iff.mpr ⟨_,by simp,hm⟩⟩
  obtain ⟨p,d,hp,ht⟩ := A.triangle
  have L : C.Lights S {{e,p,a}} 1 := by
    refine ⟨?_,by simp⟩
    intro T hT
    obtain rfl := mem_singleton.mp hT
    exact ⟨_,D.left,mem_exteriorBases.mpr
        ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,hp,.inl A.1,rfl⟩,_,by simp,A.1⟩,
      he.free h.feasible D.single D.left⟩
  obtain ⟨Y,hw,hh,hY⟩ := D.mark_local h hi hg ho K A
  obtain ⟨R,_,hr,hq,hd⟩ := TicketSite.light_receipt h.feasible D.single L.1
  refine ⟨R,fun b σ c => Y b c σ,hr,fun σ => (hw σ).mono (by decide),?_,?_⟩
  · unfold markBill
    linarith only [hY,hq,L.2]
  intro b σ c T e k I _ hn hD
  obtain ⟨rfl,rfl,rfl⟩ := (hh b c σ T e k I hn).resolve_left (fun h => h hD)
  exact .inl (hd K σ c T (mem_singleton.mpr (I.at_given A.1 ht)) hn)

theorem provider_marks (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (hn : ¬ C.IndependentList S) :
    K.DuoPlan S (fun _ _ => False) (5/4) := by
  by_cases he : ∃ a, C.ExteriorOption e a
  · obtain ⟨a,A⟩ := he
    exact D.provider_mark_stop h hi K hg ho A
  by_cases hf : ∃ a, C.ExteriorOption f a
  · obtain ⟨a,A⟩ := hf
    exact D.swap.provider_mark_stop h hi K hg ho A
  exfalso
  apply hn
  apply IndependentList.common D
  intro p hp a ha
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact he ⟨_,ha⟩
  · exact hf ⟨_,ha⟩
  exact ho a ha

end ShortDuo

namespace RegularIndex
open Tuza.Requests
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V)
include h hi

theorem independent_common (A : C.ShortDuo (X.entry i) e f g r r)
    (hd : C.Dispensable (X.entry i) T) (I : C.Incidence (X.entry i) T f t)
    (ht : C.BasicKey f t) (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P D L i (339/4) := by
  by_cases hE : ∃ k, C.ExteriorOption g k
  case neg =>
    have hg : (C.fullTriangles g).Nonempty := nonempty_iff_ne_empty.mpr fun he =>
      X.vacant_retains he A.third _ hd
    exact X.duo_finish_at K P D L (A.provider_marks h hi K hg (fun t ht => hE ⟨_,ht⟩) hn)
      (X.empty_bill K P D L i) (by norm_num)
  obtain ⟨k,H⟩ := hE
  obtain ⟨κ,_,hb⟩ := dispense_bases h hi A.single I hd
  have B := hb ⟨e,A.left⟩ A.ef
  have hf : ∀ U ∈ C.fullTriangles f, C.Dispensable (X.entry i) U := by
    intro U hU
    rw [A.fixed_second h hi H B] at hU
    exact card_le_one.mp A.swap.count_first.le T (I.basic ht) U hU ▸ hd
  obtain ⟨p,E⟩ := A.first.basic.primary
  have hs : C.OnlySingles (X.entry i) e := fun _ ht => A.basic_common h H ht
  have hl := (all_lights A.single A.left (hs.free h.feasible A.single A.left)).union
    (all_lights A.single A.third A.gap_free)
  obtain ⟨Y,_,hy,hY,hc⟩ := TicketSite.light_receipt h.feasible A.single hl.1
  by_cases hn' : 3 ≤ (C.exteriorOptions e).card + (C.exteriorOptions g).card
  · obtain ⟨W,hW,hz⟩ := A.surplus_tail h hi H B K
    let M : C.MarkBuy := fun b σ c => if b then ∅ else W c σ
    have hh : markBill (C := C) M + Y.fee + 18 ≤ 339/4 := by
      simp only [M,markBill,↓reduceIte,Bool.false_eq_true,card_empty,Nat.cast_zero,
        Fintype.expect_const,mul_zero,zero_add]
      linarith only [hY,hz,hl.2]
    rw [←show ((339/4 : ℚ) : ℝ) = 339/4 by norm_num]
    refine X.claim_one_basic h hi K P D L E A.left (hs _ E.basic) Y hy M hh ?_
      (fun _ _ I' hnd => X.duo_guard_both h hi A H (by omega) I' hnd)
    intro b σ c U d l I' hnd hsec hu
    have hloc := I'.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hloc
    rcases hloc with rfl|rfl|rfl
    · cases b
      · by_cases he : l = r
        · subst l
          exact .inr (I'.at_given E.outer E.triangle)
        exact False.elim (hW c σ U d l I' (.inr ⟨rfl,he⟩) hsec hu)
      rcases A.duo_old h.feasible I' hsec E with he|he
      · exact .inr he
      exact .inl (hc K σ c U (mem_union_left _ he) hsec)
    · exact (hnd (hf _ I'.full)).elim
    cases b
    · exact False.elim (hW c σ U d l I' (.inl rfl) hsec hu)
    exact .inl (hc K σ c U (mem_union_right _ (A.duo_gap h.feasible I' hsec)) hsec)
  obtain ⟨W,hW,hz⟩ := (K.one_demand (S := X.entry i)
    (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.left))).union
      (K.one_demand (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.third)))
  let M : C.MarkBuy := fun b σ c => if b then ∅ else W c σ
  refine X.claim_mark K P D L (X.finish_bill K P D L Y hy.safe M
    (X.duo_any_full h K P D L E.basic A.left) ?_ ?_)
  · intro b σ c U d l I' hnd hsec hu
    have hloc := I'.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hloc
    have hm := hloc.imp_right (fun H => H.resolve_left (fun hdf => hnd (hf _ (hdf ▸ I'.full))))
    cases b
    · exact False.elim (hW c σ U d l I' hm hsec hu)
    rcases hm with rfl|rfl
    · rcases A.duo_old h.feasible I' hsec E with he|he
      · exact .inr ⟨rfl,he⟩
      exact .inl (hc K σ c U (mem_union_left _ he) hsec)
    exact .inl (hc K σ c U (mem_union_right _ (A.duo_gap h.feasible I' hsec)) hsec)
  have hh : markBill (C := C) M + Y.fee + 18 ≤ 339/4 := by
    simp only [M,markBill,↓reduceIte,Bool.false_eq_true,card_empty,Nat.cast_zero,
      Fintype.expect_const,mul_zero,zero_add]
    have hl' : ((C.exteriorOptions e).card : ℚ) + (C.exteriorOptions g).card ≤ 2 :=
      by exact_mod_cast (show (C.exteriorOptions e).card + (C.exteriorOptions g).card ≤ 2 by omega)
    linarith only [hY,hz,hl.2,hl']
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

theorem independent_duo (A : C.ShortDuo (X.entry i) e f g r s)
    (H : C.BaseKey g r) (hd : C.Dispensable (X.entry i) T) :
    X.MarkClaim K P D L i (339/4) := by
  obtain ⟨k,Q⟩ := A.reserve_key h hi H hd
  have he := (A.different_growth h hi (A.no_same h H) H).2.2
  have hg := (A.unique_third h hi H Q).2
  have hf : (C.exteriorBases f).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    exact fun T hT => notMem_empty _
      (A.no_other_base h hi ⟨A.first.basic.1,H⟩ Q ▸ (mem_exteriorBases.mp hT).1)
  obtain ⟨q,B⟩ := A.second.basic.primary
  obtain ⟨Z,hl,hz,hc⟩ := duo_purchase h.feasible A.single A.left (Subset.refl (C.fullTriangles e))
  have hz' := hz.trans (mul_le_mul_of_nonneg_left (duo_rate he) (by norm_num : (0:ℚ) ≤ 72))
  by_cases hk : k = s
  · subst k
    have hh : K.DuoPlan (X.entry i) (halfRequest {f,q,s}) (77/4) := by
      refine BlockKit.DuoPlan.lights h.feasible A.single (A.reserve_home h hi K H Q)
        (A.gap_lights h hg) Z hl hz' ?_ (by decide +kernel)
      intro σ c U t b I _ hn hh
      have ht := I.2.2.1
      rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact False.elim (hc K σ c U I.full hn hh)
      · exact .inr ⟨rfl,A.duo_right h.feasible I hn B hf⟩
      exact .inl (A.duo_gap h.feasible I hn)
    exact X.duo_finish_at K P D L hh (X.duo_any_full h K P D L B.basic A.right) (by norm_num)
  have hh : K.DuoPlan (X.entry i) (fun _ _ => False) (5/4) := by
    refine BlockKit.DuoPlan.lights h.feasible A.single (A.block_tail h hi K H Q)
      (A.gap_lights h hg) Z hl hz' ?_ (by decide +kernel)
    intro σ c U t b I hs hn hh
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact False.elim (hc K σ c U I.full hn hh)
    · have heq := A.duo_right h.feasible I hn B hf
      have hb := C.tag_exterior B.outer
        (I.key_of_red h.feasible (by rw [heq];simp) (.inl B.outer))
      exact False.elim (hk ((A.right_required h hi H Q I hs).symm.trans hb.symm))
    exact .inl (A.duo_gap h.feasible I hn)
  exact X.duo_finish_at K P D L hh (X.empty_bill K P D L i) (by norm_num)


end RegularIndex
end
end Tuza.ColorPlan
