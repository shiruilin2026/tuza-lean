import Tuza.Direct20WireThree

/-! ## §17. All different-tip rows except the class-P pair -/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit)
    {i : Fin (singleCount F)} {S T : Edges V}
    {e f g k r p d t b l : Sym2 V}


variable {a q s : Sym2 V}
open BlockKit.OfferedPart

section
variable (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r)
include h hi A H ho hn

theorem different_three_funded (J : C.SideBase S e f b l s) (hs : s ∉ extended G F) :
    ∃ L : DraftRow K S, L.Funded ∧ (∑ T ∈ L.requests, (L.offerAt T).price) ≤ 61/2 := by
  simpa only [ite_eq_right hs] using different_short_funded h hi K A H ho hn J

/-- When J is marked on the long demand its own heads activation
is secured. The short basic contact is dispensable at home. -/
theorem different_long_marked (J : C.SideBase S g e b l s) (hs : s ∈ extended G F)
    (hJ : ({e,b,s} : Edges V) ∈ C.fullTriangles e \ C.basicTriangles e) :
    ∃ L : DraftRow K S, L.Funded ∧ (∑ T ∈ L.requests, (L.offerAt T).price) ≤ 79/4 := by
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have hB : C.DraftDuty S {f,a,r} .standard :=
    ⟨⟨⟨f,A.second,B.basic,.inl (by decide +kernel)⟩,
      A.different_partners h H ho hn (.inr rfl) B.triangle B.partner⟩,
      f,A.second,a,r,B,rfl,.option A.last A.gm.symm (H.exterior ho) hn⟩
  have hD' : C.DraftDuty S {e,w,r} .standard :=
    ⟨⟨⟨e,A.first,D.basic,.inl (by decide +kernel)⟩,
      A.different_partners h H ho hn (.inl rfl) D.triangle D.partner⟩,
      e,A.first,w,r,D,rfl,.option A.last A.fm.symm (H.exterior ho) hn⟩
  have hh : ∀ T ∈ ({({g,p,t} : Edges V)} : Finset _), C.LightEligible S T := by
    intro T hT
    obtain rfl := mem_singleton.mp hT
    exact A.third_light H ho
  obtain ⟨R,_,hR,hq,hd⟩ := TicketSite.light_receipt h.feasible A.single hh
  have he := C.single_edge_blue h.feasible A.single A.first
  have W := different_tails22 h hi K A H ho hn
  obtain ⟨P,hP,hl,hc⟩ := W.pair (heads Z.triangle he Z.trial.blue)
  let U : Finset (Edges V) := {{f,a,r},{e,w,r}}
  have hall : ∀ T ∈ U, C.DraftDuty S T .standard := by
    simp only [U,mem_insert,mem_singleton]
    rintro _ (rfl|rfl) <;> assumption
  have hd' := A.skip_short h H ho hn J B (B.partner_incidence h A.single A.second hB.duty.partner)
  have hp : (∑ T ∈ U, (C.recipientOffer S T .standard).price) ≤ 79/4 :=
    (DraftRow.one_required h hi (n := 1) (U := U) card_le_two (by simp [U]) hd').trans (by norm_num)
  refine DraftRow.realize (card_le_two.trans (by decide)) hall
    ⟨R,P,hR,fun σ => (hl σ).mono (by decide),?_,?_⟩ hp
  · rw [hq,card_singleton,Nat.cast_one]
    linarith only [hP]
  rintro (_|_) σ c T x k I _ hu hm
  · exact (hc _ σ c T hu hm (.inl ⟨rfl,_,_,I⟩)).elim
  have hlim := A.one_extra h hi H ho hn
  have hpos := card_pos.mpr (show (C.fullTriangles e \ C.basicTriangles e).Nonempty from ⟨_,hJ⟩)
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · by_cases hb : T ∈ C.basicTriangles x
    · rcases A.long_basic h H ho hn D Z hb with hT|hT
      · exact .inr ⟨rfl,mem_insert.mpr (.inr (mem_singleton.mpr hT))⟩
      exact (hc _ σ c T hu hm (.inr ⟨rfl,hT⟩)).elim
    have hh : (C.fullTriangles x \ C.basicTriangles x).card ≤ 1 := by omega
    obtain rfl := card_le_one.mp hh _ (mem_sdiff.mpr ⟨ht,hb⟩) _ hJ
    apply False.elim
    apply hu
    apply history h I
    exact by_contra fun hk => hk ((C.exterior_tag (I.key_of_red h.feasible (by simp) J.red) hk) ▸ hs)
  · have hh := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp
      (show (C.fullTriangles x \ C.basicTriangles x).card = 0 by omega))
    exact .inr ⟨rfl,mem_insert.mpr (.inl (A.short_basic B (hh ht)))⟩
  rw [A.singleton h H,mem_singleton] at ht
  exact .inl (hd K σ c T (mem_singleton.mpr ht) hu)


/-- Exactly the long exterior J case may still call for the class-P
purchase. In particular, all branches named "row" in Different22
have an individual solution, with the adjusted contact prices. -/
theorem different_funded :
    (∃ L : DraftRow K S, L.Funded) ∨
      ∃ b l s, C.SideBase S g e b l s ∧ s ∉ extended G F ∧
        ({e,b,s} : Edges V) ∈ C.fullTriangles e \ C.basicTriangles e := by
  by_cases he : (C.fullTriangles e \ C.basicTriangles e).Nonempty
  · obtain ⟨T,ht⟩ := he
    obtain ⟨b,l,s,J,_,rfl⟩ := A.extra h hi H ho (.inl rfl) (fun _ => hn) ht
    by_cases hs : s ∈ extended G F
    · obtain ⟨R,hR,_⟩ := different_long_marked h hi K A H ho hn J hs ht
      exact .inl ⟨R,hR⟩
    exact .inr ⟨_,_,_,J,hs,ht⟩
  left
  by_cases hf : (C.fullTriangles f \ C.basicTriangles f).Nonempty
  · obtain ⟨T,ht⟩ := hf
    obtain ⟨b,l,s,J,_⟩ := A.actual_short ht
    obtain ⟨R,hR,_⟩ := different_short_funded h hi K A H ho hn J
    exact ⟨R,hR⟩
  obtain ⟨R,hR,_⟩ := different_none22 h K A H ho hn
    (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he))
    (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hf))
  have hg : R.Guarded := fun T ht => False.elim (notMem_empty T (hR ▸ ht))
  exact ⟨R,hg.funded⟩

theorem different_row_funded (hx : ¬ ExteriorThird22 C S e f g) :
    ∃ L : DraftRow K S, L.Funded := by
  refine (different_funded h hi K A H ho hn).resolve_right ?_
  rintro ⟨b,l,s,J,hs,hJ⟩
  exact hx ⟨_,_,_,_,.inl rfl,J,hs,hJ⟩

end
end
end Tuza.ColorPlan.RegularIndex.Draft14
