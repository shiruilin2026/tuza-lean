import Tuza.Draft14Residual
import Tuza.LocalCarePages
import Tuza.PageHalf
import Tuza.BasicClaim

/-! # The Section 20 family in the fixed-draw comparison

The Y fans have a spoke on both short sides. A K site has a side
without full contacts. Thus a dispensable incidence of this family
can only belong to the scarce sites, whose exterior basic claims
are honoured on tails. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans) {i : Fin (singleCount F)}
    {T : Edges V} {e k : Sym2 V} {L : GroupLaw V} {A : C.MarkBuy} {Q : X.Orders}
    {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}

include h hi

private theorem y_free {a x y u : V} {M N : PageGroup (Sym2 V)}
    (hf : i ∈ X.further) (he : X.entry i = tri a x y)
    (W : C.FanLengths a x y u) (B : C.SpokeFan a x y u M N) :
    i ∈ X.unsettled := by
  refine mem_filter.mpr ⟨hf,he.symm ▸ B.not_special h hi W,?_⟩
  intro hl
  obtain ⟨_,f,hf,⟨q,L⟩,_⟩ := mem_filter.mp hl
  have hw := L.witness h
  rw [he,book_sides,mem_insert,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl
  · exact B.offLeft (C.latent_partner h hi hw B.contact B.spoke.nonbase
      (l := s(a,u)) (.inl ⟨B.outer,rfl⟩)).2.2
  · exact B.offRight (C.latent_partner h hi hw B.flip.contact B.flip.spoke.nonbase
      (l := s(a,u)) (.inl ⟨B.outer,rfl⟩)).2.2
  · have hh : (C.basicKeys s(x,y)).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he k hk
      exact (hw.2.1 _ (C.mem_basicKeys.mp he)).trans (hw.2.1 _ (C.mem_basicKeys.mp hk)).symm
    rw [C.card_basicKeys B.single (by simp [tri])] at hh
    have := W.long
    omega

theorem main_free : ∀ i, X.entry i ∈ X.mainGroup → i ∈ X.unsettled := by
  intro i hm
  obtain ⟨j,hf,hij⟩ := mem_image.mp (X.main_sub hm)
  obtain rfl := X.entry.injective hij
  rw [X.main_eq,pooled,mem_union,mem_union] at hm
  rcases hm with ((hy|hk)|hs)
  · obtain ⟨_,_,a,x,y,u,M,N,he,_,W,B,_⟩ := mem_filter.mp hy
    exact y_free X h hi hf he W B
  · obtain ⟨_,_,_,_,m,_,_,_,R⟩ := mem_filter.mp hk
    refine weak_unsettled X h ⟨X.entry_single _,?_,?_⟩
    · intro e he hu
      exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hf).1).1).2
        (mem_filter.mpr ⟨mem_univ _,e,he,hu⟩)
    intro f r W
    have hm : m ∈ X.entry j := by rw [R.face]; simp
    by_cases he : m = f
    · subst f
      have hl := W.long_length
      rw [R.gap,card_empty] at hl
      omega
    have hl := (W.short_data h hm he).1
    rw [R.gap,card_empty] at hl
    omega
  exact weak_unsettled X h (mem_filter.mp hs).2.1

theorem team_external (H : X.TeamRoute K X.mainGroup L A Q)
    (hm : X.entry i ∈ X.mainGroup) (I : C.Incidence (X.entry i) T e k)
    (hd : ¬ C.Dispensable (X.entry i) T) (hn : ¬K.secured b σ c T)
    (ha : Disjoint T (A b σ c)) :
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
    (b = true ∧ ∃ j ∈ X.outsideSites, X.entry j ∉ X.mainGroup ∧ j ≠ i ∧
      ¬ C.Dispensable (X.entry j) T ∧ X.Delegates X.mainGroup L j T ∧
      ∃ f r, C.Incidence (X.entry j) T f r) := by
  obtain ⟨rfl,U,f,r,J,rfl,hl,hout,hnd,hq⟩ := H b σ c _ hm T e k I hd hn ha
  obtain ⟨j,rfl⟩ := (X.mem _).mp J.right
  by_cases hj : j ∈ X.sites
  · let z : X.sites := ⟨j,hj⟩
    have ht : X.Target i {e,f,r} z f e r :=
      ⟨J.flip.common h.feasible,insert_comm _ _ _⟩
    refine .inl ⟨⟨z,_,_,_,ht⟩,?_⟩
    intro z' a d t ht' w
    obtain ⟨rfl,rfl,rfl,rfl⟩ := X.targets_unique h hi ht ht'
    exact hq _ rfl w
  exact .inr ⟨rfl,j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,hout,fun he => hout (he.symm ▸ hm),
    hnd,⟨_,hm,_,_,_,J,rfl,hl⟩,_,_,partner J h.feasible⟩

theorem disp_scarce (hm : X.entry i ∈ X.mainGroup) (I : C.Incidence (X.entry i) T e k)
    (hd : C.Dispensable (X.entry i) T) : X.entry i ∈ C.scarceSites := by
  rw [X.main_eq,pooled,mem_union,mem_union] at hm
  rcases hm with ((hy|hk)|hs)
  · obtain ⟨_,_,a,x,y,u,_,_,he,hf,B,_⟩ := mem_filter.mp hy
    have hw := dispense_weak h hi (X.entry_single i) I hd
    exact (hw.2.2 _ s(a,u) ⟨hw.1,_,_,_,_,he,hf,rfl,B⟩).elim
  · obtain ⟨_,_,_,_,m,_,_,_,R⟩ := mem_filter.mp hk
    obtain ⟨_,_,_,hP,_⟩ := hd
    have hm : m ∈ X.entry i := by rw [R.face]; simp
    exact (notMem_empty _ (R.empty ▸ (hP.2 ⟨_,hm⟩).full)).elim
  exact hs

theorem basic_paid (hm : X.entry i ∈ X.mainGroup) (I : C.Incidence (X.entry i) T e k)
    (hd : C.Dispensable (X.entry i) T) (ho : OpenTriad G F T) : C.BasicClaim false T := by
  refine ⟨rfl,⟨X.entry i,disp_scarce X h hi hm I hd⟩,e,k,I,?_⟩
  obtain ⟨j,_,f,r,W,rfl,_⟩ := X.opposite_site h I hd.1
  have hr : r ∉ extended G F := by
    obtain ⟨a,ha,hn⟩ := ho
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.first W.left)))
    · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.second W.right)))
    exact hn
  obtain rfl := C.tag_exterior hr (I.key_of_red h.feasible (by simp : r ∈ _) W.red)
  exact ⟨hr,f,C.single_nonbase h.feasible W.second W.right,W.triad⟩

/-- The empty outside register already pays each of these contacts. -/
theorem basic_hits {R : ∀ i, C.TicketSite (X.entry i)}
    (pay : Honors K A (X.claimList ∅ R))
    (hm : X.entry i ∈ X.mainGroup) (I : C.Incidence (X.entry i) T e k)
    (hd : C.Dispensable (X.entry i) T) (ho : OpenTriad G F T)
    (hn : ¬K.secured false σ c T) : ¬Disjoint T (A false σ c) :=
  pay false σ c T (.inl (basic_paid X h hi hm I hd ho)) hn

end
end Tuza.ColorPlan.RegularIndex.Draft14
