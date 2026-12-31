import Tuza.Pending

/-! # The sites still exceeding the allowance after the first combined payment -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {p q t d : Sym2 V}

inductive PendingCase (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop where
  | ordinary : C.Designations S → C.PendingCase S
  | three {e f g k l : Sym2 V} : C.TripleOne S e f g k l → C.PendingCase S
  | two {e f g k l : Sym2 V} : C.ShortDuo S e f g k l → C.PendingCase S
  | third {e f g k p d t : Sym2 V} : C.ThirdGrowth S e f g k → C.SideBase S e g p d t →
      t ∉ extended G F → C.fullTriangles g = {{g,p,t}} → C.PendingCase S
  | multiple {u v x : V} : S = tri u v x → C.MultipleLengths u v x →
      C.fullTriangles s(u,v) = ∅ → C.PendingCase S
  | short {e f g k p : Sym2 V} : C.ThirdGrowth S e f g k → C.fullTriangles g = ∅ →
      (C.baseTriangles f).card ≤ 1 → C.Primary f p k →
      C.OrdinarySpoke p ∨ SinglePartner F S {f,p,k} → C.PendingCase S

  | fan {o x y u : V} : S = tri o x y → C.ClassZ o x y u → C.PendingCase S

include h in
theorem Scarce.in_table (A : C.Scarce S e f g) (hw : C.Weak S) : S ∈ C.scarceSites := by
  refine mem_filter.mpr ⟨(h.feasible.valid _ hw.1).subset (mem_singleton_self _),hw,?_⟩
  have he (u) (hu : u ∈ S) (hn : u ≠ e) : C.basicTriangles u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
    exact A.blank u hu hn r ⟨hr,p,hp,ht⟩
  intro u hu v hv hne
  by_cases h : u = e
  · subst u
    exact .inr (he v hv hne.symm)
  exact .inl (he u hu h)

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

theorem pending_facts (hu : i ∈ X.pending) :
    i ∈ X.unsettled ∧ X.entry i ∉ C.scarceSites ∧ ¬ C.IndependentList (X.entry i) ∧
    (¬ ∃ e, C.AtY (X.entry i) e) ∧ (¬ ∃ f g m p r j, C.KMember (X.entry i) f g m p r j) ∧
    ¬ C.Overlapping (X.entry i) ∧ (X.PoolPatterns X.paidSitesAll i → ¬ X.Eligible i) ∧
    86 < X.directCost i := by
  obtain ⟨hI,hs,hl,hcost⟩ := mem_filter.mp hu
  obtain ⟨hf,hall⟩ := mem_filter.mp hI
  have hd : X.entry i ∉ X.mainGroup := fun he => hall (mem_union_left _ he)
  have hn := hd
  rw [X.main_eq,mem_union,not_or] at hn
  have hY : X.entry i ∉ X.chosenY := fun hh => hn.1 (mem_union_left _ hh)
  have hK : X.entry i ∉ X.chosenK := fun hh => hn.1 (mem_union_right _ hh)
  refine ⟨mem_filter.mpr ⟨hf,hs,hl⟩,hn.2,?_,?_,?_,?_⟩
  · intro hL
    exact hall (mem_union_right _ (mem_filter.mpr
      ⟨mem_image_of_mem _ (show i ∈ X.outsiders X.mainGroup from mem_filter.mpr ⟨hf,hd⟩),hL⟩))
  · exact fun he => hY (mem_filter.mpr ⟨mem_image_of_mem _ hf,he⟩)
  · exact fun he => hK (mem_filter.mpr ⟨mem_image_of_mem _ hf,hY,he⟩)
  obtain ⟨hd,hp⟩ := lt_min_iff.mp hcost
  split at hp
  · norm_num at hp
  rename_i ho
  refine ⟨ho,fun hP hE => ?_,by exact_mod_cast (lt_min_iff.mp hd).2⟩
  rw [ite_eq_left (And.intro hP hE)] at hp
  exact lt_irrefl _ hp

include h hi in
theorem pending_cases (hu : i ∈ X.pending) : C.PendingCase (X.entry i) := by
  obtain ⟨hu',hs,_,hY,_,ho,_⟩ := X.pending_facts hu
  rcases X.weak_or_fan hu' with W|⟨o,x,y,u,he,A⟩
  · cases W.partition h hi with
    | common H => exact False.elim (ho H)
    | ordinary H => exact .ordinary H
    | scarce H _ => exact False.elim (hs (H.in_table h W))
    | three H => exact .three H
    | two H => exact .two H
    | third A B ht he => exact .third A B ht he
    | multiple he A h₀ => exact .multiple he A h₀
    | short A he hc B hp => exact .short A he hc B hp
  rcases A.cases_YZ h hi with ⟨P,Q,B,hne⟩|⟨hx,hy⟩
  · exact False.elim (hY ⟨_,o,x,y,u,P,Q,he,rfl,A.lengths,B,hne⟩)
  exact .fan he ⟨A,hx,hy⟩

end RegularIndex
end
end Tuza.ColorPlan
