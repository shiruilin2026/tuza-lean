import Tuza.UnsharedRange

/-! # Recovering the actual opposing singles behind unprotected split permissions -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {a b m d p l : Sym2 V} {j' : PageGroup (Sym2 V)}

/-- A long receiver whose off-long duties exclude an original short book. -/
def AddedReceiver (j : Fin (singleCount F)) (l k : Sym2 V) :=
  ∃ g a s u, C.ShortSpoke (X.entry j) l g a s u ∧ C.LongEndpoint (X.entry j) l g a s k u ∧
    ¬ C.OriginalShort (X.entry j) l g

def LocalSplits (i : Fin (singleCount F)) (f r t : Sym2 V) :=
  ∀ j ∈ X.outsideSites, X.entry j ∉ D → ∀ l k, C.PriorityJoin (X.entry i) (X.entry j) f l k →
    ¬ C.Dispensable (X.entry i) {f,l,k} → k = r ∨ k = t ∨ X.AddedReceiver j l k

include h
theorem giant_receiver (H : X.GiantLong j l) (k : Sym2 V) : X.AddedReceiver j l k := by
  obtain ⟨g,m,r,a,u,p,b,d,t,E,J,ho,_⟩ := H
  refine ⟨_,_,_,_,E.short_spoke h.feasible,ShortSpoke.of_giant_endpoint E ?_,?_⟩
  · intro _ hmark
    obtain ⟨i,hi,hm⟩ := C.inBlock t (hmark J)
    exact ho (zone_sub_extended (mem_filter.mp (C.sub hi)).1
      (show t ∈ C.zone i from by rw [zone,ite_eq_left hi];exact hm))
  intro H
  have hT := J.member
  rw [H.2 p J.edge J.other] at hT
  exact notMem_empty _ hT

theorem split_opponent (A : C.Giant (X.entry i) f g m a r j')
    (ht : T ∈ X.splitsLong D i f) :
    ∃ j ∈ X.outsideSites, X.entry j ∉ D ∧ ∃ l k,
      C.PriorityJoin (X.entry i) (X.entry j) f l k ∧ T = {f,l,k} := by
  obtain ⟨ht,hreg,hpaid,_⟩ := mem_filter.mp ht
  obtain ⟨hu,l,hl,k,hk,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨U,hU,hn,hlU⟩ := A.giant h hl hk hu
  obtain ⟨j,rfl⟩ := (X.mem _).mp hU
  have H : C.PriorityJoin (X.entry i) (X.entry j) f l k :=
    ⟨A.single,hU,A.first,hlU,hk,hu⟩
  refine ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hR =>
    hreg ⟨⟨j,hR⟩,_,_,_,(H.common h.feasible).swap,insert_comm _ _ _⟩⟩,?_,_,_,H,rfl⟩
  exact fun hD => hpaid ⟨_,fun h => hn (congrArg X.entry h),hD,
    not_disjoint_iff.mpr ⟨l,by simp,hlU⟩⟩

include hi

theorem split_sites (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (H : X.LocalSplits D i f r t) :
    (X.splitsLong D i f).card + (X.regSlots (X.entry i) f r d t).card ≤ C.longSlots f r d t := by
  let S := X.splitsLong D i f
  let R := X.regSlots (X.entry i) f r d t
  let Z := C.slotSites (X.entry i) f r d t
  have aux (T) (hT : T ∈ S) := X.split_opponent h D A hT
  choose j hj hD l k W he using aux
  let w := fun T => if ht : T ∈ S then X.entry (j T ht) else ∅
  have hw : S.card ≤ (Z \ R).card := by
    refine card_le_card_of_injOn w ?_ ?_
    · intro T ht
      change T ∈ S at ht
      change w T ∈ Z \ R
      rw [show w T = X.entry (j T ht) from dite_eq_left ht]
      have Y := W T ht
      refine mem_sdiff.mpr ⟨Y.slot_site h.feasible ?_,?_⟩
      · obtain ⟨ht',_,_,hd⟩ := mem_filter.mp ht
        rw [he T ht] at ht' hd
        rcases H _ (hj T ht) (hD T ht) _ _ Y hd with hr|hr|⟨_,_,_,_,B,B',hb⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨ht',by simp [hr]⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨ht',by simp [hr]⟩)
        exact (Y.slot_or_original h hi A J B ho B').resolve_right fun hh => hb hh.1
      intro hu
      obtain ⟨z,_,hz⟩ := mem_image.mp (mem_inter.mp hu).2
      exact (mem_sdiff.mp (hj T ht)).2 ((X.entry.injective hz : z.val = j T ht) ▸ z.property)
    intro T ht U hu htu
    change T ∈ S at ht
    change U ∈ S at hu
    simp only [w,dite_eq_left ht,dite_eq_left hu] at htu
    have Y := W T ht
    rw [htu] at Y
    obtain ⟨hl,hk⟩ := Y.fixed_contact h (W U hu)
    rw [he T ht,he U hu,hl,hk]
  have hh := Nat.add_le_add_right hw R.card
  rw [card_sdiff_add_card_eq_card (show R ⊆ Z from inter_subset_left)] at hh
  exact hh.trans (slotSites_count h)

end
end Tuza.ColorPlan.RegularIndex
