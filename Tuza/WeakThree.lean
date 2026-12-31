import Tuza.LatentIndex

/-! # Three nonempty basic demands with a long list (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

theorem Incidence.from_basic (A : C.Incidence S T e k) (B : C.BasicKey e k) :
    T ∈ C.basicTriangles e := by
  obtain ⟨hc,f,hf,hT⟩ := B
  obtain ⟨ht,_,_,_,m,_,r,_,htag,heq⟩ := A
  rw [C.exterior_tag htag hc] at heq
  exact C.mem_basicTriangles.mpr ⟨ht,f,hf,k,hc,contact_of_same_red ht hT heq rfl⟩

structure ThreeLists (C : ColorPlan G F) (S : Finset (Sym2 V)) (e f g k l : Sym2 V) : Prop where
  single : {S} ∈ F
  long : e ∈ S
  first : f ∈ S
  second : g ∈ S
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  wide : Two (C.BasicKey e)
  left : C.BasicKey f k
  right : C.BasicKey g l

namespace ThreeLists
variable (D : C.ThreeLists S e f g k l)
include D

theorem flip : C.ThreeLists S e g f l k :=
  ⟨D.single,D.long,D.second,D.first,D.eg,D.ef,D.fg.symm,D.wide,D.right,D.left⟩

include h

theorem long_options (hne : k ≠ l) (A : C.AnyKey e m) : m = k ∨ m = l := by
  by_contra! hn
  exact C.no_list_triple h D.single D.first D.second D.long D.fg D.ef.symm D.eg.symm
    D.left.plain D.right.plain A hne hn.1.symm hn.2.symm

theorem both (hne : k ≠ l) : C.BasicKey e k ∧ C.BasicKey e l := by
  obtain ⟨a,ha,hna⟩ := D.wide.avoid l
  obtain ⟨b,hb,hnb⟩ := D.wide.avoid k
  exact ⟨((D.long_options h hne ha.any).resolve_right hna) ▸ ha,
    ((D.long_options h hne hb.any).resolve_left hnb) ▸ hb⟩

theorem short_only (A : C.AnyKey f m) : m = k := by
  by_contra hm
  have hml : m ≠ l := by
    rintro rfl
    exact C.exterior_pair h D.single D.long D.first D.second D.ef D.eg D.fg
      (D.both h (Ne.symm hm)).2.any A D.right.any D.right.1
  obtain ⟨a,ha,hna⟩ := D.wide.avoid l
  have hma : m ≠ a := by
    rintro rfl
    have hne : k ≠ l := by
      rintro rfl
      obtain ⟨b,hb,hb'⟩ := D.wide.avoid m
      by_cases hh : b = k
      · subst b
        exact C.exterior_pair h D.single D.long D.first D.second D.ef D.eg D.fg
          hb.any D.left.any D.right.any D.left.1
      exact C.no_list_triple h D.single D.long D.second D.first D.eg D.ef D.fg.symm
        hb.plain D.right.plain A hh hb' (Ne.symm hm)
    exact hm ((D.long_options h hne ha.any).resolve_right hna)
  exact C.no_list_triple h D.single D.long D.second D.first D.eg D.ef D.fg.symm
    ha.plain D.right.plain A hna hma.symm hml.symm

theorem short_fixed (A : C.Incidence S T f m) : m = k ∧ T ∈ C.basicTriangles f := by
  obtain rfl := D.short_only h A.any
  exact ⟨rfl,A.from_basic D.left⟩

theorem long_fixed (hne : k ≠ l) (A : C.Incidence S T e m) : T ∈ C.basicTriangles e := by
  apply A.from_basic
  exact (D.long_options h hne A.any).elim (fun he => he.symm ▸ (D.both h hne).1)
    (fun he => he.symm ▸ (D.both h hne).2)

theorem short_one : (C.basicTriangles f).card = 1 := by
  rw [← C.card_basicKeys D.single D.first]
  apply card_eq_one.mpr
  refine ⟨k,?_⟩
  exact eq_singleton_iff_unique_mem.mpr ⟨C.mem_basicKeys.mpr D.left,fun _ hm =>
    D.short_only h (C.mem_basicKeys.mp hm).any⟩

theorem long_two (hne : k ≠ l) : (C.basicTriangles e).card = 2 := by
  rw [← C.card_basicKeys D.single D.long]
  have heq : C.basicKeys e = {k,l} := by
    ext m
    rw [C.mem_basicKeys,mem_insert,mem_singleton]
    refine ⟨fun hm => D.long_options h hne hm.any,?_⟩
    rintro (rfl|rfl)
    · exact (D.both h hne).1
    exact (D.both h hne).2
  rw [heq,card_pair hne]

end ThreeLists
end
end Tuza.ColorPlan
