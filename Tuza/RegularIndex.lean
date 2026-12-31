import Tuza.SpecialRule
import Tuza.RegularTypes
import Tuza.Independent
import Tuza.AllOmissions
import Tuza.CreditsDegrees

/-! # Nonclosed regular singles and surviving choices (§12)

Index the actual singles once. Regularity requires the length tests, an
ordinary choice and the absence of a closing. The supplement test is
made only on the choices used in the linear program.
-/
namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)}

structure SingleList (F : GroupFamily (Sym2 V)) where
  entry : Fin (singleCount F) ↪ Finset (Sym2 V)
  mem : ∀ S, {S} ∈ F ↔ ∃ i, entry i = S

theorem IsFeasible.singleList (h : IsFeasible (triangles G) F) : Nonempty (SingleList F) := by
  let A := (triangles G).filter fun S => {S} ∈ F
  have ha (S) : S ∈ A ↔ {S} ∈ F :=
    ⟨fun hs => (mem_filter.mp hs).2,fun hs =>
      mem_filter.mpr ⟨(h.valid _ hs).subset (mem_singleton_self _),hs⟩⟩
  have hall : allSingles A = F \ books F := by
    ext i
    constructor
    · intro hi
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
      exact mem_sdiff.mpr ⟨(ha S).mp hs,by simp [books]⟩
    · intro hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      rcases h.valid _ hm with ⟨S,_,rfl⟩|⟨U,_,W,_,hne,_,rfl⟩
      · exact mem_image.mpr ⟨S,(ha S).mpr hm,rfl⟩
      exact False.elim (hn (mem_filter.mpr ⟨hm,card_pair hne⟩))
  have hc : A.card = singleCount F := by
    rw [← card_image_of_injective A (singleton_injective (α := Finset (Sym2 V)))]
    change (allSingles A).card = _
    rw [hall,card_sdiff_of_subset (show books F ⊆ F from filter_subset _ _)]
    rfl
  let ι := (finCongr hc.symm).trans A.equivFin.symm
  refine ⟨⟨fun i => (ι i).val, fun _ _ he => ι.injective (Subtype.ext he)⟩,fun S => ?_⟩
  rw [← ha]
  exact ⟨fun hs => ⟨ι.symm ⟨S,hs⟩,congrArg Subtype.val (ι.apply_symm_apply ⟨S,hs⟩)⟩,
    fun ⟨i,hi⟩ => hi ▸ (ι i).property⟩

namespace ColorPlan
variable {C : ColorPlan G F} {e : Sym2 V} {S T R : Finset (Sym2 V)}
    {x y z d : V} {i j : PageGroup (Sym2 V)}

structure RegularSite (C : ColorPlan G F) (S : Finset (Sym2 V)) (e : Sym2 V) : Prop where
  single : {S} ∈ F
  mem : e ∈ S
  unused : C.UnusedChoice e
  openEdge : ¬ ∃ b ∈ books (F \ C.B), e ∈ closings G b
  choice : ∃ x y d i j, e = s(x,y) ∧ C.OrdinaryChoice x y d i j

theorem RegularSite.not_closed (A : C.RegularSite S e) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) : S ∉ C.closedStrong := by
  intro hs
  obtain ⟨_,f,hf,B,hc⟩ := (mem_closedStrong_iff h).mp hs
  exact A.openEdge ((B.unique h hi A.unused A.single hf A.mem) ▸ hc)

theorem RegularSite.regular (A : C.RegularSite S s(x,y)) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (L : C.OrdinaryChoice x y d i j) :
    C.Regular S s(x,y) (tri x y d) := by
  obtain ⟨a,b,z,rfl,he,B⟩ := A.unused.at_single h A.single A.mem
  have hl := B.bounds
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [eq_swap (a := x) (b := y)] at hl
    have H := C.regular_of_strong h hi (by rw [tri_swap]; exact A.single :
      {tri y x z} ∈ F) L.swap hl
    rwa [tri_swap,tri_swap y x d,eq_swap] at H
  rw [eq_swap (a := y) (b := x)] at hl
  rw [tri_swap]
  exact C.regular_of_strong h hi (by rw [tri_swap]; exact A.single) L hl

theorem RegularSite.exists_regular (A : C.RegularSite S e) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) : ∃ R, C.Regular S e R := by
  obtain ⟨x,y,d,i,j,rfl,L⟩ := A.choice
  exact ⟨_,A.regular h hi L⟩

/-- Sites are a subset of the indices used for the comparison ledger. -/
structure RegularIndex (C : ColorPlan G F) extends SingleList F where
  sites : Finset (Fin (singleCount F))
  edge : sites → Sym2 V
  site : ∀ i, C.RegularSite (entry i.val) (edge i)
  all : ∀ i e, C.RegularSite (entry i) e → i ∈ sites

theorem regularIndex (C : ColorPlan G F) (h : IsFeasible (triangles G) F) :
    Nonempty (C.RegularIndex) := by
  classical
  obtain ⟨L⟩ := h.singleList
  let A := univ.filter fun i => ∃ e, C.RegularSite (L.entry i) e
  have hx (i : A) : ∃ e, C.RegularSite (L.entry i.val) e := (mem_filter.mp i.property).2
  choose e he using hx
  exact ⟨L,A,e,he,fun i d hd => mem_filter.mpr ⟨mem_univ i,d,hd⟩⟩

namespace RegularIndex
variable (X : C.RegularIndex)

def single (s : X.sites) := X.entry s.val

theorem single_inj : Function.Injective X.single :=
  fun _ _ he => Subtype.ext (X.entry.injective he)

theorem edge_inj (h : IsFeasible (triangles G) F) : Function.Injective X.edge := by
  intro s t he
  apply X.single_inj
  have hm : X.edge s ∈ X.single t := he.symm ▸ (X.site t).mem
  exact singleton_injective (h.owner (X.site s).single (X.site t).single
    (by simpa [single] using (X.site s).mem : X.edge s ∈ support {X.single s}) (by simpa [single] using hm))

theorem core_mem (s : X.sites) : X.edge s ∈ core F :=
  mem_biUnion.mpr ⟨_,(X.site s).single,by simpa using (X.site s).mem⟩

theorem complete (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (A : C.RegularSite S e) : ∃ s, X.single s = S ∧ X.edge s = e := by
  obtain ⟨i,rfl⟩ := (X.mem _).mp A.single
  let s : X.sites := ⟨i,X.all i e A⟩
  exact ⟨s,rfl,(X.site s).unused.unique h hi A.unused A.single (X.site s).mem A.mem⟩

def omissions := univ.image X.edge

theorem lengths (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) :
    C.LengthSelection X.omissions := by
  have U (e) (he : e ∈ X.omissions) : C.UnusedChoice e := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp he
    exact (X.site s).unused
  refine ⟨fun e he => .inl (U e he),?_⟩
  rintro e he _ _ _ ⟨a,b,x,u,rfl,_,A⟩ _
  exact False.elim (A.lengths.no_unused h hi (by simp [tri] : s(a,b) ∈ tri a b x) (U _ he))

end RegularIndex
end ColorPlan
end Tuza
