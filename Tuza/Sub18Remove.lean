import Tuza.Sub18Execution

/-! # Removing exceptional singles leaves all paired requests unchanged -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} {B : WeakBatch K} {h : IsOptimal (triangles G) F}
    {E : C.PrimeBatch J} {ι : Type*} [Fintype ι] {N : ι → C.Nomination}
    {A : C.TicketSheet (B.Line J ι)} {I : Type*} [Fintype I]

namespace RestrictedCohort
variable {S : B.Schema h E N A} (H : RestrictedCohort S I)

def senders : Finset J := H.bad.image Subtype.val
def recipients : Finset C.scarceSites := univ.image fun i : H.bad => (H.receipt i).dest
def bases : Finset C.release := univ.image fun i : H.bad => (H.sender i).book

theorem counts :
    H.senders.card = H.bad.card ∧ H.recipients.card = H.bad.card ∧ H.bases.card = H.bad.card := by
  simp only [senders,recipients,bases,card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ H.targets,card_image_of_injective _ H.books,card_univ,Fintype.card_coe]
  simp

theorem unpaired : H.senders ⊆ E.singlesLeft := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact i.property

theorem kept (i : J) (hp : E.request i ∈ E.pairs) : i ∈ H.sendersᶜ :=
  mem_compl.mpr fun hi => (mem_filter.mp (H.unpaired hi)).2 hp

def rest : C.PrimeBatch (↥H.sendersᶜ) where
  single i := E.single i
  unique := fun _ _ he => Subtype.ext (E.unique he)
  request i := E.request i
  contact i := E.contact i
  long i := E.long i
  short i := E.short i
  shared i := E.shared i
  rule i := E.rule i
  different i := E.different i

private theorem two_entries {X : Type*} [Fintype X] (R : C.PrimeBatch X) (T : Edges V) :
    T ∈ R.pairs ↔ ∃ i j, i ≠ j ∧ R.request i = T ∧ R.request j = T := by
  constructor
  · exact fun ht => (mem_filter.mp ht).2
  rintro ⟨i,j,hn,hi,hj⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,hi⟩,i,j,hn,hi,hj⟩

theorem unaffected : H.rest.pairs = E.pairs := by
  ext T
  constructor
  · intro ht
    obtain ⟨i,j,hn,hi,hj⟩ := (two_entries H.rest T).mp ht
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i.val,mem_univ _,hi⟩,
      i.val,j.val,fun he => hn (Subtype.ext he),hi,hj⟩
  intro ht
  obtain ⟨i,j,hn,hi,hj⟩ := (mem_filter.mp ht).2
  let u : ↥H.sendersᶜ := ⟨i,H.kept i (hi.symm ▸ ht)⟩
  let v : ↥H.sendersᶜ := ⟨j,H.kept j (hj.symm ▸ ht)⟩
  exact (two_entries H.rest T).mpr ⟨u,v,fun he => hn (congrArg Subtype.val he),hi,hj⟩

theorem singles : H.rest.singlesLeft.image Subtype.val = E.singlesLeft \ H.senders := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [PrimeBatch.singlesLeft,H.unaffected] at hj
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,mem_compl.mp j.property⟩
  intro hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  refine mem_image.mpr ⟨⟨i,mem_compl.mpr hn⟩,?_,rfl⟩
  rw [PrimeBatch.singlesLeft,H.unaffected]
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan

