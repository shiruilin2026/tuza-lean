import Tuza.Direct17Single
import Tuza.Direct20Finish

/-! ## §22. Grouping G and Z before attaching the other buyers

The four disjoint sets are the D′ senders, the repeated reds, the
unpaired G and Z singles, and the remaining rows. The scarce sites
are outside these four sets. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19

structure Groups (X : C.RegularIndex) where
  primes : Finset (Edges V)
  repeated : Finset (Edges V)
  gz : Finset (Edges V)
  other : Finset (Edges V)
  client : ∀ i : primes, Draft19.Client C i.val
  partners : ∀ i : primes, SinglePartner F i.val (client i).request
  joint : LatePair.Account C repeated
  red : Edges V → Sym2 V
  front : ∀ i : gz, Draft19.Front C i.val (red i.val)
  injective : Set.InjOn red ↑gz
  total : (late X).image X.entry = primes ∪ (other ∪ repeated ∪ gz)
  hd : Disjoint primes (other ∪ repeated ∪ gz)
  ha : Disjoint other repeated
  hb : Disjoint (other ∪ repeated) gz

namespace Groups
variable (L : Groups X)

def batch : Draft19.Batch C L.primes := ⟨Subtype.val,Subtype.val_injective,L.client⟩
def sites := C.scarceSites ∪ L.other ∪ L.repeated ∪ L.gz

theorem late_only (i : Fin (singleCount F)) :
    i ∈ late X ↔ X.entry i ∈ L.primes ∪ (L.other ∪ L.repeated ∪ L.gz) := by
  rw [←L.total]; simp

theorem separated :
    Disjoint C.scarceSites (L.primes ∪ (L.other ∪ L.repeated ∪ L.gz)) := by
  rw [←L.total]
  refine disjoint_left.mpr ?_
  intro S hs hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  apply (mem_sdiff.mp hi).2
  rw [in_team,X.main_eq]
  exact mem_union_right _ hs

theorem off (i : L.primes) : L.batch.single i ∉ L.sites := by
  have h₁ := disjoint_left.mp L.hd i.property
  have h₂ := disjoint_right.mp L.separated (mem_union_left _ i.property)
  simp only [sites,mem_union,batch] at *
  tauto

theorem split₁ : Disjoint C.scarceSites L.other :=
  L.separated.mono_right ((subset_union_left.trans subset_union_left).trans subset_union_right)

theorem split₂ : Disjoint (C.scarceSites ∪ L.other) L.repeated :=
  disjoint_union_left.mpr ⟨L.separated.mono_right
    ((subset_union_right.trans subset_union_left).trans subset_union_right),L.ha⟩

theorem split₃ : Disjoint (C.scarceSites ∪ L.other ∪ L.repeated) L.gz := by
  rw [union_assoc]
  exact disjoint_union_left.mpr ⟨L.separated.mono_right (subset_union_right.trans subset_union_right),L.hb⟩

theorem counts : (late X).card = L.primes.card + (L.other.card + L.repeated.card + L.gz.card) := by
  rw [←card_image_of_injective _ X.entry.injective,L.total,card_union_of_disjoint L.hd,
    card_union_of_disjoint L.hb,card_union_of_disjoint L.ha]

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
