import Tuza.MultipleFamily

/-! # Conditions needed only at the boundary of a family of multiple sites (§16) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


include h in
theorem basic_other (ht : X.HasBasic i T) (hp : SinglePartner F (X.entry i) T) :
    ∃ j, j ≠ i ∧ X.HasBasic j T := by
  obtain ⟨S,hS,he,hU⟩ := hp
  obtain ⟨j,rfl⟩ := (X.mem _).mp hS
  have hji : j ≠ i := fun hs => he (congrArg X.entry hs)
  obtain ⟨f,hf,ht⟩ := ht
  obtain ⟨ht,p,_,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨g,hg,hg'⟩ := not_disjoint_iff.mp hU
  rw [mem_insert,mem_insert,mem_singleton] at hg
  have heq : g = p := (hg.resolve_left fun hh => hji (X.away h (hh ▸ hg') hf)).resolve_right
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub hS hg')) hr)
  exact ⟨j,hji,p,heq ▸ hg',C.mem_basicTriangles.mpr ⟨ht,_,C.single_nonbase h.feasible
    (X.entry_single i) hf,r,hr,insert_comm ..⟩⟩

namespace MultipleRow
variable {X : C.RegularIndex} (A : X.MultipleRow i)

theorem local_of_basic (ht : X.HasBasic i T) : T ∈ A.localContacts := by
  obtain ⟨f,hf,ht⟩ := ht
  rw [A.atSite,book_sides,mem_insert,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl
  · exact (notMem_empty _ (A.sizes.gap ▸ ht)).elim
  · exact mem_union_right _ ht
  exact mem_union_left _ ht

include h hinj in
theorem demand_partner (ht : T ∈ A.demands) : SinglePartner F (X.entry i) T := by
  unfold demands at ht
  split_ifs at ht with hh hl
  · exact A.haveLong h ht
  · rcases mem_union.mp ht with ht|ht
    · exact A.haveLong h ht
    have hs : C.OnlySingles (tri A.a A.b A.d) A.short := by
      refine (A.sizes.short_kind h).resolve_right ?_
      rintro ⟨p,r,H,hp⟩
      unfold Linked long at hl
      rw [←card_exteriorOptions A.sizes.single (A.sizes.arms h).1,
        A.sizes.spoke_no_outer h hinj H hp,card_empty] at hl
      omega
    rw [A.atSite]
    exact hs T ht
  exact (notMem_empty _ ht).elim

end MultipleRow

namespace MultipleFamily
variable {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}
    (A : X.MultipleFamily B) {i j : B} (M : Contract C)

def Boundary : Prop :=
  ∀ i : B, ∀ T ∈ (A.row i).demands, ∀ j ∉ B, X.HasBasic j T →
    X.ToRegular i T ∨ X.SponsoredHead D (A.contract M) T

include h hinj in
theorem end_cover (hB : B ⊆ X.outsiders D) (hb : A.Boundary D M)
    (ht : T ∈ (A.row i).demands) (hn : T ∉ A.incoming i) :
    X.ToRegular i T ∨ X.SponsoredHead D (A.contract M) T := by
  obtain ⟨j,hj,hT⟩ := X.basic_other h ((A.row i).basic_at h ((A.row i).demand_at ht))
    ((A.row i).demand_partner h hinj ht)
  by_cases hj' : j ∈ B
  case neg => exact hb i T ht j hj' hT
  let l : B := ⟨j,hj'⟩
  have hli : l ≠ i := fun he => hj (congrArg Subtype.val he)
  have hu := (A.row l).local_of_basic hT
  rw [(A.row l).partition,mem_union,mem_union] at hu
  rcases hu with (hR|hD)|hF
  · exact (hn (A.in_iff.mpr ⟨l,hli,hR,ht⟩)).elim
  · exact (disjoint_left.mp ((A.row l).exclusive h hinj (A.row i) hj) hD ht).elim
  exact .inr fun w s c => ⟨l,hB l.property,(A.contract_in M l w s true c T).mpr ⟨rfl,.inr hF⟩⟩

include h hinj in
theorem holds (hB : B ⊆ X.outsiders D) (hb : A.Boundary D M)
    (hf : C.basicTriangles f ⊆ (A.row i).demands) :
    X.holdsOthers D (A.contract M) i f := by
  intro T ht hn
  refine A.end_cover h hinj D M hB hb (hf ht) ?_
  intro hT
  let w : JointDraw V := Classical.arbitrary _
  let s : Draw (ContactIndex V) := Classical.arbitrary _
  let c : V → Bool := fun _ => false
  exact hn (mem_filter.mpr ⟨ht,w,s,c,(A.contract_in M i w s true c T).mpr ⟨rfl,.inl hT⟩⟩)

end MultipleFamily
end RegularIndex
end
end Tuza.ColorPlan
