import Tuza.Direct22List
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
namespace Groups
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}
namespace List22
variable (B : List22 L K O q) (R₀ : Direct20.Book D₀ h K P)

def idx (L : Groups X) (i : L.other) : L.sites :=
  ⟨_,mem_union_left _ (mem_union_left _ (mem_union_right _ i.property))⟩

theorem stored (i : L.other) :
    B.site R₀ (idx L i) = (B.row i).site := by
  have hh := disjoint_right.mp L.split₁ i.property
  simp [site,idx,sites,splice,i.property,hh,ticket]

theorem other (i : L.sites) (hi : i.val ∉ C.scarceSites)
    (ho : i.val ∉ L.other) (j : (B.site R₀ i).contacts) :
    ((B.site R₀ i).request j).role = .late := by
  have hu : i.val ∉ C.scarceSites ∪ L.other := by simp [hi,ho]
  by_cases hm : i.val ∈ L.repeated
  · have he : B.site R₀ i = B.late ⟨_,hm⟩ := by
      exact (splice_left _ _ (⟨i.val,mem_union_right _ hm⟩ : ↥(C.scarceSites ∪ L.other ∪ L.repeated))).trans
        (splice_right _ _ L.split₂ ⟨_,hm⟩)
    revert j
    rw [he]
    exact B.roles _
  have hg : i.val ∈ L.gz :=
    (mem_union.mp i.property).resolve_left (fun hh => (mem_union.mp hh).elim hu hm)
  have he : B.site R₀ i = (L.front ⟨_,hg⟩).ticket := splice_right _ _ L.split₃ ⟨_,hg⟩
  revert j
  rw [he]
  exact fun j => ((L.front _).late j).1

theorem fronts_due (i : L.gz) T b c (ht : (L.front i).ticket.Due T b c) :
    ∃ j, (B.site R₀ j).Due T b c :=
  splice_due_right _ (fun i => (L.front i).ticket) L.split₃ (i := i) ht

theorem group_due (i : L.repeated) T b c (ht : (B.late i).Due T b c) :
    ∃ j, (B.site R₀ j).Due T b c := by
  obtain ⟨j,hj⟩ := splice_due_right (splice R₀.tickets B.ticket) B.late L.split₂ ht
  exact splice_due_left _ _ hj

variable (Z : L.batch.Setup h (B.site R₀))
theorem located (k : L.batch.Index (B.site R₀)) (hk : (Z.A.row k).role = .both)
    {W : Edges V} (hW : {W} ∈ F) (he : (Z.A.row k).demand ∈ W) :
    ∃ hW' : W ∈ L.other, ∃ j, Z.A.row k = ((B.row ⟨_,hW'⟩).site.request j) := by
  rcases k with i|⟨i,j⟩
  · rw [Z.first,(L.batch.use_spec h i).2.2.1] at hk
    contradiction
  rw [Z.other] at hk he ⊢
  have hw := singleton_injective (h.feasible.owner (B.site R₀ i).single hW
    (show ((B.site R₀ i).request j).demand ∈ support {i.val} by simpa using (B.site R₀ i).demand j)
    (by simpa using he))
  subst W
  have hn : i.val ∉ C.scarceSites := by
    intro hh
    have hu := R₀.stored (B.stores R₀) i hh
    revert j
    rw [hu]
    intro j hj
    rw [R₀.light] at hj
    contradiction
  have ho : i.val ∈ L.other := by
    by_contra hh
    rw [B.other R₀ i hn hh] at hk
    contradiction
  refine ⟨ho,?_⟩
  have hu : B.site R₀ i = (B.row ⟨_,ho⟩).site := B.stored R₀ ⟨_,ho⟩
  revert j
  rw [hu]
  exact fun j _ _ => ⟨j,rfl⟩

theorem listed (i : L.other) : Listed Z.A (B.row i).site := by
  constructor
  · have he := B.stored R₀ i
    rw [←he]
    exact fun j => ⟨.inr ⟨_,j⟩,Z.other (idx L i) j⟩
  · intro k hk he
    obtain ⟨_,j,hj⟩ := B.located R₀ Z k hk (B.row i).site.single he
    exact ⟨j,hj⟩
  intro k hk W hW he
  obtain ⟨hm,_⟩ := B.located R₀ Z k hk (R₀.tickets ⟨W,hW⟩).single he
  exact disjoint_left.mp L.split₁ hW hm

end List22
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
