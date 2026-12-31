import Tuza.Direct19Permission

/-! ## §19. Counting transfers by triangles instead of senders -/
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

variable (L : Groups X)
def leftAsk := univ.filter fun i : L.gz =>
  (L.front i).solo = false ∧ (L.front i).firstT ∉ L.batch.requests
def rightAsk := univ.filter fun i : L.gz => (L.front i).secondT ∉ L.batch.requests
def Dset := (L.batch.unmatched L.front).image L.batch.request
def Lset := L.leftAsk.image fun i => (L.front i).firstT
def Rset := L.rightAsk.image fun i => (L.front i).secondT

theorem sent_iff : L.sent T ↔ T ∈ L.Dset ∪ (L.Lset ∪ L.Rset) := by
  constructor
  · rintro ⟨S,m,H⟩
    cases H with
    | prime i hi' => exact mem_union_left _ (mem_image_of_mem _ hi')
    | left i hs hm => exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _
        (show i ∈ L.leftAsk from mem_filter.mpr ⟨mem_univ _,hs,hm⟩)))
    | right i hm => exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _
        (show i ∈ L.rightAsk from mem_filter.mpr ⟨mem_univ _,hm⟩)))
  simp only [Dset,Lset,Rset,mem_union,mem_image,leftAsk,rightAsk,mem_filter]
  rintro (⟨i,hi',rfl⟩|⟨i,⟨_,hs,hm⟩,rfl⟩|⟨i,⟨_,hm⟩,rfl⟩)
  · exact ⟨_,_,.prime i hi'⟩
  · exact ⟨_,_,.left i hs hm⟩
  · exact ⟨_,_,.right i hm⟩

theorem sending_distinct (h : IsOptimal (triangles G) F) :
    Disjoint L.Dset (L.Lset ∪ L.Rset) ∧ Disjoint L.Lset L.Rset := by
  constructor
  · refine disjoint_left.mpr fun T ht hm => ?_
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
    apply (mem_filter.mp hi').2
    rcases mem_union.mp hm with hh|hh <;> obtain ⟨j,_,he⟩ := mem_image.mp hh
    · exact ⟨j,.inl he.symm⟩
    exact ⟨j,.inr he.symm⟩
  refine disjoint_left.mpr fun T ht hm => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  have hh := unique_site L.front L.injective i j (.inl rfl) (.inr he.symm)
  subst j
  exact (L.front i).different h he.symm

variable (N : Edges V → Tuza.Requests.Neighbor)
theorem grant_eq (h : IsOptimal (triangles G) F) {m : Mode} (H : L.Sends S T m) :
    L.grant N T = (m.rule (N T)).transfer := by
  rw [grant,ite_eq_left (show L.sent T from ⟨_,_,H⟩),H.how_eq h]

theorem credit_eq (h : IsOptimal (triangles G) F) : L.credit N = ((∑ T, L.grant N T : ℚ) : ℝ) := by
  obtain ⟨hd,he⟩ := L.sending_distinct h
  have hu : (univ.filter fun T => L.sent T) = L.Dset ∪ (L.Lset ∪ L.Rset) := by
    ext T
    simp [L.sent_iff]
  have hl : Function.Injective (fun i : L.gz => (L.front i).firstT) :=
    fun i j hij => unique_site L.front L.injective i j (.inl rfl) (.inl hij)
  have hr : Function.Injective (fun i : L.gz => (L.front i).secondT) :=
    fun i j hij => unique_site L.front L.injective i j (.inr rfl) (.inr hij)
  have hk : Set.InjOn L.batch.request ↑(L.batch.unmatched L.front) :=
    L.batch.distinct_requests.mono (filter_subset _ _)
  rw [←sum_subset (subset_univ _) (f := L.grant N)
      (fun T _ (ht : T ∉ univ.filter L.sent) => by simp [grant,show ¬ L.sent T by simpa using ht]),
    hu,sum_union hd,sum_union he,Dset,Lset,Rset,
    sum_image hk,sum_image hl.injOn,
    sum_image hr.injOn,credit,Rat.cast_add]
  congr 1
  · exact congrArg Rat.cast (sum_congr rfl fun i hi' => (L.grant_eq N h (.prime i hi')).symm)
  apply congrArg Rat.cast
  unfold outgoing Front.debit
  rw [sum_add_distrib,leftAsk,rightAsk,sum_filter,sum_filter]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [L.firstRule_eq]
    split
    · rename_i hh
      exact (L.grant_eq N h (.left i hh.1 hh.2)).symm
    rfl
  refine sum_congr rfl fun i _ => ?_
  rw [L.secondRule_eq]
  split
  · rename_i hh
    exact (L.grant_eq N h (.right i hh)).symm
  rfl

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
