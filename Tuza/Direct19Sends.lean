import Tuza.Direct22Target

/-! ## §19. The unique sending end on a common short contact -/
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

inductive Mode
  | prime
  | usual
  | last
  deriving DecidableEq

def Mode.rule (m : Mode) (N : Tuza.Requests.Neighbor) : Tuza.Requests.Rule :=
  match m with
  | .prime => restricted N
  | .usual => routine N
  | .last => Tuza.Requests.remaining N

def leftMode (L : Groups X) (i : L.gz) : Mode :=
  if (L.front i).secondT ∈ L.batch.requests then .last else .usual

def rightMode (L : Groups X) (i : L.gz) : Mode :=
  if (L.front i).solo then .usual
    else if (L.front i).firstT ∈ L.batch.requests then .last else .usual

inductive Sends (L : Groups X) : Edges V → Edges V → Mode → Prop
  | prime (i : L.primes) (hm : i ∈ L.batch.unmatched L.front) :
      Sends L i.val (L.batch.request i) .prime
  | left (i : L.gz) (hs : (L.front i).solo = false)
      (hm : (L.front i).firstT ∉ L.batch.requests) :
      Sends L i.val (L.front i).firstT (L.leftMode i)
  | right (i : L.gz) (hm : (L.front i).secondT ∉ L.batch.requests) :
      Sends L i.val (L.front i).secondT (L.rightMode i)

variable {m₁ m₂ : Mode}
theorem Sends.view (H : L.Sends S T m₁) :
    (∃ i : L.primes, i ∈ L.batch.unmatched L.front ∧ i.val = S ∧ T = L.batch.request i ∧
      m₁ = .prime) ∨
    ∃ i : L.gz, i.val = S ∧ (T = (L.front i).firstT ∧ m₁ = L.leftMode i ∨
      T = (L.front i).secondT ∧ m₁ = L.rightMode i) := by
  cases H with
  | prime i hm => exact .inl ⟨i,hm,rfl,rfl,rfl⟩
  | left i => exact .inr ⟨i,rfl,.inl ⟨rfl,rfl⟩⟩
  | right i => exact .inr ⟨i,rfl,.inr ⟨rfl,rfl⟩⟩

theorem Sends.link (h : IsOptimal (triangles G) F) (H : L.Sends S T m₁) :
    ∃ Z : Batch.Link C, Z.source = S ∧ Z.contact = T := by
  cases H with
  | prime i => exact L.batch.link_exists h i (L.partners i)
  | left i hs =>
    obtain ⟨_,J⟩ := (L.front i).wantsLeft hs
    exact ⟨⟨_,_,_,_,_,J⟩,rfl,rfl⟩
  | right i =>
    obtain ⟨_,J⟩ := (L.front i).wantsRight
    exact ⟨⟨_,_,_,_,_,J⟩,rfl,rfl⟩


theorem Sends.unique (h : IsOptimal (triangles G) F)
    (H : L.Sends S T m₁) (H' : L.Sends R T m₂) : S = R ∧ m₁ = m₂ := by
  rcases H.view with ⟨i,hi,rfl,ht,rfl⟩|⟨i,rfl,hm⟩ <;>
    rcases H'.view with ⟨j,hj,rfl,hu,rfl⟩|⟨j,rfl,hn⟩
  · have he := L.batch.distinct_requests (mem_filter.mp hi).1 (mem_filter.mp hj).1 (ht.symm.trans hu)
    exact ⟨congrArg Subtype.val he,rfl⟩
  · apply False.elim ((mem_filter.mp hi).2 _)
    exact ⟨j,ht ▸ hn.imp And.left And.left⟩
  · apply False.elim ((mem_filter.mp hj).2 _)
    exact ⟨i,hu ▸ hm.imp And.left And.left⟩
  have he : i = j := unique_site L.front L.injective i j (T := T)
    (hm.imp And.left And.left) (hn.imp And.left And.left)
  subst j
  refine ⟨rfl,?_⟩
  rcases hm with ⟨ha,rfl⟩|⟨ha,rfl⟩ <;> rcases hn with ⟨hb,rfl⟩|⟨hb,rfl⟩
  · rfl
  · exact ((L.front i).different h (ha.symm.trans hb)).elim
  · exact ((L.front i).different h (hb.symm.trans ha)).elim
  · rfl

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
