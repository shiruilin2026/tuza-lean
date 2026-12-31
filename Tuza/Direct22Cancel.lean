import Tuza.Direct22Missed
import Tuza.Direct20WireSelect

/-! ## §§18–22. Cancellation at the sole priority recipients

The transfer of twelve and the price of the recipient leave the ledger
together. The resulting budget does not depend on the labels of the
ticket sheet or the set of exceptional C recipients. -/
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

variable (L : Groups X) (N : Edges V → Tuza.Requests.Neighbor)
    (O : L.other → Omission V)

def credit : ℝ :=
  ((Batch.Setup.forwards (L.batch.unmatched L.front) (L.N₀ N) : ℚ) : ℝ) +
    outgoing L.front L.batch.requests (L.N₁ N) (L.N₂ N)

def remaining (w : JointDraw V) (s : Coin V) (b : Bool) (T : Edges V) : Prop :=
  ∀ i ∈ late X, ∀ e k, C.Incidence (X.entry i) T e k →
    (¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F) → L.missed19 O N w s b (X.entry i) T

def ready (W : Wire X) (h : IsOptimal (triangles G) F) :=
  (∀ j ∈ L.batch.unmatched L.front, Nonempty (Call X (L.batch.request j)) →
      L.batch.request j ∈ W.U) ∧
  (∀ T, Nonempty (Call X T) → N T = W.neighbor h T) ∧
  (∀ j ∈ L.batch.unmatched L.front, ¬ Nonempty (Call X (L.batch.request j)) →
     N (L.batch.request j) ≠ .priorityC false ∧
     ∀ Z : Draft19.Batch.Link C, Z.source = L.batch.single j → Z.contact = L.batch.request j →
       needsE (N (L.batch.request j)) → ∀ k, C.BasicKey Z.other k → k = Z.red)

variable {P' : ∀ i : L.sites, C.TicketSite i.val}
    (Z : L.batch.Setup h P') (W₀ : Wire X)
    (A₀ : Z.Affected W₀.Y W₀.reds)

theorem select (hr : L.ready N W₀ h) :
    ∃ A₀ : Z.Affected W₀.Y W₀.reds, A₀.senders ⊆ L.batch.unmatched L.front ∧
      (∀ i ∈ A₀.senders, L.N₀ N i = .priorityC false) ∧
      ∀ i ∈ A₀.left L.front, Z.ordinary19 i (L.N₀ N i) := by
  have ht (i : L.primes) : ∃ j ∈ late X, X.entry j = L.batch.single i := by
    apply mem_image.mp
    rw [L.total]
    exact mem_union_left _ i.property
  obtain ⟨A,ha,hp,hq⟩ := W₀.select19 h Z (L.batch.unmatched L.front)
    (filter_subset _ _) (fun i _ => ht i) hr.1
  refine ⟨A,ha,?_,?_⟩
  · intro i hi'
    have he := (hp i hi').1
    obtain ⟨z,_⟩ := W₀.sole_call h he
    exact (hr.2.1 _ ⟨z⟩).trans he
  intro i hi'
  by_cases hc : Nonempty (Call X (L.batch.request i))
  · rw [N₀,hr.2.1 _ hc]
    exact hq i hi'
  have hm : i ∈ L.batch.unmatched L.front := @Finset.sdiff_subset _ (Classical.decEq _) _ _ _ hi'
  exact fun _ => hr.2.2 i hm hc

theorem cancelled (ha : A₀.senders ⊆ L.batch.unmatched L.front)
    (hp : ∀ i ∈ A₀.senders, L.N₀ N i = .priorityC false) :
    (W₀.policy h).openPrice ((W₀.policy h).exempt A₀) + L.credit N =
      (W₀.policy h).price + (Batch.Setup.forwards (A₀.left L.front) (L.N₀ N) : ℝ) +
        outgoing L.front L.batch.requests (L.N₁ N) (L.N₂ N) := by
  have hq := (W₀.policy h).openPrice_eq ((W₀.policy h).approved A₀)
  rw [(W₀.policy h).exempt_count A₀] at hq
  have ha' : Batch.Setup.forwards (A₀.left L.front) (L.N₀ N) +
      12 * A₀.senders.card = Batch.Setup.forwards (L.batch.unmatched L.front) (L.N₀ N) := by
    have hv : Batch.Setup.forwards A₀.senders (L.N₀ N) = 12 * A₀.senders.card := by
      unfold Batch.Setup.forwards
      rw [sum_congr rfl (g := fun _ => (12 : ℚ)) (fun i hi' => by rw [hp i hi']; rfl),
        sum_const,nsmul_eq_mul,mul_comm]
    rw [←hv]
    let : DecidableEq (↥L.primes) := Classical.decEq _
    exact sum_sdiff (f := fun i => (restricted (L.N₀ N i)).transfer) ha
  unfold credit
  rw [←ha',Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  linarith only [hq]

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
