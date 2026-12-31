import Tuza.Direct22Listed

/-! ## §22. Summing the purchases before charging any transfers -/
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

def pre (w : JointDraw V) (s : Coin V) := MarkBuy.pack (fun i => (B.row i).pre w s)
def x (w : JointDraw V) (s : Coin V) : C.MarkTally :=
  fun b σ c => ∑ i, (B.row i).u w s b σ c
def post (w : JointDraw V) (s : Coin V) : C.MarkBuy :=
  fun b σ c => (MarkBuy.pack (fun i => (B.row i).post w s)) b σ c ∪ B.buy b σ c
def y (w : JointDraw V) (s : Coin V) : C.MarkTally :=
  fun b σ c => (∑ i, (B.row i).z w s b σ c) + B.u b σ c

theorem before (w : JointDraw V) (s : Coin V) :
    C.MarkBound (B.pre w s) (B.x w s) 21 (6 * L.other.card) := by
  unfold pre List22.x
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] using
    MarkBound.pack (Y := fun i => (B.row i).pre w s)
      (u := fun i => (B.row i).u w s) (fun i => (B.row i).before w s)

theorem after (w : JointDraw V) (s : Coin V) :
    C.MarkBound (B.post w s) (B.y w s) 21 (6 * L.other.card + 3/2 * L.repeated.card) := by
  have hh := MarkBound.pack (Y := fun i => (B.row i).post w s)
    (u := fun i => (B.row i).z w s) (fun i => (B.row i).after w s)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] at hh
  exact hh.union B.bound

theorem sub (i : L.other) {w : JointDraw V} {s : Coin V} :
    (B.row i).pre w s b σ c ⊆ B.pre w s b σ c :=
  subset_biUnion_of_mem (fun j => (B.row j).pre w s b σ c) (mem_univ i)

theorem sub' (i : L.other) {w : JointDraw V} {s : Coin V} :
    (B.row i).post w s b σ c ⊆ B.post w s b σ c :=
  (subset_biUnion_of_mem (fun j => (B.row j).post w s b σ c) (mem_univ i)).trans subset_union_left

theorem counted :
    (𝔼 w, 𝔼 s, (C.tallyWeight (B.x w s) + C.tallyWeight (B.y w s))) +
      ((∑ i, (B.site R₀ i).fee : ℚ) : ℝ) - R₀.fees -
      ((∑ i, (L.front i).ticket.fee : ℚ) : ℝ) ≤ (∑ i, q i) + 86 * L.repeated.card := by
  have hh := sum_le_sum (s := univ) (fun i _ => (B.row i).cost)
  simp only [sum_add_distrib,expect_add_distrib] at hh
  have hp := B.price
  rw [B.fees,Rat.cast_sum,Rat.cast_sum]
  rw [Rat.cast_sum] at hp
  unfold List22.x List22.y
  simp only [C.tally_add,C.tally_sum,expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  linarith only [hp,hh]

theorem rules (w : JointDraw V) (s : Coin V) (i : L.sites) (j : (B.site R₀ i).contacts)
    (hj : ((B.site R₀ i).request j).role = .both) :
    ((B.site R₀ i).request j).local18 (B.pre w s) := by
  by_cases ha : i.val ∈ C.scarceSites
  · revert j
    rw [R₀.stored (B.stores R₀) i ha]
    intro j hj
    rw [R₀.light] at hj
    contradiction
  by_cases ho : i.val ∈ L.other
  · have hu : B.site R₀ i = (B.row ⟨_,ho⟩).site := B.stored R₀ ⟨_,ho⟩
    revert j
    rw [hu]
    exact (B.row _).rule w s _ (fun _ _ => B.sub _)
  rw [B.other R₀ i ha ho] at hj
  contradiction

end List22
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
