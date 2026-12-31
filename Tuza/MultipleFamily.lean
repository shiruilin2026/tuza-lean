import Tuza.MultipleGraph

/-! # Balancing the 9.75 transfers inside a family of multiple sites (§16) -/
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


structure MultipleFamily (B : Finset (Fin (singleCount F))) where
  row : ∀ i : B, X.MultipleRow i

namespace MultipleFamily
variable {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}
    (A : X.MultipleFamily B) {i j : B} (M : Contract C)

def links (i j : B) : Finset (Edges V) :=
  if i = j then ∅ else (A.row i).requests ∩ (A.row j).demands

def incoming (i : B) : Finset (Edges V) := univ.biUnion fun j => A.links j i
def outgoing (i : B) : Finset (Edges V) := univ.biUnion (A.links i)
def netPrice (i : B) : ℝ := 86 + (39/4) * (A.incoming i).card - (39/4) * (A.outgoing i).card

def duties (i : B) (b : Bool) (T : Edges V) : Prop :=
  b = true ∧ (T ∈ A.incoming i ∨ T ∈ (A.row i).free)

def contract : Contract C := fun i w s b c T =>
  if hi : i ∈ B then A.duties ⟨i,hi⟩ b T else M i w s b c T

theorem contract_in (i : B) (w s b c) (T : Edges V) :
    A.contract M i w s b c T ↔ A.duties i b T := by
  rw [contract,dite_eq_left i.property]

theorem contract_out {i : Fin (singleCount F)} (hi : i ∉ B) (w s b c) (T : Edges V) :
    A.contract M i w s b c T ↔ M i w s b c T := by
  rw [contract,dite_eq_right hi]

theorem link_iff :
    T ∈ A.links i j ↔ i ≠ j ∧ T ∈ (A.row i).requests ∧ T ∈ (A.row j).demands := by
  by_cases he : i = j <;> simp [links,he]

theorem in_iff :
    T ∈ A.incoming i ↔ ∃ j : B, j ≠ i ∧ T ∈ (A.row j).requests ∧ T ∈ (A.row i).demands := by
  simp only [incoming,mem_biUnion,mem_univ,true_and,A.link_iff]

theorem out_iff :
    T ∈ A.outgoing i ↔ ∃ j : B, i ≠ j ∧ T ∈ (A.row i).requests ∧ T ∈ (A.row j).demands := by
  simp only [outgoing,mem_biUnion,mem_univ,true_and,A.link_iff]

theorem incoming_sub (i : B) : A.incoming i ⊆ (A.row i).demands := by
  intro T ht
  obtain ⟨_,_,_,hh⟩ := A.in_iff.mp ht
  exact hh

theorem outgoing_sub (i : B) : A.outgoing i ⊆ (A.row i).requests := by
  intro T ht
  obtain ⟨_,_,hh,_⟩ := A.out_iff.mp ht
  exact hh

theorem outgoing_paid (hB : B ⊆ X.outsiders D) (ht : T ∈ A.outgoing i) :
    X.SponsoredHead D (A.contract M) T := by
  obtain ⟨j,hij,h1,h2⟩ := A.out_iff.mp ht
  exact fun w s c => ⟨j,hB j.property,(A.contract_in M j w s true c T).mpr
    ⟨rfl,.inl (A.in_iff.mpr ⟨i,hij,h1,h2⟩)⟩⟩

include h hinj in
theorem outgoing_transfer (ht : T ∈ A.outgoing i) : C.TransferAt (X.entry i) T := by
  obtain ⟨j,hij,h1,h2⟩ := A.out_iff.mp ht
  exact (A.row j).pays_for h hinj (A.row i) (fun h => hij (Subtype.ext h.symm))
    h2 ((A.row i).request_at h1)

include h
theorem incoming_count (i : B) : (A.incoming i).card = ∑ j : B, (A.links j i).card := by
  refine card_biUnion ?_
  intro j _ k _ hjk
  refine disjoint_left.mpr fun T ht hu => hjk (Subtype.ext ?_)
  obtain ⟨hji,h1,h2⟩ := A.link_iff.mp ht
  obtain ⟨hki,h3,_⟩ := A.link_iff.mp hu
  exact X.basic_unique h (fun h => hji (Subtype.ext h.symm)) (fun h => hki (Subtype.ext h.symm))
    ((A.row i).basic_at h ((A.row i).demand_at h2))
    ((A.row j).basic_at h ((A.row j).request_at h1))
    ((A.row k).basic_at h ((A.row k).request_at h3))

theorem outgoing_count (i : B) : (A.outgoing i).card = ∑ j : B, (A.links i j).card := by
  refine card_biUnion ?_
  intro j _ k _ hjk
  refine disjoint_left.mpr fun T ht hu => hjk (Subtype.ext ?_)
  obtain ⟨hij,h1,h2⟩ := A.link_iff.mp ht
  obtain ⟨hik,_,h3⟩ := A.link_iff.mp hu
  exact X.basic_unique h (fun h => hij (Subtype.ext h)) (fun h => hik (Subtype.ext h))
    ((A.row i).basic_at h ((A.row i).request_at h1))
    ((A.row j).basic_at h ((A.row j).demand_at h2))
    ((A.row k).basic_at h ((A.row k).demand_at h3))

theorem total : ∑ i : B, A.netPrice i = 86 * (B.card : ℝ) := by
  have hsum : ∑ i : B, (A.incoming i).card = ∑ i : B, (A.outgoing i).card := by
    simp_rw [A.incoming_count h,A.outgoing_count h]
    rw [sum_comm]
  simp only [netPrice,sum_sub_distrib,sum_add_distrib,←mul_sum,←Nat.cast_sum,hsum,
    sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  ring

end MultipleFamily
end RegularIndex
end
end Tuza.ColorPlan
