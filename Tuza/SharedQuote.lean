import Tuza.Unified21Boundary
import Tuza.Unified19Witness

/-! # Pooling before charging the K recipients -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex

def Quote (X : C.RegularIndex) (E : Finset (Edges V)) (δ : ℝ)
    (I : Type*) [Fintype I] {J : Type*} [Fintype J] (L : J → C.KRequest19 X.shortMembers) :=
  ∃ (Y : I → C.KRequest19 X.fanMembers)
      (U : Finset (Edges V)) (q n : ℝ),
    (∀ i, (Y i).dest.val ∈ X.fanMembers) ∧ LatePair.RequestAccount C E U q n ∧
    (∀ T ∈ U, (∃ i, (Y i).contact = T) ∨ ∃ j, (L j).contact = T) ∧
    n ≤ 2 * E.card ∧
    q + 9 * Fintype.card I + 12 * Fintype.card J + δ ≤ 86 * E.card

variable {X : C.RegularIndex} {E D : Finset (Edges V)} {δ γ : ℝ}
    {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M] [Fintype N]

variable {L : J → C.KRequest19 X.shortMembers} {L' : N → C.KRequest19 X.shortMembers}

theorem Quote.register (A : X.Quote E δ I L) :
    X.Registered21 E (δ + KRequest19.refund L) I J := by
  obtain ⟨Y,U,q,n,hy,ha,hs,hn,hq⟩ := A
  exact ⟨Y,L,U,q,n,hy,ha,hs,hn,by linarith only [hq]⟩

theorem Quote.combine (A : X.Quote E δ I L) (B : X.Quote D γ M L')
    (hd : Disjoint E D) : X.Quote (E ∪ D) (δ + γ) (I ⊕ M) (Sum.elim L L') := by
  obtain ⟨Y,U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨Y',U',q',n',hy',ha',hs',hn',hq'⟩ := B
  refine ⟨Sum.elim Y Y',_,_,_,?_,ha.combine21 ha' hd,?_,?_,?_⟩
  · rintro (i|i)
    · exact hy i
    exact hy' i
  · intro T ht
    rcases mem_union.mp ht with ht|ht
    · rcases hs T ht with ⟨i,h⟩|⟨j,h⟩
      · exact .inl ⟨.inl i,h⟩
      exact .inr ⟨.inl j,h⟩
    rcases hs' T ht with ⟨i,h⟩|⟨j,h⟩
    · exact .inl ⟨.inr i,h⟩
    exact .inr ⟨.inr j,h⟩
  · rw [card_union_of_disjoint hd,Nat.cast_add]
    linarith only [hn,hn']
  simp only [Fintype.card_sum,Nat.cast_add,card_union_of_disjoint hd]
  linarith only [hq,hq']

end RegularIndex
end
end Tuza.ColorPlan

