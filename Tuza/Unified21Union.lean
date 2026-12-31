import Tuza.Unified21Fan

/-! # Joining two funded batches on disjoint graph sites

The union of the requests cannot cost more than the sum of the two
quoted prices. The K prepayment is shared by all requests regardless
of their source. The actual ticket fees add because customers are
disjoint, even though their base labels may coincide. -/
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


namespace LatePair
variable {E U D V' : Finset (Edges V)} {q n p m : ℝ}

theorem RequestAccount.combine21 (A : RequestAccount C E U q n) (B : RequestAccount C D V' p m)
    (hd : Disjoint E D) :
    RequestAccount C (E ∪ D) (U ∪ V') (q + p) (n + m) := by
  obtain ⟨P,Y,v,hP,hY,hv,hE⟩ := A
  obtain ⟨Q,Z,w,hQ,hZ,hw,hD⟩ := B
  let charge (S : Edges V) := if hs : S ∈ E then (P ⟨S,hs⟩).fee
    else if hs : S ∈ D then (Q ⟨S,hs⟩).fee else 0
  have hp : ∀ i : ↥(E ∪ D), ∃ H : C.TicketSite i.val,
      (∀ j, (H.request j).role = .late ∧ (H.request j).paired = false) ∧
      H.fee = charge i.val ∧
      ∀ (K : C.BlockKit) b σ c T f k, C.Incidence i.val T f k → ¬K.secured b σ c T →
        Disjoint T (Y b σ c ∪ Z b σ c) → H.Due T b c ∨ T ∈ U ∪ V' := by
    intro i
    rcases mem_union.mp i.property with hi|hi
    · refine ⟨_, hP ⟨_,hi⟩, by simp [charge,hi],?_⟩
      exact fun K b σ c T f k I hn hx =>
        (hE K b σ c ⟨_,hi⟩ T f k I hn (hx.mono_right subset_union_left)).imp_right
          (mem_union_left _)
    refine ⟨_, hQ ⟨_,hi⟩, by simp [charge,hi,disjoint_left.mp hd.symm hi],?_⟩
    exact fun K b σ c T f k I hn hx =>
      (hD K b σ c ⟨_,hi⟩ T f k I hn (hx.mono_right subset_union_right)).imp_right
        (mem_union_right _)
  choose H hh hr hc using hp
  refine ⟨H,_,_,hh,hY.union hZ,?_,fun K b σ c i => hc i K b σ c⟩
  have he : (∑ S ∈ E, charge S) = ∑ i, (P i).fee := by
    rw [← sum_coe_sort E charge]
    exact sum_congr rfl fun i _ => by simp [charge,i.property]
  have ht : (∑ S ∈ D, charge S) = ∑ i, (Q i).fee := by
    rw [← sum_coe_sort D charge]
    exact sum_congr rfl fun i _ => by simp [charge,i.property,disjoint_left.mp hd.symm i.property]
  rw [C.tally_add,sum_congr rfl (fun i _ => hr i),sum_coe_sort _ charge,sum_union hd,he,ht,
    Rat.cast_add]
  linarith only [hv,hw]

end LatePair

namespace RegularIndex

def Registered21 (X : C.RegularIndex) (E : Finset (Edges V)) (δ : ℝ)
    (I J : Type*) [Fintype I] [Fintype J] :=
  ∃ (Y : I → C.KRequest19 X.fanMembers) (L : J → C.KRequest19 X.shortMembers)
      (U : Finset (Edges V)) (q n : ℝ),
    (∀ i, (Y i).dest.val ∈ X.fanMembers) ∧ LatePair.RequestAccount C E U q n ∧
    (∀ T ∈ U, (∃ i, (Y i).contact = T) ∨ ∃ j, (L j).contact = T) ∧
    n ≤ 2 * E.card ∧
    q + 9 * Fintype.card I + 12 * Fintype.card J - KRequest19.refund L + δ ≤ 86 * E.card

variable {X : C.RegularIndex} {E D : Finset (Edges V)} {δ γ : ℝ}
    {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M] [Fintype N]

theorem Registered21.combine (A : X.Registered21 E δ I J) (B : X.Registered21 D γ M N)
    (hd : Disjoint E D) : X.Registered21 (E ∪ D) (δ + γ) (I ⊕ M) (J ⊕ N) := by
  obtain ⟨Y,L,U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨Y',L',U',q',n',hy',ha',hs',hn',hq'⟩ := B
  refine ⟨Sum.elim Y Y',Sum.elim L L',_,_,_,?_,ha.combine21 ha' hd,?_,?_,?_⟩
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
  linarith only [hq,hq',KRequest19.refund_append L L']

end RegularIndex
end
end Tuza.ColorPlan
