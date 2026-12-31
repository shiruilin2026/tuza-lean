import Tuza.Close19Pages

/-! # Composition of accounts using the net base fee and the actual transfer -/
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

def Billed19 (C : ColorPlan G F) (E U : Finset (Edges V)) (q n : ℝ) : Prop :=
  ∃ (P : ∀ i : E, C.TicketSite i.val) (Y : C.MarkBuy) (u : C.MarkTally),
    (∀ i j, ((P i).request j).role ≠ .both ∧ ((P i).request j).paired = false) ∧
    C.MarkBound Y u 8 n ∧
    C.tallyWeight u + (∑ i, (P i).after19 : ℚ) ≤ q ∧
    ∀ (K : C.BlockKit) b σ c (i : E) T f k, C.Incidence i.val T f k →
      ¬ K.secured b σ c T → Disjoint T (Y b σ c) → (P i).Due T b c ∨ T ∈ U

def BilledSolo19 (C : ColorPlan G F) (S : Edges V) (U : Finset (Edges V)) (q n : ℝ) : Prop :=
  ∃ (P : C.TicketSite S) (Y : C.MarkBuy) (u : C.MarkTally),
    (∀ j, (P.request j).role ≠ .both ∧ (P.request j).paired = false) ∧
    C.MarkBound Y u 8 n ∧
    C.tallyWeight u + P.after19 ≤ q ∧
    ∀ (K : C.BlockKit) b σ c T f k, C.Incidence S T f k →
      ¬ K.secured b σ c T → Disjoint T (Y b σ c) → P.Due T b c ∨ T ∈ U

theorem BilledSolo19.pool {E : Finset (Edges V)} (U : Edges V → Finset (Edges V)) (q n : Edges V → ℝ)
    (H : ∀ S ∈ E, BilledSolo19 C S (U S) (q S) (n S)) :
    Billed19 C E (E.biUnion U) (∑ S ∈ E, q S) (∑ S ∈ E, n S) := by
  choose P Y u hP hY hu hc using fun i : E => H i i.property
  rw [←sum_coe_sort E q,←sum_coe_sort E n]
  refine ⟨P,_,_,hP,MarkBound.pack (Y := Y) (u := u) hY,?_,?_⟩
  · rw [C.tally_sum,Rat.cast_sum,←sum_add_distrib]
    exact sum_le_sum (fun i _ => hu i)
  intro K b σ c i T f k I hn hd
  exact (hc i K b σ c T f k I hn (hd.mono_right
    (subset_biUnion_of_mem (fun i => Y i b σ c) (mem_univ i)))).imp_right
      fun ht => mem_biUnion.mpr ⟨_,i.property,ht⟩

variable {E U D V' : Finset (Edges V)} {q n p m : ℝ}

theorem Billed19.combine21 (A : Billed19 C E U q n) (B : Billed19 C D V' p m)
    (hd : Disjoint E D) :
    Billed19 C (E ∪ D) (U ∪ V') (q + p) (n + m) := by
  obtain ⟨P,Y,v,hP,hY,hv,hE⟩ := A
  obtain ⟨Q,Z,w,hQ,hZ,hw,hD⟩ := B
  let charge (S : Edges V) := if hs : S ∈ E then (P ⟨S,hs⟩).after19
    else if hs : S ∈ D then (Q ⟨S,hs⟩).after19 else 0
  have hp : ∀ i : ↥(E ∪ D), ∃ H : C.TicketSite i.val,
      (∀ j, (H.request j).role ≠ .both ∧ (H.request j).paired = false) ∧
      H.after19 = charge i.val ∧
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
  have he : (∑ S ∈ E, charge S) = ∑ i, (P i).after19 := by
    rw [← sum_coe_sort E charge]
    exact sum_congr rfl fun i _ => by simp [charge,i.property]
  have ht : (∑ S ∈ D, charge S) = ∑ i, (Q i).after19 := by
    rw [← sum_coe_sort D charge]
    exact sum_congr rfl fun i _ => by simp [charge,i.property,disjoint_left.mp hd.symm i.property]
  rw [C.tally_add,sum_congr rfl (fun i _ => hr i),sum_coe_sort _ charge,sum_union hd,he,ht,
    Rat.cast_add]
  linarith only [hv,hw]

end LatePair

namespace RegularIndex

def Priced19 (X : C.RegularIndex) (Y0 : C.ScarceTable) (E : Finset (Edges V)) (δ : ℝ)
    (I J : Type*) [Fintype I] [Fintype J] :=
  ∃ (Y : I → C.KRequest19 X.fanMembers) (L : J → C.KRequest19 X.shortMembers)
      (U : Finset (Edges V)) (q n : ℝ),
    (∀ i, (Y i).dest.val ∈ X.fanMembers) ∧ LatePair.Billed19 C E U q n ∧
    (∀ T ∈ U, (∃ i, (Y i).contact = T) ∨ ∃ j, (L j).contact = T) ∧
    n ≤ 2 * E.card ∧
    q + 9 * Fintype.card I + 12 * Fintype.card J - KRequest19.fullRefund Y0 L + δ ≤ 86 * E.card

variable {X : C.RegularIndex} {Y0 : C.ScarceTable} {E D : Finset (Edges V)} {δ γ : ℝ}
    {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M] [Fintype N]

theorem Priced19.combine (A : X.Priced19 Y0 E δ I J) (B : X.Priced19 Y0 D γ M N)
    (hd : Disjoint E D) : X.Priced19 Y0 (E ∪ D) (δ + γ) (I ⊕ M) (J ⊕ N) := by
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
  linarith only [hq,hq',KRequest19.fullRefund_append Y0 L L']



theorem OpenRegister19.asPriced (A : X.OpenRegister19 E δ I J) (Y0 : C.ScarceTable) :
    X.Priced19 Y0 E δ I J := by
  obtain ⟨Y,L,U,q,n,hy,⟨P,B,v,hP,hB,hv,hc⟩,hs,hn,hq⟩ := A
  refine ⟨Y,L,U,q,n,hy,⟨P,B,v,hP,hB,?_,hc⟩,hs,hn,?_⟩
  · exact (add_le_add le_rfl (Rat.cast_le.mpr
      (sum_le_sum (fun i _ => (P i).after19_le)))).trans hv
  rw [KRequest19.fullRefund]
  linarith only [hq,KRequest19.rebate_nonneg Y0 L]

end RegularIndex
end
end Tuza.ColorPlan

