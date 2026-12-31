import Tuza.Extend21Bills

/-! # A smaller set of vertices sufficient for marked claims

Only nondispensable contacts can constrain the purchase. Each such contact
needs its tip and at most one further bit. For a late nomination the y-bit
is already a vertex of the single, leaving just the extra w-bit.
-/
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

open Tuza.Tickets
variable {d : V → Bool}

def edgesEnds21 (S : Edges V) := S.biUnion Sym2.toFinset

omit [Fintype V] in
theorem ends_tri21 (a x y : V) : edgesEnds21 (tri a x y) = {a,x,y} := by
  ext v
  simp [edgesEnds21,tri]
  tauto

theorem ends_card21 (hs : S ∈ triangles G) : (edgesEnds21 S).card ≤ 3 := by
  obtain ⟨a,b,x,_,_,_,rfl⟩ := (mem_triangles G).mp hs
  rw [ends_tri21]
  exact card_le_three

theorem Incidence.new_tip21 (I : C.Incidence S T e k) :
    (edgesEnds21 T \ edgesEnds21 S).card ≤ 1 := by
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨x,he⟩ : ∃ x, T = tri a b x := by
      have hm := I.demand_mem
      obtain ⟨x,y,z,_,_,_,rfl⟩ := (mem_triangles G).mp I.1
      exact page_form hm
    have ha : a ∈ edgesEnds21 S := mem_biUnion.mpr ⟨_,I.2.2.1,by simp⟩
    have hb : b ∈ edgesEnds21 S := mem_biUnion.mpr ⟨_,I.2.2.1,by simp⟩
    rw [he,ends_tri21]
    refine le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    simp only [mem_insert,mem_singleton] at hm
    exact mem_singleton.mpr ((hm.resolve_left (fun he => hn (he ▸ ha))).resolve_left
      (fun he => hn (he ▸ hb)))

def activeContacts21 (C : ColorPlan G F) (S : Edges V) : Finset (Edges V) :=
  (triangles G).filter fun T => (∃ e k, C.Incidence S T e k) ∧ ¬ C.Dispensable S T

def cutWidth21 (C : ColorPlan G F) (S : Edges V) : ℕ :=
  (C.activeContacts21 S).card + ((C.activeContacts21 S).filter fun T => ¬ SinglePartner F S T).card

theorem width_le_twice21 : C.cutWidth21 S ≤ 2 * (C.activeContacts21 S).card := by
  rw [cutWidth21,two_mul]
  exact Nat.add_le_add_left (card_filter_le _ _) _

def Nomination.witness21 (N : C.Nomination) := if N.role = .late then N.w else N.y

def TicketSite.probe21 (R : C.TicketSite S) (T : Edges V) : Finset V :=
  if ht : T ∈ R.contacts then {(R.request ⟨T,ht⟩).witness21} else ∅

def TicketSite.region21 (R : C.TicketSite S) : Finset V :=
  edgesEnds21 S ∪ (C.activeContacts21 S).biUnion fun T =>
    (edgesEnds21 T \ edgesEnds21 S) ∪ R.probe21 T

namespace TicketSite
variable (R : C.TicketSite S)

theorem size21 (hs : S ∈ triangles G) :
    R.region21.card ≤ 3 + (C.activeContacts21 S).card * 2 := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (ends_card21 hs) (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro T ht
  obtain ⟨_,⟨e,k,I⟩,_⟩ := mem_filter.mp ht
  have hx : (R.probe21 T).card ≤ 1 := by unfold probe21; split <;> simp
  exact (card_union_le _ _).trans (Nat.add_le_add I.new_tip21 hx)

theorem solo21 (hv : IsFeasible (triangles G) F) (ht : T ∈ R.contacts) :
    ¬ SinglePartner F S T := by
  rintro ⟨U,hu,hne,hd⟩
  obtain ⟨l,hl,hU⟩ := not_disjoint_iff.mp hd
  let j : R.contacts := ⟨T,ht⟩
  have hm : l ∈ (R.request j).contact := by rw [R.id];exact hl
  exact hne ((R.request j).owner hv R.single (R.demand j) hu hU hm).symm

theorem width21 (hv : IsFeasible (triangles G) F) :
    R.region21.card ≤ 3 + C.cutWidth21 S := by
  have hs : S ∈ triangles G := (hv.valid _ R.single).subset (mem_singleton_self _)
  apply (card_union_le _ _).trans
  refine Nat.add_le_add (ends_card21 hs) (card_biUnion_le.trans ?_)
  let A := C.activeContacts21 S
  have he : C.cutWidth21 S = ∑ T ∈ A, (1 + if SinglePartner F S T then 0 else 1 : ℕ) := by
    unfold cutWidth21
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    simp only [← ite_not (SinglePartner F S _) (1 : ℕ) 0,← sum_filter,sum_const,smul_eq_mul,mul_one,A]
  rw [he]
  apply sum_le_sum
  intro T ht
  obtain ⟨_,⟨e,k,I⟩,_⟩ := mem_filter.mp ht
  apply (card_union_le _ _).trans
  refine Nat.add_le_add I.new_tip21 ?_
  unfold probe21
  split
  · rename_i hu
    simp [R.solo21 hv hu]
  simp

theorem subset21 (ht : T ∈ C.activeContacts21 S) : edgesEnds21 T ⊆ R.region21 := by
  intro v hv
  by_cases hh : v ∈ edgesEnds21 S
  · exact mem_union_left _ hh
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,ht,mem_union_left _ (mem_sdiff.mpr ⟨hv,hh⟩)⟩)

theorem same21 (ht : T ∈ C.activeContacts21 S) (hc : ∀ v ∈ R.region21, c v = d v)
    (K : C.BlockKit) (σ : C.B → Fin 3) : K.secured true σ c T ↔ K.secured true σ d T := by
  apply K.same_secured
  intro r hr
  have h (v : V) (hv : v ∈ r.toFinset) : c v = d v :=
    hc _ (R.subset21 ht (mem_biUnion.mpr ⟨r,hr,hv⟩))
  clear hr
  induction r using Sym2.ind with
  | h u v => simp [h u (by simp),h v (by simp)]

theorem due21 (hv : IsFeasible (triangles G) F) (ht : T ∈ C.activeContacts21 S)
    (hc : ∀ v ∈ R.region21, c v = d v) : R.Due T true c ↔ R.Due T true d := by
  apply exists_congr
  intro j
  refine and_congr_right fun he => ?_
  let N := R.request j
  have hT : edgesEnds21 N.contact ⊆ R.region21 := R.subset21 (he ▸ ht)
  rw [Nomination.contact,ends_tri21] at hT
  have hb := hc N.b (hT (by simp))
  have hx := hc N.x (hT (by simp))
  have ha := hc N.a (hT (by simp))
  have hu : c N.witness21 = d N.witness21 := by
    apply hc
    apply mem_union_right
    refine mem_biUnion.mpr ⟨_,ht,mem_union_right _ ?_⟩
    rw [he,R.id,probe21,dite_eq_left j.property]
    exact mem_singleton_self _
  have hact : N.active c ↔ N.active d := by
    simp only [Nomination.active,Simultaneous,Nomination.demand,Nomination.base,Cut.same_mk,hb,hx,ha]
  change N.required true c ↔ N.required true d
  unfold Nomination.required
  rw [hact]
  cases h : N.role with
  | both | heads =>
    simp only [Nomination.witness21,h,reduceCtorEq,↓reduceIte] at hu
    simp only [spin,hu,hb]
  | late =>
    have hS := N.owner hv R.single (R.demand j) (N.late h).singleGroup
      (e := N.demand) (by simp [Nomination.demand,tri]) N.mem_demand
    have hy : c N.y = d N.y := hc _ (mem_union_left _ (show N.y ∈ edgesEnds21 S by
      rw [hS,ends_tri21];simp))
    simp only [Nomination.witness21,h,↓reduceIte] at hu
    simp only [Nomination.lateException,spin,hy,hu,hx,hb]
  | light | prime => rfl

end TicketSite

end
end Tuza.ColorPlan
