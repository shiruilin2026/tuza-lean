import Tuza.DuoResidual

/-! # A draw-independent upper bound on the heads bill for any single partner -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
variable (X : C.RegularIndex) (L : C.KLabels X.shortMembers)

open scoped Classical
variable (K : C.BlockKit) (P : X.Plans)

def DuoBlocks (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ S ∈ X.mainGroup, ∃ f e r, C.PriorityJoin S (X.entry i) f e r ∧ T = {f,e,r} ∧
    (C.AtY S f ∨ S ∈ C.scarceSites ∧ C.FanPriority S f)

def DuoBook (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ S ∈ X.shortMembers, ∃ f e r, C.PriorityJoin S (X.entry i) f e r ∧ T = {f,e,r} ∧
    shortLaw C S f e r

def duoCharge (i : Fin (singleCount F)) (T : Edges V) : ℚ :=
  if C.Dispensable (X.entry i) T then 0
  else if X.ToRegular i T then 4
  else if X.FacingDisp i T ∨ X.DuoBlocks i T then 18
  else if X.Near X.paidSitesAll i T ∧ ¬X.DuoBook i T then 0 else 9

theorem duo_free (hd : C.Dispensable (X.entry i) T) :
    X.HeadBill K P X.paidSitesAll (X.selectedRule L) i T 0 := by
  refine ⟨X.noRequests,fun _ _ _ _ => ∅,?_,?_⟩
  · simp [X.no_orders P,Tuza.Requests.bill,Tuza.Requests.price]
  rintro _ _ _ _ _ _ _ _ _ hn _ _ ⟨_,rfl⟩
  exact False.elim (hn hd)

theorem duo_rule (w : JointDraw V) (H : X.Delegates X.paidSitesAll (X.selectedRule L w) i T) :
    X.DuoBlocks i T ∨ X.DuoBook i T := by
  obtain ⟨S,_,f,e,r,J,rfl,hS,hL⟩ := H
  rcases hL with hy|hb|hk
  · exact .inl ⟨_,hS,_,_,_,J,rfl,.inl hy⟩
  · exact .inl ⟨_,hS,_,_,_,J,rfl,.inr ⟨hb.1,hb.2.1⟩⟩
  exact .inr ⟨_,hk.1,_,_,_,J,rfl,hk.2.1⟩

include h

theorem duo_full (ht : T ∈ C.basicTriangles e) (he : e ∈ X.entry i) :
    X.HeadBill K P X.paidSitesAll (X.selectedRule L) i T 18 := by
  obtain ⟨ht,f,hf,r,_,rfl⟩ := C.mem_basicTriangles.mp ht
  let Y : Gate (ContactIndex V) := fun b _ => b = true
  let A : SplitPurchase V := Tuza.Requests.buy (fun b s c => Y b s ∧ act e f c) e
  refine ⟨X.noRequests,fun _ => A,?_,?_⟩
  · have hy : units Y = 72 := by
      rw [units,branches (fun b => 𝔼 s, bit (Y b s))]
      norm_num [Y]
    have hA : Tuza.Requests.bill A = 18 := by
      rw [show A = _ from rfl,bill_buy,gate_bill,hy,Tuza.Requests.activation ht]
      norm_num
    simp [hA,X.no_orders P]
  rintro _ _ _ _ _ _ _ _ _ _ hu hs ⟨rfl,rfl⟩
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible (X.entry_single i) he)
    (C.nonbase_blue hf)
  exact False.elim (disjoint_left.mp hs (by simp : e ∈ _) (mem_buy ⟨rfl,ha⟩))

theorem duo_unblocked (hn : ¬X.DuoBlocks i T) :
    X.OpenHalf X.paidSitesAll (X.selectedRule L) i T := by
  by_cases hh : ∃ w, X.Delegates X.paidSitesAll (X.selectedRule L w) i T
  · obtain ⟨w,S,_,f,e,r,J,rfl,hS,_⟩ := hh
    exact X.same_half h L J (fun hy => hn ⟨_,hS,_,_,_,J,rfl,.inl hy⟩)
      (fun hp => hn ⟨_,hS,_,_,_,J,rfl,.inr hp⟩)
  push Not at hh
  norm_num [OpenHalf,hh,bit]

include hi

theorem duo_charged (ht : T ∈ C.basicTriangles e) (he : e ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) T) :
    X.HeadBill K P X.paidSitesAll (X.selectedRule L) i T (X.duoCharge i T) := by
  unfold duoCharge
  split
  · rename_i hd
    simpa using X.duo_free L K P hd
  split
  · rename_i hR
    have hc : X.Cleared ∅ i T := by
      rintro _ _ I _ ⟨_,hj,hji,hm,_⟩
      exact False.elim (X.no_partner_regular h I hj hji hm hR)
    exact X.head_estimate h hi K P _ _ ht he hp hc (by rw [X.head_regular _ _ hR])
  rename_i hR
  split
  · simpa using X.duo_full h L K P ht he
  rename_i hn
  obtain ⟨hd,hb⟩ := not_or.mp hn
  have hc : X.Cleared ∅ i T := fun _ _ _ _ hh => False.elim (hd hh)
  apply X.head_estimate h hi K P _ _ ht he hp hc
  apply Rat.cast_le.mpr
  split
  · rename_i hh
    have hA (w) : ¬X.Delegates X.paidSitesAll (X.selectedRule L w) i T :=
      fun hD => (X.duo_rule L w hD).elim hb hh.2
    rw [X.head_near _ _ hR hh.1]
    norm_num [hA,bit]
  exact X.head_half _ _ (X.duo_unblocked h L hb)

end RegularIndex
end
end Tuza.ColorPlan
