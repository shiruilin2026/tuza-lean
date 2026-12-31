import Tuza.Direct20Policy
import Tuza.Short19Pre

/-! ## Section 20. Comparisons on the common priority draw

The red at B can be shared with an external long demand. In this case a
loss at B forces the order on those two particular edges. We retain the
actual unpaid K referrals, including the effect of external remittances. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}

namespace Policy
variable (D : Policy X) {a : C.scarceSites} {π : Order V}

theorem priority (hn : ¬D.duty P a π T k) : C.FanPriority a.val (D.Y.first a) := by
  apply (D.Y.row a).priority_off (D.Y.face a)
  intro he
  apply hn
  rw [duty,ScarceTable.obligation,he,ScarceRate.demand]
  trivial

include h in
theorem B_bid (hb : D.Y.rate a = .B)
    (J : C.PriorityJoin a.val (X.entry i) (D.Y.first a) f r)
    (H : C.ExteriorOption (D.Y.second a) r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ X.shortMembers)
    (hn : ¬D.duty P a π {D.Y.first a,f,r} r) :
    ¬key π f < key π (D.Y.first a) := by
  rw [duty,ScarceTable.obligation,hb,ScarceRate.demand] at hn
  split at hn
  · intro hp
    exact hn ⟨_,mem_filter.mpr ⟨X.M_bid_pre19 h P D.L D.M D.pre J H hi' hout,hp⟩,by simp⟩
  exact (hn trivial).elim

theorem prepaidK (J : C.PriorityJoin S T e f r) (hp : D.L.ask D.M ∅ S e ⊆ D.pre)
    (ρ : PageDraw V) : ¬D.L.referral D.M D.prepaid ρ true T {e,f,r} f := by
  rintro ⟨ht,rfl,_,_,hb,_⟩
  have hu : ¬ C.Obligation (D.L.long T) (D.L.red T) {e,D.L.long T,r} :=
    fun ho => hb (mem_union_left _ (mem_obligations.mpr ho))
  simp only [ShortGrouping.eligible,mem_filter] at ht
  obtain ⟨hT,hn,hg⟩ := ht
  apply hn
  apply mem_union_left
  apply hp
  simp only [KLabels.ask,ShortGrouping.eligible,mem_filter]
  exact ⟨⟨hT,notMem_empty _,hg⟩,r,J,hu⟩

include h in
theorem same (J : C.PriorityJoin S (X.entry i) f e r)
    (H : D.refers P w i {f,e,r}) :
    S ∈ X.mainGroup ∧ D.missed P w S f e r := by
  obtain ⟨U,hU,f',g,r',J',ht,hL⟩ := H
  obtain rfl := X.join_right h J' J.second (by rw [← ht]; simp)
  obtain ⟨rfl,rfl⟩ := X.join_owner h J J' ht
  have hr := J.outer
  have hm : r ∈ ({f,e,r'} : Edges V) := by rw [← ht]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact False.elim (hr (mem_union_left _ (IsFeasible.single_sub J.left J.first)))
  · exact False.elim (hr (mem_union_left _ (IsFeasible.single_sub J.right J.second)))
  exact ⟨hU,hL⟩

theorem scarce (hm : D.missed P w a.val e f r) :
    e = D.Y.first a ∧ r ∉ D.Q a ∧ ¬D.duty P a w.1 {e,f,r} r := by
  rcases hm with ⟨hy,_⟩|⟨b,he,hh⟩|⟨hk,_⟩
  · exact ((mem_sdiff.mp hy).2 a.property).elim
  · obtain rfl := Subtype.ext he
    exact hh
  exact ((mem_sdiff.mp hk).2 a.property).elim

theorem short (hs : S ∈ X.shortMembers) (hm : D.missed P w S e f r) :
    D.L.referral D.M D.prepaid w.2 true S {e,f,r} e := by
  rcases hm with ⟨hy,_⟩|⟨a,rfl,_⟩|⟨_,hk⟩
  · exact (disjoint_left.mp X.no_repeat (mem_sdiff.mp hy).1 (mem_sdiff.mp hs).1).elim
  · exact ((mem_sdiff.mp hs).2 a.property).elim
  exact hk

theorem fan_miss (hs : S ∈ X.fanMembers) (hm : D.missed P w S e f r) :
    e = D.long S ∧ f ∉ D.tests S := by
  rcases hm with ⟨_,hy⟩|⟨a,rfl,_⟩|⟨hk,_⟩
  · exact hy
  · exact ((mem_sdiff.mp hs).2 a.property).elim
  exact (disjoint_left.mp X.no_repeat (mem_sdiff.mp hs).1 (mem_sdiff.mp hk).1).elim

include h
theorem B_order (hb : D.Y.rate a = .B)
    (J : C.PriorityJoin a.val (X.entry i) (D.Y.first a) f r)
    (H : C.ExteriorOption (D.Y.second a) r)
    (hi' : i ∈ X.outsideSites) (hout : X.entry i ∉ X.shortMembers)
    (hd : D.refers P w i {D.Y.first a,f,r}) :
    ¬key w.1 f < key w.1 (D.Y.first a) :=
  D.B_bid h hb J H hi' hout (D.scarce (D.same h J hd).2).2.2

theorem B_half (J : C.PriorityJoin a.val (X.entry i) (D.Y.first a) f r) :
    (𝔼 w : JointDraw V, bit (key w.1 f < key w.1 (D.Y.first a))) = 1/2 := by
  rw [mean_first (fun π => bit (key π f < key π (D.Y.first a)))]
  exact wins_pair (fun he => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
    J.first (he ▸ J.second))

theorem K_paid (J : C.PriorityJoin S (X.entry i) f e r) (hs : S ∈ X.shortMembers)
    (hp : D.L.ask D.M ∅ (X.entry i) e ⊆ D.pre) :
    ¬D.refers P w i {f,e,r} := by
  intro hh
  have hk := D.short hs (D.same h J hh).2
  rw [insert_comm] at hk
  exact D.prepaidK J.flip hp _ hk

include hi
theorem order_rule (J : C.PriorityJoin a.val T (D.Y.first a) f r)
    (hn : ¬D.duty P a π {D.Y.first a,f,r} r) :
    X.priorityRule X.shortMembers π a.val (D.Y.first a) f r := by
  refine ⟨a.property,D.priority hn,?_⟩
  intro i hi' hout hf H
  have he : T = X.entry i := singleton_injective (h.feasible.owner J.right (X.entry_single i)
    (show f ∈ support {T} by simpa using J.second) (by simpa using hf))
  subst T
  have hd : ¬C.Dispensable a.val {D.Y.first a,f,r} := by
    intro hh
    have hc : {D.Y.first a,f,r} ∈ C.basicTriangles f := by
      rw [insert_comm]
      exact (J.flip.incidence h.feasible).basic (J.flip.basic h.feasible)
    obtain ⟨j,hj,he⟩ := mem_image.mp (X.scarce_sub a.property)
    have hne : j ≠ i := fun hh => (J.common h.feasible).ne (he.symm.trans (congrArg X.entry hh))
    apply X.M_indispensable h hi H hc
    exact ⟨j,X.further_outside hj,hne,by rw [he]; exact not_disjoint_iff.mpr ⟨_,by simp,J.first⟩,by rw [he]; exact hh⟩
  have hA := ((D.Y.row a).stalled h hi (D.Y.face a) J (D.Q a) _ π hn).resolve_left hd
  exact X.M_wins_pre19 h hi P D.L D.M D.pre J H hA.2 hi' hout

theorem coarse (J : C.PriorityJoin S T e f r) (hm : D.missed P w S e f r) :
    X.allRule D.L w S e f r := by
  rcases hm with ⟨hy,rfl,_⟩|⟨a,rfl,rfl,_,hn⟩|⟨hk,_,rfl,_,⟨m,j,B,hb⟩,ho,_⟩
  · exact .inl (D.fan _ hy)
  · exact .inr (.inl (D.order_rule h hi J hn))
  exact .inr (.inr ⟨hk,⟨_,_,_,_,_,B,ho⟩,j,B.book,B.spoke,hb⟩)

theorem delegates (H : D.refers P w i T) :
    X.Delegates X.mainGroup (X.allRule D.L w) i T := by
  obtain ⟨S,hs,e,f,r,J,rfl,hm⟩ := H
  exact ⟨S,hs,e,f,r,J,rfl,D.coarse h hi J hm⟩

end Policy
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
