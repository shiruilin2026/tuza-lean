import Tuza.Direct15Fees

/-! # Section 15. The two short additions, including an issued long contact
When both additions are marked the specified long contact sharing the
short red is protected on every activation. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Tuza.Tickets
open Tuza.Credits (bit)
open Tuza.Credits.Priority
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {i : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Edges V))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)

variable {E H : Draw2 V → Prop} {b₁ b₂ : Bool}
    (B : C.ShortSpoke S f e a r i)
    (J : C.PriorityJoin S W f p s) (J' : C.PriorityJoin S R f q t)
    (G₁ : Gate {f,p,s} f p E b₁) (G₂ : Gate {f,q,t} f q H b₂)

include h B in
theorem issued_bound (W : C.CommonContact S T f p r)
    (Y : C.CommonContact S R f q t) (ht : t ∉ extended G F) (hn : r ≠ t)
    (permit : Draw2 V → Prop) (hp : 1/2 ≤ 𝔼 ω, bit (permit ω)) :
    72 * (𝔼 ω, 𝔼 c, ((issuedBuy f p q e a r (permit ω) c).card : ℚ)) ≤ 135/4 := by
  have h₁ (ω : Draw2 V) : (𝔼 c, ((issuedBuy f p q e a r (permit ω) c).card : ℚ)) ≤
      mass (act e a) + mass (issuedNeed f p q e a (permit ω)) := by
    rw [mass,mass,← expect_add_distrib]
    apply expect_le_expect
    intro c _
    refine le_trans (Nat.cast_le (α := ℚ) |>.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    by_cases h₁ : act e a c <;>
      by_cases h₂ : issuedNeed f p q e a (permit ω) c <;> simp [h₁,h₂]
  have hb := expect_le_expect (s := univ) fun ω _ => h₁ ω
  simp_rw [Tuza.Requests.activation B.triangle,B.issued_event h W Y ht hn] at hb
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,Fintype.expect_const,
    ← mul_expect] at hb
  linarith only [hp,hb]

def shortFee (C : ColorPlan G F) (e : Sym2 V) : ℚ :=
  (C.exteriorBases e).card * 5

structure Heads2 (C : ColorPlan G F) (S : Edges V)
    (f e a r p s q t : Sym2 V) (E H : Draw2 V → Prop) (b₁ b₂ : Bool)
    (Y : Draw2 V → (V → Bool) → Edges V) : Prop where
  localBits : ∀ z, Cut.Reads 12 (Y z)
  own : ∀ z c, ∀ k ∈ Y z c, k = f ∨ k = e ∨ k = r
  main : ∀ z c, act e a c → e ∈ Y z c ∨ r ∈ Y z c
  base : ∀ z c, act e a c → (C.exteriorBases e).Nonempty → e ∈ Y z c
  first : ∀ z c, act f p c → Disjoint {f,p,s} (Y z c) →
    E z ∧ (r = s → ¬ C.MarkedAdditions S f)
  second : ∀ z c, act f q c → Disjoint {f,q,t} (Y z c) →
    H z ∧ (r = t → ¬ C.MarkedAdditions S f)
  cost : 72 * (𝔼 z, 𝔼 c, ((Y z c).card : ℚ)) + shortFee C e +
    grantFee b₁ + grantFee b₂ ≤ 175/4

theorem Heads2.flip {Y : Draw2 V → (V → Bool) → Edges V}
    (A : Heads2 C S f e a r p s q t E H b₁ b₂ Y) :
    Heads2 C S f e a r q t p s H E b₂ b₁ Y :=
  ⟨A.localBits,A.own,A.main,A.base,A.second,A.first,by linarith only [A.cost]⟩

include B in
theorem marked_empty (hm : C.MarkedAdditions S f) : C.exteriorBases e = ∅ := by
  refine not_nonempty_iff_eq_empty.mp fun hx => ?_
  obtain ⟨_,_,l,U,ho⟩ := exterior_side B.single B.second B.diff.symm hx
  obtain ⟨j,hj,hl⟩ := C.inBlock l (hm U)
  exact ho (zone_sub_extended (mem_filter.mp (C.sub hj)).1
    (show l ∈ C.zone j from by rw [zone,ite_eq_left hj]; exact hl))

include h B J J' G₂ in
theorem issued_heads (hm : C.MarkedAdditions S f) (hs : s = r) (hst : s ≠ t) :
    ∃ Y, Heads2 C S f e a r p s q t E H b₁ b₂ Y := by
  subst s
  let Z := fun z => issuedBuy f p q e a r (H z)
  have hem := marked_empty B hm
  refine ⟨Z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    apply ((act_local f p).pair (act_local f q) Prod.mk).by_two (act_local e a)
    intro c d hh ha
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    dsimp only [Z,issuedBuy]
    exact congrArg₂ (· ∪ ·) (if_congr (iff_of_eq ha) rfl rfl)
      (if_congr (by simp [issuedNeed,h₁,h₂,ha]) rfl rfl)
  · intro z c k hk
    simp only [Z,issuedBuy] at hk
    split_ifs at hk <;> simp at hk <;> tauto
  · exact fun z c ha => .inr ((issuedBuy_hits (H z) c).1 ha)
  · simp [hem]
  · intro z c ha hd
    exact ((issuedBuy_hits (H z) c).2.1 ha hd).elim
  · intro z c ha hd
    refine ⟨?_,fun he => (hst he).elim⟩
    by_contra hn
    exact disjoint_left.mp hd (by simp : f ∈ _)
      ((issuedBuy_hits (H z) c).2.2 ha hn)
  have h₀ := issued_bound h B (J.common h.feasible) (J'.common h.feasible) J'.outer hst H
    (le_trans (by cases b₂ <;> norm_num [grantFloor]) G₂.floor)
  unfold Z shortFee
  rw [hem]
  cases b₁ <;> cases b₂ <;> norm_num [grantFee] <;> linarith only [h₀]

include h B J J' G₁ G₂ in
theorem two_heads (hst : s ≠ t) (hne : p ≠ q)
    (hfee : shortFee C e ≤ 10) :
    ∃ Y, Heads2 C S f e a r p s q t E H b₁ b₂ Y := by
  by_cases h₁ : s = r ∧ C.MarkedAdditions S f
  · exact issued_heads h B J J' G₂ h₁.2 h₁.1 hst
  by_cases h₂ : t = r ∧ C.MarkedAdditions S f
  · obtain ⟨Y,hY⟩ := issued_heads h B J' J G₁ (E := H) (b₁ := b₂) h₂.2 h₂.1 hst.symm
    exact ⟨Y,hY.flip⟩
  let Z := fun z c => (if act e a c then {e} else ∅) ∪ grantTake f p q (E z) (H z) c
  refine ⟨Z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    apply ((act_local f p).pair (act_local f q) Prod.mk).by_two (act_local e a)
    intro c d hh ha
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj hh
    change Simultaneous c f p = Simultaneous d f p at h₃
    change Simultaneous c f q = Simultaneous d f q at h₄
    dsimp only [Z,grantTake]
    exact congrArg₂ (· ∪ ·) (if_congr (iff_of_eq ha) rfl rfl)
      (if_congr (by simp [twoPermits_want,h₃,h₄]) rfl rfl)
  · intro z c k hk
    simp only [Z,grantTake] at hk
    split_ifs at hk <;> simp at hk <;> tauto
  · intro z c ha
    exact .inl (mem_union_left _ (by simp [ha]))
  · intro z c ha _
    exact mem_union_left _ (by simp [ha])
  · intro z c ha hd
    refine ⟨?_,fun he hm => h₁ ⟨he.symm,hm⟩⟩
    by_contra hn
    exact disjoint_left.mp hd (by simp : f ∈ _)
      (mem_union_right _ (grantTake_covers (E z) (H z) c (.inl ⟨hn,ha⟩)))
  · intro z c ha hd
    refine ⟨?_,fun he hm => h₂ ⟨he.symm,hm⟩⟩
    by_contra hn
    exact disjoint_left.mp hd (by simp : f ∈ _)
      (mem_union_right _ (grantTake_covers (E z) (H z) c (.inr ⟨hn,ha⟩)))
  have ht : ({f,p,s} : Edges V) ≠ {f,q,t} := by
    intro he
    have hs : s ∈ ({f,q,t} : Edges V) := by rw [←he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|he
    · exact J.outer (mem_union_left _ (IsFeasible.single_sub J.left J.first))
    · exact J.outer (mem_union_left _ (IsFeasible.single_sub J'.right J'.second))
    exact hst he
  have he := triangle_subset_edges G ((h.feasible.valid _ B.single).subset
    (mem_singleton_self _)) B.first
  have h₀ := Gate.price h.feasible he
    (show C.Trial f p from ⟨C.single_edge_blue h.feasible J.right J.second,s,.inl J.outer,J.contact⟩)
    ⟨C.single_edge_blue h.feasible J'.right J'.second,t,.inl J'.outer,J'.contact⟩ G₁ G₂ ht hne
  have hb (z) : (𝔼 c, ((Z z c).card : ℚ)) ≤ mass (act e a) +
      (𝔼 c, ((grantTake f p q (E z) (H z) c).card : ℚ)) := by
    rw [mass,←expect_add_distrib]
    apply expect_le_expect
    intro c _
    refine le_trans (Nat.cast_le (α := ℚ) |>.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    by_cases ha : act e a c <;> simp [ha]
  have hh := expect_le_expect (s := univ) fun z _ => hb z
  rw [Tuza.Requests.activation B.triangle,expect_add_distrib,Fintype.expect_const] at hh
  linarith only [hh,h₀,hfee]
end
end Tuza.ColorPlan.RegularIndex.Direct15
