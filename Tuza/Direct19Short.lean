import Tuza.Direct19Link

/-! ## §19. Tails, individual heads, and the half-permission at M

For each remaining request the policy is evaluated at its actual triangle.
Only a price above 10.75 on individual heads needs the unique-basic test.
The sole priority C case has its own substitution. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}


open Tickets Tuza.Requests
variable (R : B.Setup h P)

def ordinary19 (j : J) (N : Tuza.Requests.Neighbor) :=
  R.tariff j = 43/4 → N ≠ .priorityC false ∧
    ∀ Z : Link C, Z.source = B.single j → Z.contact = B.request j →
      needsE N → ∀ k, C.BasicKey Z.other k → k = Z.red

def replaced (j : J) (k : B.Index P) :=
  R.tariff j = 43/4 ∧ ∃ he : j ∈ B.exposed,
    (R.A.row k).book = (R.A.row (.inl ⟨j,he⟩)).book

abbrev Picks (V : Type*) := Draw (Edges V)

def take19 (N : Tuza.Requests.Neighbor) (T : Edges V) (b : Bool) (s : Picks V) :=
  (restricted N).policy.granted b (s T)

set_option maxHeartbeats 1400000 in
theorem nonpriority (j : J) (hj : j ∈ B.singlesLeft)
    (hp : SinglePartner F (B.single j) (B.request j))
    (N : Tuza.Requests.Neighbor) (hc : R.ordinary19 j N) :
    ∃ (W : Picks V → C.MarkBuy) (u : Picks V → C.MarkTally),
      (∀ s, C.MarkBound (W s) (u s) 8 1) ∧
      (𝔼 s, C.tallyWeight (u s)) + ((restricted N).transfer : ℝ) ≤
        (R.tariff j : ℝ) + (if R.tariff j = 43/4 then 38 else 0) ∧
      ∀ s b σ c (K : C.BlockKit),
        (take19 N (B.request j) b s → ¬K.secured b σ c (B.request j) →
          ¬Disjoint (B.request j) (W s b σ c)) ∧
        ∀ k, R.replaced j k → (R.A.row k).required b c →
          ¬K.secured b σ c (R.A.row k).contact → ¬Disjoint (R.A.row k).contact (W s b σ c) := by
  obtain ⟨Z,hs,ht⟩ := link_exists B h j hp
  have active {K : C.BlockKit} {b σ c} (hn : ¬K.secured b σ c (B.request j)) :
      act Z.demand Z.other c := by
    rw [←ht] at hn
    exact BlockKit.unpaid_act hn (C.single_edge_blue h.feasible Z.joined.left Z.joined.first)
      (C.single_edge_blue h.feasible Z.joined.right Z.joined.second)
  by_cases he : R.tariff j = 43/4
  · let A : R.Withheld := ⟨{j},singleton_subset_iff.mpr hj,fun i =>
      (congrArg R.tariff (mem_singleton.mp i.property)).trans he⟩
    let i : A.senders := ⟨j,mem_singleton_self j⟩
    let Z' : A.senders → Link C := fun _ => Z
    have hs' : ∀ t, (Z' t).source = B.single t :=
      fun t => hs.trans (congrArg B.single (mem_singleton.mp t.property).symm)
    have ht' : ∀ t, (Z' t).contact = B.request t :=
      fun t => ht.trans (congrArg B.request (mem_singleton.mp t.property).symm)
    let D := (A.partner Z' hs' ht' i).pair
    have hu : ((P (A.partner Z' hs' ht' i).site).request (A.partner Z' hs' ht' i).slot).a = D.y →
        needsE N → keep (fun _ (_ : Picks V) _ => ∅) (R.A.row (A.sender i)).a
          (R.A.row (A.sender i)).x D.y :=
      fun hy hm => (fresh_of_unique D.mixed D.light h ((hc he).2 Z hs ht hm) hy).elim
    obtain ⟨L,hl,hv,hd⟩ := restricted_local h D.mixed D.light D.diff N
      (B.request j) (fun _ _ _ => ∅) hu
    simp only [adjusted,ite_eq_right (hc he).1,empty_union] at hv hd
    refine ⟨fun s b _ => L b s,fun s b _ c => (L b s c).card,
      fun s => MarkBound.exact_size (fun _ => hl s),?_,?_⟩
    · rw [expected_short C L,ite_eq_left he,he]
      have hv' := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at hv' ⊢
      linarith
    intro s b σ c K
    constructor
    · intro hg hn
      rw [←ht]
      exact RestrictedPair.hit ((hd b s c).2.2 hg (active hn))
    intro k hk hr hn
    obtain ⟨_,h₁,h₂⟩ := hk
    rcases A.only Z' hs' ht' i k h₂ with rfl|rfl
    · exact RestrictedPair.hit ((hd b s c).1 ((R.A.row _).activated h.feasible hn))
    rw [Nomination.required,(A.light Z' hs' ht' i).1] at hr
    rw [Withheld.user,R.other] at hn ⊢
    rw [D.triangle]
    exact RestrictedPair.hit ((hd b s c).2.1 hr.2 (D.activated c
      (((P _).request _).activated h.feasible hn)))
  let L := Tuza.Requests.direct (restricted N) (B.request j) Z.demand Z.other Z.red
  refine ⟨fun s b _ => L b s,fun s b _ c => (L b s c).card,?_,?_,?_⟩
  · intro s
    exact (MarkBound.exact_size (C := C) (A := fun b _ => L b s)
      (fun _ => (direct_local _ _ _ _ _ _).map Finset.card)).relax (by decide) le_rfl
  · rw [expected_short C L,ite_eq_right he,add_zero,(R.tariff_values j).resolve_left he,
      ←Rat.cast_add,direct_bill Z.joined.contact]
    apply Rat.cast_le.mpr
    have hh := routine_bound N
    cases N <;> first | exact hh | norm_num [restricted,Rule.cost,Policy.portion,Policy.weight]
  intro s b σ c K
  refine ⟨fun hg hn => not_disjoint_iff.mpr ⟨Z.red,?_,mem_buy ⟨hg,active hn⟩⟩,
    fun _ hk => (he hk.1).elim⟩
  rw [←ht,Link.contact]
  simp

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
