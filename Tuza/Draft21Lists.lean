import Tuza.Draft21Marked

/-! The local purchases with the original prices. These strengthen
the old DuoOutcome constructors by retaining the side witness
until the opposite endpoint has been checked. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include D h

theorem draft_both {z n : ℚ} (H : K.DraftHome S z) (L : C.Lights S U n)
    (A : C.OnlySingles S e) (B : C.OnlySingles S f)
    (ho : ∀ p ∈ S, C.exteriorBases p ⊆ U)
    (o : Offer) (ha : C.DraftSide S e r o) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .doubled ∧ C.DuoDouble S)
    (hp : z + n * (27 / 4) + 2 * o.price ≤ 86) : K.DraftOutcome S := by
  obtain ⟨p, P⟩ := D.first.basic.primary
  obtain ⟨q, Q⟩ := D.second.basic.primary
  refine .two (o := o) (T := {e, p, r}) (R := {f, q, s})
    ⟨⟨⟨e, D.left, P.basic, hw.imp_right Or.inr⟩, A _ P.basic⟩, e,D.left,p,r,P,rfl,ha⟩
    ⟨⟨⟨f, D.right, Q.basic, hw.imp_right Or.inr⟩, B _ Q.basic⟩,f,D.right,q,s,Q,rfl,hb⟩ ?_
  refine BlockKit.DraftPlan.lights (z := 0) h.feasible D.single H L (fun _ => ∅)
    (.const _) (by simp) ?_ (by simpa)
  intro σ c T t k I _ hn _
  have ht := I.2.2.1
  have hu := ho t ht
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact (D.duo_old h.feasible I hn P).elim (fun he => .inr (.inl ⟨rfl, he⟩))
      (fun hh => .inl (hu hh))
  · exact (D.swap.duo_old h.feasible I hn Q).elim (fun he => .inr (.inr ⟨rfl, he⟩))
      (fun hh => .inl (hu hh))
  exact .inl (hu (D.duo_gap h.feasible I hn))

theorem draft_one {z n a : ℚ} (H : K.DraftHome S z) (L : C.Lights S U n)
    (B : C.OnlySingles S f) (hg : C.exteriorBases g ⊆ U)
    (hf : ∀ σ c T k, C.Incidence S T f k → ¬K.secured true σ c T →
      T ∈ C.basicTriangles f)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hz : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ a)
    (hc : ∀ σ c T k, C.Incidence S T e k → ¬K.secured true σ c T → ¬Disjoint T (Z c))
    (o : Offer) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .large ∧ C.DuoLarge S f)
    (hp : a + z + n * (27 / 4) + o.price ≤ 86) : K.DraftOutcome S := by
  obtain ⟨q, Q⟩ := D.second.basic.primary
  refine .one (o := o) (T := {f, q, s})
    ⟨⟨⟨f, D.right, Q.basic, hw.imp_right Or.inl⟩, B _ Q.basic⟩,f,D.right,q,s,Q,rfl,hb⟩ ?_
  refine BlockKit.DraftPlan.lights h.feasible D.single H L Z hl hz ?_ hp
  intro σ c T t k I _ hn hh
  have ht := I.2.2.1
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact False.elim (hc σ c T k I hn hh)
  · exact .inr ⟨rfl, Q.singleton D.swap.count_first (hf σ c T k I hn)⟩
  exact .inl (hg (D.duo_gap h.feasible I hn))

theorem draft_one_bare (H : K.DraftHome S 44) (hg : C.fullTriangles g = ∅)
    (B : C.OnlySingles S f) (hf : (C.exteriorBases f).card = 0)
    (o : Offer) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .large ∧ C.DuoLarge S f)
    (hp : 72 * rate (1 + (C.exteriorBases e).card) + 44 + o.price ≤ 86) :
    K.DraftOutcome S := by
  obtain ⟨Z, hl, hz, hc⟩ := D.duo_head h.feasible
  refine D.draft_one h H (C.no_lights S) B ?_ ?_ Z hl hz (hc K) o hb hw (by simpa)
  · intro T ht
    exact hg ▸ base_sub_full h.feasible C g (mem_exteriorBases.mp ht).1
  intro σ c T k I hn
  exact I.basic ((I.at_outer h.feasible hn).1.resolve_right fun ho =>
    notMem_empty T (card_eq_zero.mp hf ▸ I.option ho))

theorem draft_light_bare (H : K.DraftHome S 44) (hg : C.fullTriangles g = ∅)
    (A : C.OnlySingles S e) (B : C.OnlySingles S f)
    (o : Offer) (ha : C.DraftSide S e r o) (hb : C.DraftSide S f s o)
    (hw : 9 ≤ o.price ∨ o = .doubled ∧ C.DuoDouble S)
    (hp : 44 + ((C.exteriorBases e).card + ((C.exteriorBases f).card : ℚ)) * (27 / 4) +
      2 * o.price ≤ 86) : K.DraftOutcome S := by
  have L := (all_lights D.single D.left (A.free h.feasible D.single D.left)).union
    (all_lights D.single D.right (B.free h.feasible D.single D.right))
  rw [card_exteriorOptions D.single D.left, card_exteriorOptions D.single D.right] at L
  refine D.draft_both h H L A B ?_ o ha hb hw hp
  intro p hp
  rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact subset_union_left
  · exact subset_union_right
  intro T ht
  exact False.elim (notMem_empty T (hg ▸ base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1))

variable (K : C.BlockKit)

theorem draft_conditional (hg : C.fullTriangles g = ∅) (A : C.OnlySingles S e)
    (B : C.NamedSpoke f p s) (hrs : r ≠ s) (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hb : ∀ c, act f p c → ¬Disjoint ({f,p,s} : Edges V) (Z c))
    (hu : C.exteriorBases e ∪ C.exteriorBases f ⊆ U)
    (hv : ∀ T ∈ U, C.ConditionalUser S T f p)
    (hZ : ∀ σ c T k a, C.Incidence S T k a → T ∈ U →
      ¬K.secured true σ c T → act f p c → ¬Disjoint T (Z c))
    (hz : U.card * 5 + 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 33) : K.DraftOutcome S := by
  obtain ⟨q,Q⟩ := D.first.basic.primary
  obtain ⟨R,hr,hq,hd⟩ := conditional_site h.feasible D.single hv
  have side : C.DraftSide S e r .standard := by
    right
    intro HR
    obtain ⟨i,hi,hp,_⟩ := B.partner
    exact hrs (HR _ _ _ ⟨D.right,D.ef.symm,B.triangle,⟨i,hi,hp⟩,.inl B.red⟩ B.red (.inl B.partner)).symm
  refine .one (o := .standard) (T := {e,q,r})
    ⟨⟨⟨e,D.left,Q.basic,.inl (by decide +kernel)⟩,A _ Q.basic⟩,e,D.left,q,r,Q,rfl,side⟩
    (BlockKit.DraftPlan.make (D.empty_tail h K hg).draft_home R hr Z hl ?_ ?_)
  · intro σ c T k a I _ hn hh
    have hU (ht : T ∈ U) : R.Due T true c :=
      hd K σ c T ht hn (fun ha => hZ σ c T k a I ht hn ha hh)
    have hk := I.2.2.1
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · rcases D.duo_old h.feasible I hn Q with he|he
      · exact .inr ⟨rfl,he⟩
      exact .inl (hU (hu (mem_union_left _ he)))
    · rcases D.swap.duo_old h.feasible I hn B.primary with rfl|he
      · exact False.elim (hb c (BlockKit.unpaid_act hn I.2.2.2.1 B.primary.trial.blue) hh)
      exact .inl (hU (hu (mem_union_right _ he)))
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  rw [hq,Offer.menu.1]
  linarith only [hz]

theorem draft_two_probes (hg : C.fullTriangles g = ∅) (A : C.SpokeSide S e f)
    (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1) :
    K.DraftOutcome S := by
  obtain ⟨A,T,B⟩ := A
  obtain ⟨a,H⟩ := sole_exterior D.single D.left he
  obtain ⟨b,J⟩ := sole_exterior D.single D.right hf
  obtain ⟨rfl,hrs,_,l,m,p,rfl,hb,ht,hu,_,hh,hz⟩ := D.shared_spoke h B H J
  have P : C.NamedSpoke f l a := ⟨⟨_,D.single,D.right⟩,hb,D.second.basic.1,(B.basic |> C.mem_basicTriangles.mp).1⟩
  refine D.draft_conditional (U := {{e,m,a},{f,p,b}}) h K hg A P hrs (shortSpoke f l e m p a)
    ((shortSpoke_local _ _ _ _ _ _).mono (by decide))
    (fun c ha => duo_hits ((hh c ha).1 ha)) ?_ ?_ ?_ ?_
  · intro W hW
    rcases mem_union.mp hW with hW|hW
    · rw [sole_option he H ht hW]; simp
    rw [sole_option hf J hu hW]; simp
  · intro W hW
    rw [mem_insert,mem_singleton] at hW
    rcases hW with rfl|rfl
    · exact D.conditional_left h A P H ht
    exact D.conditional_right h P J hu
  · intro σ c W k z _ hW hn ha
    rw [mem_insert,mem_singleton] at hW
    rcases hW with rfl|rfl
    · exact duo_hits ((hh c ha).2.1 (H.hit_act h.feasible D.single D.left ht hn))
    exact duo_hits ((hh c ha).2.2 (J.hit_act h.feasible D.single D.right hu hn))
  have hcard : (({{e,m,a},{f,p,b}} : Finset (Edges V)).card : ℚ) ≤ 2 := by
    exact_mod_cast (card_le_two : ({{e,m,a},{f,p,b}} : Finset (Edges V)).card ≤ 2)
  linarith only [hz,hcard]

open Credits (bit) in
theorem draft_single_probe (hg : C.fullTriangles g = ∅) (A : C.SpokeSide S e f)
    (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 0) :
    K.DraftOutcome S := by
  classical
  obtain ⟨A,T,B⟩ := A
  obtain ⟨a,H⟩ := sole_exterior D.single D.left he
  obtain rfl := D.spoke_red h B H.2
  obtain ⟨l,P,rfl⟩ := named_old D.single D.right B D.second
  obtain ⟨m,d,hc,ht⟩ := H.triangle
  obtain ⟨p,Q⟩ := D.first.basic.primary
  have hU : ∀ W ∈ ({{e,m,a}} : Finset (Edges V)), C.ConditionalUser S W f l := by
    intro W hW
    obtain rfl := mem_singleton.mp hW
    exact D.conditional_left h A P H ht
  obtain ⟨R,hr,hq,hd⟩ := conditional_site h.feasible D.single hU
  let Z (c : V → Bool) := (if act e p c then ({r} : Edges V) else ∅) ∪
    (if act f l c then {a} else ∅)
  refine .stop (BlockKit.DraftPlan.make (D.empty_tail h K hg).draft_home R hr Z ?_ ?_ ?_)
  · exact ((act_local e p).by_two (act_local f l) Z
      (fun _ _ h g => by simp [Z,h,g])).mono (by decide)
  · intro σ c W k t I _ hn hdis
    rcases D.basic_heads h K Q.triangle P.triangle I hn with ⟨hm,ha⟩|⟨hm,ha⟩|ha
    · exact False.elim (disjoint_left.mp hdis hm (by simp [Z,ha]))
    · exact False.elim (disjoint_left.mp hdis hm (by simp [Z,ha]))
    have ho := I.option ha
    have hk := I.2.2.1
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · obtain rfl := sole_option he H ht ho
      exact .inl (hd K σ c _ (mem_singleton_self _) hn (fun hA =>
        disjoint_left.mp hdis (by simp : a ∈ _) (by simp [Z,hA])))
    · exact False.elim (notMem_empty _ (card_eq_zero.mp hf ▸ ho))
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  have hz (c) : ((Z c).card : ℚ) ≤ bit (act e p c) + bit (act f l c) := by
    unfold Z
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    by_cases ha : act e p c <;> by_cases hb : act f l c <;> norm_num [ha,hb]
  have hh := expect_le_expect (s := univ) fun c _ => hz c
  rw [expect_add_distrib,show (𝔼 c, bit (act e p c)) = 1/4 from Requests.activation Q.triangle,
    show (𝔼 c, bit (act f l c)) = 1/4 from Requests.activation P.triangle] at hh
  rw [hq,card_singleton,Nat.cast_one]
  linarith only [hh]

theorem draft_self {z : ℚ} (N : K.Scaled S (fun _ _ _ => False) z)
    (hz : z ≤ 86) (ho : ∀ p ∈ S, ∀ a, ¬ C.ExteriorOption p a) : K.DraftOutcome S := by
  refine .stop (BlockKit.DraftPlan.scaled h.feasible D.single
    (D.basic_local h N (fun _ _ _ I => ho _ I.2.2.1 _)) (by decide)
      (C.no_lights S) (fun _ _ _ _ hf => hf.elim) (by simpa using hz))

open Tuza.Requests in
theorem draft_spoke (H : C.BaseKey g r) (he : C.fullTriangles e = C.basicTriangles e)
    (B : C.BasicSpoke e T) : K.DraftOutcome S := by
  obtain ⟨hr, a, _, ht⟩ := D.first.basic
  obtain ⟨_, b, _, hu⟩ := D.second.basic
  obtain ⟨p, _, _, hp⟩ := (show C.ExteriorOption g r from ⟨hr, H⟩).triangle
  have hh := common_red_cost h D.single D.left D.third D.eg ht hp (C := C) (.inl hr)
  let P : Tuza.Requests.Purchase Unit V := fun coin s c =>
    longI Unit f b coin s c ∪ twoRed Unit e a g p r coin s c
  let t : Draw Unit := fun _ => 0
  refine .stop ⟨TicketSite.nil C D.single,fun coin _ => P coin t,
    fun j => False.elim (notMem_empty _ j.property),?_,?_,?_⟩
  · exact fun _ => ((longI_local Unit f b t).binary (twoRed_local Unit e a g p r t)).mono
      (by decide)
  · have hcost : Tuza.Requests.bill (twoRed Unit e a g p r) = 87/2 := by
      rw [twoRed,bill_buy,charge_always]
      unfold Tickets.mass at hh
      rw [hh]
      norm_num
    have hprice : markBill (C := C) (fun coin _ => P coin t) = Tuza.Requests.bill P := by
      let R (coin : Bool) := 𝔼 c, ((P coin t c).card : ℚ)
      have hs (coin) (u : Draw Unit) : (𝔼 c, ((P coin u c).card : ℚ)) = R coin := rfl
      simp only [markBill,Tuza.Requests.bill,price,hs,Fintype.expect_const]
      exact (branches R).symm
    have hb := bill_union (longI Unit f b) (twoRed Unit e a g p r)
    rw [longI_bill Unit hu,hcost] at hb
    rw [hprice,TicketSite.nil_fee]
    change Tuza.Requests.bill P ≤ _ at hb
    linarith
  intro coin σ c T m q I _ hn hd
  exfalso
  apply duo_hits _ hd
  have hm := I.2.2.1
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · obtain ⟨ha, hr⟩ := one_short K coin σ c I hn h.feasible D.single D.first ht he
    exact ⟨r, mem_union_right _ (mem_buy (.inl ha)), hr⟩
  · exact (longI_hit K coin σ c I hn h.feasible D.second hu
      (D.spoke_unchanged h H B).1 Unit t).left
  obtain rfl := (D.spoke_unchanged h H B).2 q (D.gap_color h H I)
  obtain ⟨hr,ha⟩ := I.old_hit hp hr hn
  exact ⟨q,mem_union_right _ (mem_buy (.inr ha)),hr⟩

theorem draft_changed {z : ℚ} {n m : ℕ} (H : C.BaseKey g r)
    (ht : K.DraftHome S z) (hg : (C.fullTriangles g).card ≤ n)
    (he : (C.fullTriangles e).card ≤ m) (hf : C.exteriorBases f = ∅)
    (hp : 72 * rate m + z + n * (27 / 4) + Offer.dispensableX.price ≤ 86) :
    K.DraftOutcome S := by
  obtain ⟨Z,hl,hz,hc⟩ := duo_purchase h.feasible D.single D.left (Subset.refl (C.fullTriangles e))
  have hh : C.OnlySingles S f :=
    fun _ hT => D.partner_second h ⟨D.first.basic.1,H⟩ (D.no_same h H) hT
  refine D.draft_one h ht (D.gap_lights h hg) hh (Subset.refl _) ?_ Z hl
    (hz.trans (mul_le_mul_of_nonneg_left (duo_rate he) (by norm_num)))
    (fun σ c T k I hn => hc K σ c T I.full hn)
    .dispensableX (DraftSide.option D.third D.fg.symm ⟨D.first.basic.1,H⟩ (D.no_same h H))
    (.inl (by decide +kernel)) hp
  intro σ c T k I hn
  exact I.basic ((I.at_outer h.feasible hn).1.resolve_right fun ha =>
    notMem_empty _ (hf ▸ I.option ha))

include hi in
theorem draft_different (H : C.BaseKey g r) (hp : ¬C.DuoPrime S) :
    K.DraftOutcome S := by
  rcases D.oriented_cases h hi K H with ⟨J,_⟩ | ⟨k,Q,hf,he,_⟩ | ⟨he,hg,hsp|pr⟩
  · have hd := D.no_same h H
    have he := (D.both_third h hi hd H J).1
    have hf := (D.swap.both_third h hi hd.symm J H).1
    exact D.draft_changed h K H (D.two_ends h hi K H J).draft_home
      (D.third_lists h hd).2.2 (m := 1) (by rw [he,D.count_first])
      (no_exterior_full h D.single D.right hf) (by decide +kernel)
  · have hf' : C.exteriorBases f = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun T hT => notMem_empty _ (hf ▸ (mem_exteriorBases.mp hT).1)
    by_cases hk : k ∈ extended G F
    · exact D.draft_marked h hi K H Q hk
    exact D.draft_changed h K H (D.draft_exterior_tail h hi K H Q hk)
      (D.unique_third h hi H Q).2 he hf' (by decide +kernel)
  · obtain ⟨T,B⟩ := hsp
    exact D.draft_spoke h K H he B
  exact False.elim (hp ⟨_,_,_,_,_,D,H,he,hg,pr⟩)


end ShortDuo

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r) (K : C.BlockKit)
include D h hi

theorem draft_shared (H : C.ExteriorOption g k) (A : C.BaseKey e a) :
    K.DraftOutcome S := by
  obtain ⟨_,hf,hp⟩ := D.shared_total h hi K H A
  have he : C.OnlySingles S e := fun _ ht => D.basic_common h H ht
  have hF : C.OnlySingles S f := fun _ ht => D.swap.basic_common h H ht
  have hh := (all_lights D.single D.left (he.free h.feasible D.single D.left)).union
    (all_lights D.single D.third D.gap_free)
  have ho : ∀ p ∈ S, C.exteriorBases p ⊆ C.exteriorBases e ∪ C.exteriorBases g := by
    intro p hm
    rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact subset_union_left
    · rw [no_exterior_full h D.single D.right hf]
      exact empty_subset _
    exact subset_union_right
  let n := (C.exteriorOptions e).card + (C.exteriorOptions g).card
  let o : Offer := if n = 4 then .doubled else .dispensableX
  refine D.draft_both h hp.draft_home hh he hF ho o
    (DraftSide.option D.third D.eg.symm H (D.old_ne h H.2))
    (DraftSide.option D.third D.fg.symm H (D.old_ne h H.2)) ?_ ?_
  · unfold o
    split
    · rename_i h4
      have ho' := D.four_options h hi H A (le_of_eq h4.symm)
      have hS := (h.feasible.valid _ D.single).subset (mem_singleton_self _)
      have heq : S = {e,g,f} := (D.different_face h).trans (by rw [pair_comm])
      obtain ⟨α,x,y,rfl,rfl,rfl,rfl⟩ := named_contact hS heq
      obtain ⟨u,v,M⟩ := DoubleOption.of_two h.feasible D.single ho'
      exact .inr ⟨rfl,α,x,y,u,v,rfl,M⟩
    exact .inl (by decide +kernel)
  unfold pairedDebit o n
  rw [Nat.cast_add]
  split <;> linarith

theorem draft_one_mark (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (A : C.ExteriorOption e a) : K.DraftOutcome S := by
  obtain ⟨k,hk⟩ := base_triangles_nonempty (hg.mono (D.gap_has_base h A))
  have he : C.OnlySingles S e := by
    intro T ht
    obtain ⟨p,hp,rfl⟩ := D.first.only ht
    obtain ⟨U,hU,hn,hm⟩ := C.base_loose_single h D.single D.third D.left D.eg.symm hk hp
      (a := r) (.inl ⟨D.first.basic.1,rfl⟩) (C.mem_basicTriangles.mp ht).1 (D.old_ne h hk).symm
    exact ⟨_,hU,hn,not_disjoint_iff.mpr ⟨_,by simp,hm⟩⟩
  obtain ⟨p,d,hp,ht⟩ := A.triangle
  have L : C.Lights S {{e,p,a}} 1 := by
    refine ⟨?_,by simp⟩
    intro T hT
    obtain rfl := mem_singleton.mp hT
    exact ⟨_,D.left,mem_exteriorBases.mpr
        ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,hp,.inl A.1,rfl⟩,_,by simp,A.1⟩,
      he.free h.feasible D.single D.left⟩
  refine .stop (BlockKit.DraftPlan.scaled h.feasible D.single (D.mark_local h hi hg ho K A)
    (by decide) L ?_ (by norm_num))
  rintro T _ _ I ⟨rfl,rfl⟩
  exact mem_singleton.mpr (I.at_given A.1 ht)

theorem draft_marks (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) :
    K.DraftOutcome S := by
  by_cases he : ∃ a, C.ExteriorOption e a
  · obtain ⟨a,A⟩ := he
    exact D.draft_one_mark h hi K hg ho A
  by_cases hf : ∃ a, C.ExteriorOption f a
  · obtain ⟨a,A⟩ := hf
    exact D.swap.draft_one_mark h hi K hg ho A
  suffices ha : ∀ p ∈ S, ∀ a, ¬C.ExteriorOption p a from
    D.draft_self h K (D.closed_total h hi K ha) (by norm_num) ha
  intro p hp a ha
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact he ⟨_,ha⟩
  · exact hf ⟨_,ha⟩
  exact ho a ha


end ShortDuo

end
end Tuza.ColorPlan
