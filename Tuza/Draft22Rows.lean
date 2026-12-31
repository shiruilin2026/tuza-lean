import Tuza.Draft20Remaining
import Tuza.ThirdDifferent
import Tuza.ThirdCombined
import Tuza.LocalLong

/-! # Local purchases for the final rows

Keep the original singleton-triple purchase on both branches, even for
basic contacts which have transversals. The two-singleton family has
already made its purchases in §21.
-/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit)
    {i : Fin (singleCount F)} {S T : Edges V}
    {e f g k r p d t b l : Sym2 V}

include h hi in
theorem duo22 (hm : i ∈ Draft21.sites X) : Nonempty (DraftRow K (X.entry i)) := by
  obtain ⟨A⟩ := Draft21.make h hi X K
  exact ⟨A.row ⟨i,hm⟩⟩

include h in
theorem original22 (A : C.TripleOne S e f g r t)
    (hf : C.fullTriangles f = C.basicTriangles f)
    (hg : C.fullTriangles g = C.basicTriangles g)
    (hb : C.baseTriangles e = ∅) : Nonempty (DraftRow K S) := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,D⟩ := A.second.basic.primary
  obtain ⟨m,M⟩ := A.mid.basic.primary
  let P : Tuza.Requests.Purchase Unit V := fun coin s c =>
    longI Unit e m coin s c ∪ twoRed Unit f p g q r coin s c
  let u : Draw Unit := fun _ => 0
  apply BlockKit.DraftOutcome.row
  refine .stop ⟨TicketSite.nil C A.single,fun coin _ => P coin u,
    fun j => False.elim (notMem_empty _ j.property),?_,?_,?_⟩
  · exact fun _ => ((longI_local Unit e m u).binary (twoRed_local Unit f p g q r u)).mono
      (by decide)
  · have hcost := two_cost B.triangle D.triangle (B.red_diff h D A.single A.left A.right A.fg) Unit
    have hprice : markBill (C := C) (fun coin _ => P coin u) = Tuza.Requests.bill P := by
      let R (coin : Bool) := 𝔼 c, ((P coin u c).card : ℚ)
      have hs (coin) (v : Draw Unit) : (𝔼 c, ((P coin v c).card : ℚ)) = R coin := rfl
      simp only [markBill,Tuza.Requests.bill,Tuza.Requests.price,hs,Fintype.expect_const]
      exact (branches R).symm
    have hh := bill_union (longI Unit e m) (twoRed Unit f p g q r)
    rw [longI_bill Unit M.triangle] at hh
    rw [hprice,TicketSite.nil_fee]
    change Tuza.Requests.bill P ≤ _ at hh
    linarith
  intro coin σ c T a k I _ hn hd
  suffices H : Hits (P coin u c) T by
    obtain ⟨w,hw,hw'⟩ := H
    exact (disjoint_left.mp hd hw' hw).elim
  have hm := I.2.2.1
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact (longI_hit K coin σ c I hn h.feasible A.mid M.triangle hb Unit u).left
  · obtain ⟨ha,hr⟩ := one_short K coin σ c I hn h.feasible A.single A.first B.triangle hf
    exact ⟨r,mem_union_right _ (mem_buy (.inl ha)),hr⟩
  obtain ⟨ha,hr⟩ := one_short K coin σ c I hn h.feasible A.single A.second D.triangle hg
  exact ⟨r,mem_union_right _ (mem_buy (.inr ha)),hr⟩

open BlockKit.OfferedPart
variable {a q s : Sym2 V}

/-- A pair sharing a red, with at most one additional contact on the first edge.
The additional tails debit is only 8.25 after the substitution. -/
private theorem pair22 (U : Finset (Edges V)) (hu : U.card ≤ 1)
    (he : e ∈ C.blue) (ha : a ∈ C.blue) (hf : f ∈ C.blue) (hq : q ∈ C.blue)
    (ht : {e,a,r} ∈ triangles G) (hv : {f,q,r} ∈ triangles G)
    (hne : ({e,a,r} : Edges V) ≠ {f,q,r})
    (hex : ∀ T ∈ U, ∃ b t, T = {e,b,t} ∧ b ∈ C.blue ∧ {e,b,t} ∈ triangles G ∧
      Tickets.mass (fun c => act e a c ∧ act e b c ∧ ¬act f q c) = 1/16) :
    K.OfferedPart (fun coin T => coin = false ∧
      (T = {e,a,r} ∨ T = {f,q,r} ∨ T ∈ U)) (33/2 + 33/4 * U.card) 8 := by
  by_cases hU : U = ∅
  · subst U
    simpa using BlockKit.OfferedPart.common (K := K) ht hv hne he ha hf hq false
  obtain ⟨T,rfl⟩ := card_eq_one.mp (show U.card = 1 from
    Nat.le_antisymm hu (card_pos.mpr (nonempty_iff_ne_empty.mpr hU)))
  obtain ⟨b,t,rfl,hb,hj,hd⟩ := hex _ (mem_singleton_self _)
  refine ⟨fun coin _ c => if coin then ∅ else shortTail e a f q b r c,?_,fun _ => ?_,?_⟩
  · simp only [markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const,card_empty,
      card_singleton,Nat.cast_zero,Nat.cast_one]
    linarith only [shortTail_cost ht hv hj hne hd]
  · exact Cut.Reads.const _
  rintro _ σ c T hn hD ⟨rfl,hT⟩
  rw [mem_singleton] at hT
  suffices H : Hits (shortTail e a f q b r c) T by
    obtain ⟨w,hw,hw'⟩ := H
    exact disjoint_left.mp hD hw' hw
  have hit := shortTail_hits (e := e) (a := a) (f := f) (b := q) (p := b) (r := r) (s := t) c
  rcases hT with rfl|rfl|rfl
  · exact hit.1 (BlockKit.unpaid_act hn he ha)
  · exact hit.2.1 (BlockKit.unpaid_act hn hf hq)
  exact hit.2.2 (BlockKit.unpaid_act hn he hb)

section Different

variable (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r)
include A h H ho hn hi

/-- The pair of red substitutions covers every tails incidence. -/
theorem different_tails22 :
    K.OfferedPart (fun coin T => coin = false ∧ ∃ x k, C.Incidence S T x k) (165/4) 16 := by
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have he := C.single_edge_blue h.feasible A.single A.first
  have hf := C.single_edge_blue h.feasible A.single A.second
  have hg := C.single_edge_blue h.feasible A.single A.last
  have hlim := A.one_extra h hi H ho hn
  have hne : ({e,q,t} : Edges V) ≠ {g,p,t} := by
    intro heq
    have hm : e ∈ ({g,p,t} : Finset _) := by rw [← heq]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.fm hh
    · exact H.contact.miss h.feasible A.single A.first rfl
    exact ho (mem_union_left _ (IsFeasible.single_sub A.single A.first))
  have Y := pair22 K (C.fullTriangles f \ C.basicTriangles f) (by omega)
    hf B.trial.blue he D.trial.blue B.triangle D.triangle
    (B.red_diff h D A.single A.second A.first A.fg.symm) (by
      intro T ht
      obtain ⟨b,l,s,J,rfl⟩ := A.actual_short ht
      exact ⟨b,s,rfl,J.call.blue h.feasible,J.triangle,
        (A.short_saving h H ho J B.triangle A.first A.fg.symm D.triangle).1⟩)
  have W := pair22 K (C.fullTriangles e \ C.basicTriangles e) (by omega)
    he Z.trial.blue hg (H.call.blue h.feasible) Z.triangle H.triangle hne (by
      intro T ht
      obtain ⟨b,l,s,J,_,rfl⟩ := A.extra h hi H ho (.inl rfl) (fun _ => hn) ht
      have J' : C.SideBase S f e b l s := {J with other := A.fg}
      exact ⟨b,s,rfl,J.call.blue h.feasible,J.triangle,A.long_saving h H ho hn J' Z.triangle⟩)
  obtain ⟨P,hP,hl,hc⟩ := Y.pair W
  refine ⟨P,hP.trans ?_,hl,?_⟩
  · have hc : ((C.fullTriangles e \ C.basicTriangles e).card : ℚ) +
        (C.fullTriangles f \ C.basicTriangles f).card ≤ 1 := by exact_mod_cast hlim
    linarith only [hc]
  rintro _ σ c T hs hd ⟨rfl,x,k,I⟩
  apply hc _ σ c T hs hd
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · by_cases hT : T ∈ C.basicTriangles x
    · rcases A.long_basic h H ho hn D Z hT with H'|H'
      · exact .inl ⟨rfl,.inr (.inl H')⟩
      exact .inr ⟨rfl,.inl H'⟩
    exact .inr ⟨rfl,.inr (.inr (mem_sdiff.mpr ⟨ht,hT⟩))⟩
  · by_cases hT : T ∈ C.basicTriangles x
    · exact .inl ⟨rfl,.inl (A.short_basic B hT)⟩
    exact .inl ⟨rfl,.inr (.inr (mem_sdiff.mpr ⟨ht,hT⟩))⟩
  rw [A.singleton h H,mem_singleton] at ht
  exact .inr ⟨rfl,.inr (.inl ht)⟩

/-- Remaining different-tip exception after the two common-red purchases.
There must be an *exterior* additional base on the short or the long demand. -/
def ExteriorThird22 (C : ColorPlan G F) (S : Edges V) (e f g : Sym2 V) :=
  ∃ x b l s, (x = e ∨ x = f) ∧ C.SideBase S g x b l s ∧ s ∉ extended G F ∧
    ({x,b,s} : Edges V) ∈ C.fullTriangles x \ C.basicTriangles x

theorem different22 : Nonempty (DraftRow K S) ∨ ExteriorThird22 C S e f g := by
  by_cases hx : ExteriorThird22 C S e f g
  · exact .inr hx
  left
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have hB : C.DraftDuty S {f,a,r} .standard :=
    ⟨⟨⟨f,A.second,B.basic,.inl (by decide +kernel)⟩,
      A.different_partners h H ho hn (.inr rfl) B.triangle B.partner⟩,
      f,A.second,a,r,B,rfl,.option A.last A.gm.symm (H.exterior ho) hn⟩
  have hD' : C.DraftDuty S {e,w,r} .standard :=
    ⟨⟨⟨e,A.first,D.basic,.inl (by decide +kernel)⟩,
      A.different_partners h H ho hn (.inl rfl) D.triangle D.partner⟩,
      e,A.first,w,r,D,rfl,.option A.last A.fm.symm (H.exterior ho) hn⟩
  have hh : ∀ T ∈ ({({g,p,t} : Edges V)} : Finset _), C.LightEligible S T := by
    intro T hT
    obtain rfl := mem_singleton.mp hT
    exact A.third_light H ho
  obtain ⟨R,_,hR,hq,hd⟩ := TicketSite.light_receipt h.feasible A.single hh
  have he := C.single_edge_blue h.feasible A.single A.first
  have W := different_tails22 h hi K A H ho hn
  obtain ⟨P,hP,hl,hc⟩ := W.pair (heads Z.triangle he Z.trial.blue)
  apply BlockKit.DraftOutcome.row
  refine .two hB hD' ⟨R,P,hR,fun σ => (hl σ).mono (by decide),?_,?_⟩
  · rw [hq,card_singleton,Nat.cast_one]
    norm_num [Offer.price,Offer.units]
    linarith
  rintro (_|_) σ c T x k I _ hu hm
  · exact (hc _ σ c T hu hm (.inl ⟨rfl,_,_,I⟩)).elim
  have ht := I.full
  have hb : x = e ∨ x = f → T ∈ C.basicTriangles x := by
    intro hh
    by_contra hn'
    have hT := mem_sdiff.mpr ⟨ht,hn'⟩
    obtain ⟨b,l,s,J,_,rfl⟩ := A.extra h hi H ho hh (fun _ => hn) hT
    have hs : s ∈ extended G F := by_contra fun hn => hx ⟨_,_,_,_,hh,J,hn,hT⟩
    by_cases hk : k ∈ extended G F
    · exact hu (history h I hk)
    exact hk ((C.exterior_tag (I.key_of_red h.feasible (by simp) J.red) hk) ▸ hs)
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · rcases A.long_basic h H ho hn D Z (hb (.inl rfl)) with H'|H'
    · exact .inr (.inr ⟨rfl,H'⟩)
    exact (hc _ σ c T hu hm (.inr ⟨rfl,H'⟩)).elim
  · exact .inr (.inl ⟨rfl,A.short_basic B (hb (.inr rfl))⟩)
  rw [A.singleton h H,mem_singleton] at ht
  exact .inl (hd K σ c T (mem_singleton.mpr ht) hu)

end Different

section Shared
variable (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d r)
    (J : C.SideBase S e f b l t)
    {U : Edges V}

/-- A long heads request specifies a partner edge, not the whole red class. -/
def Requested22 (e : Sym2 V) (U T : Edges V) := ∃ a ∈ U, ∃ s, T = {e,a,s}

include h in
private theorem request22 (he : e ∈ C.blue) (he' : e ∈ G.edgeSet) (D : C.Tests e U) :
    K.OfferedPart (fun coin T => coin = true ∧ Requested22 e U T)
      (33/4 + 39/4 * U.card) 4 := by
  let Z := capped e U (longTake e U)
  have hl : Cut.Reads 4 Z := capped_local (by decide) (fun hU => D.take_local.mono (by omega))
  refine one (fun b => if b then Z else fun _ => False) e ?_ hl ?_
  · have hz : 72 * Tickets.mass Z - 39/4 * U.card ≤ 33/4 := by
      by_cases hc : 3 ≤ U.card
      · simp only [Z,capped,hc,↓reduceIte,cross_price he']
        linarith only [show (3 : ℚ) ≤ U.card by exact_mod_cast hc]
      simpa only [Z,capped,hc,↓reduceIte] using longTake_net h.feasible he' D
    have h0 : Tickets.mass (fun _ : V → Bool => False) = 0 := by simp [Tickets.mass]
    simp only [↓reduceIte,Bool.false_eq_true,h0]
    linarith only [hz]
  rintro _ σ c _ hu ⟨rfl,a,ha,s,rfl⟩
  have hA := BlockKit.unpaid_act hu he (D a ha).blue
  exact ⟨by simp,capped_hit (show longTake e U c from ⟨a,ha,hA⟩) hA.1⟩

include A h H J hi

/-- The short-tail substitution and the purchase of the crossing long
demand pay *all* incidences on tails, including dispensable ones. -/
theorem shared_tails22 :
    K.OfferedPart (fun coin T => coin = false ∧ ∃ x k, C.Incidence S T x k) (187/4) 8 := by
  obtain ⟨a,B⟩ := A.basic.primary
  have he := C.single_edge_blue h.feasible A.single A.first
  have hf := C.single_edge_blue h.feasible A.single A.second
  have hg := C.single_edge_blue h.feasible A.single A.last
  have hne : ({f,a,r} : Edges V) ≠ {g,p,r} := by
    intro heq
    have hm : f ∈ ({g,p,r} : Edges V) := by rw [←heq]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.gm hh
    · exact H.contact.miss h.feasible A.single A.second rfl
    exact A.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single A.second))
  have Y := pair22 K {{f,b,t}} (by simp) hf B.trial.blue hg (H.call.blue h.feasible)
    B.triangle H.triangle hne (by
      intro T ht
      obtain rfl := mem_singleton.mp ht
      exact ⟨b,t,rfl,J.call.blue h.feasible,J.triangle,
        (A.short_saving h H A.basic.1 J B.triangle A.last A.gm H.triangle).1⟩)
  have W := blue_tail (K := K) he (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
  obtain ⟨P,hP,hl,hc⟩ := Y.pair W
  refine ⟨P,hP.trans (by norm_num),hl,?_⟩
  rintro _ σ c T hs hd ⟨rfl,x,k,I⟩
  apply hc _ σ c T hs hd
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I
    exact .inr ⟨rfl,by simp⟩
  · by_cases hT : T ∈ C.basicTriangles x
    · exact .inl ⟨rfl,.inl (A.short_basic B hT)⟩
    have hh := mem_sdiff.mpr ⟨ht,hT⟩
    rw [A.one_short h hi H A.basic.1 J] at hh
    exact .inl ⟨rfl,.inr (.inr hh)⟩
  rw [A.singleton h H,mem_singleton] at ht
  exact .inl ⟨rfl,.inr (.inl ht)⟩

/-- With J marked, pay each incoming heads request at the long edge for
9.75. Only dispensable long incidences without such a request remain. -/
theorem shared_mark22 (hm : t ∈ extended G F) (D : C.Tests e U) :
    K.DraftPlan S (fun coin T => coin = true ∧ C.Dispensable S T ∧
      (∃ k, C.Incidence S T e k) ∧ ¬Requested22 e U T) (-(39/4 * U.card)) := by
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨q,hq⟩ := C.tag_of_red J.red
  have hq' : q ∈ extended G F := by_contra fun hn => hn ((C.exterior_tag hq hn) ▸ hm)
  have he := C.single_edge_blue h.feasible A.single A.first
  have hf := C.single_edge_blue h.feasible A.single A.second
  have hg := C.single_edge_blue h.feasible A.single A.last
  have he' := h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)
  have W := shared_tails22 h hi K A H J
  let E := fun c => act f a c ∨ act g p c
  have Y : K.OfferedPart (fun coin T => coin = true ∧ (T = {f,a,r} ∨ T = {g,p,r})) 27 8 := by
    refine one (fun coin => if coin then E else fun _ => False) r ?_
      ((act_local _ _).pair (act_local _ _) Or) ?_
    · have hE : Tickets.mass E = 3/8 :=
        common_red_cost h A.single A.second A.last A.gm B.triangle H.triangle H.red
      simp only [↓reduceIte,Bool.false_eq_true,hE]
      norm_num [Tickets.mass]
    rintro _ σ c _ hu ⟨rfl,rfl|rfl⟩
    · exact ⟨by simp,.inl (BlockKit.unpaid_act hu hf B.trial.blue)⟩
    exact ⟨by simp,.inr (BlockKit.unpaid_act hu hg (H.call.blue h.feasible))⟩
  obtain ⟨P,hP,hl,hc⟩ := (W.pair (request22 h K he he' D)).pair Y
  refine ⟨TicketSite.nil C A.single,P,fun j => (notMem_empty _ j.property).elim,
    fun σ => (hl σ).mono (by decide),?_,?_⟩
  · rw [TicketSite.nil_fee]
    linarith only [hP]
  rintro (_|_) σ c T x k I _ hu hd
  · exact (hc _ σ c T hu hd (.inl (.inl ⟨rfl,_,_,I⟩))).elim
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · refine .inr ⟨rfl,?_,⟨_,I⟩,fun h => hc _ σ c T hu hd (.inl (.inr ⟨rfl,h⟩))⟩
    by_contra hn
    obtain rfl := A.retained_match h hi H J I hn hq
    exact hu (history h I hq')
  · by_cases hT : T ∈ C.basicTriangles x
    · exact (hc _ σ c T hu hd (.inr ⟨rfl,.inl (A.short_basic B hT)⟩)).elim
    have hh := mem_sdiff.mpr ⟨ht,hT⟩
    rw [A.one_short h hi H A.basic.1 J,mem_singleton] at hh
    subst T
    exact (hu (history h (J.at_single h.feasible A.single hq) hq')).elim
  rw [A.singleton h H,mem_singleton] at ht
  exact (hc _ σ c T hu hd (.inr ⟨rfl,.inr ht⟩)).elim

omit A h H J hi in
private theorem lights22 {R W : Edges V} (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (hR : C.LightEligible S R) (hW : C.LightEligible S W) :
    ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee ≤ 27/2 ∧
      ∀ σ c T, (T = R ∨ T = W) → ¬K.secured true σ c T → P.Due T true c := by
  have hh : ∀ T ∈ ({R,W} : Finset _), C.LightEligible S T := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) <;> assumption
  obtain ⟨P,_,hP,hq,hd⟩ := TicketSite.light_receipt h hs hh
  refine ⟨P,hP,?_,fun σ c T hT => hd K σ c T (by simpa only [mem_insert,mem_singleton] using hT)⟩
  rw [hq]
  have hn : (({R,W} : Finset _).card : ℚ) ≤ 2 := by exact_mod_cast (card_le_two : ({R,W} : Finset _).card ≤ 2)
  linarith only [hn]

/-- The short single-partner subcase with an exterior J. The only
additional heads permission is for the red of J, at a debit of five.
This is the retained R, if present. -/
theorem shared_single22 (ho : t ∉ extended G F) (D : C.Tests e U)
    (hs : C.OnlySingles S f) :
    ∃ R, C.DraftDuty S R .relaxed ∧
    K.DraftPlan S (fun coin T => coin = true ∧ (T = R ∨
      ((∃ k, C.Incidence S T e k) ∧ ¬Requested22 e U T ∧
      (C.Dispensable S T ∨ ∃ a, T = {e,a,t})))) (12 + 5 - 39/4 * U.card) := by
  obtain ⟨a,B⟩ := A.basic.primary
  have hB : C.DraftDuty S {f,a,r} .relaxed :=
    ⟨⟨⟨f,A.second,B.basic,.inl (by decide +kernel)⟩,hs _ B.basic⟩,
      f,A.second,a,r,B,rfl,.inl rfl⟩
  have hJ : C.LightEligible S {f,b,t} :=
    ⟨f,A.second,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨J.triangle,_,_,_,J.call,J.red,rfl⟩,t,by simp,ho⟩,hs.free h.feasible A.single A.second⟩
  obtain ⟨R,hR,hq,hd⟩ := lights22 K h.feasible A.single (A.third_light H A.basic.1) hJ
  have he := C.single_edge_blue h.feasible A.single A.first
  have he' := h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)
  have W := shared_tails22 h hi K A H J
  obtain ⟨P,hP,hl,hc⟩ := W.pair (request22 h K he he' D)
  refine ⟨_,hB,R,P,hR,fun σ => (hl σ).mono (by decide),by linarith only [hP,hq],?_⟩
  rintro (_|_) σ c T x k I _ hu hm
  · exact (hc _ σ c T hu hm (.inl ⟨rfl,_,_,I⟩)).elim
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · refine .inr ⟨rfl,.inr ⟨⟨_,I⟩,fun hr => hc _ σ c T hu hm (.inr ⟨rfl,hr⟩),?_⟩⟩
    by_cases hT : C.Dispensable S T
    · exact .inl hT
    obtain ⟨q,_,_,hh⟩ := A.retained_exterior h hi H J ho I hT
    exact .inr ⟨q,hh⟩
  · by_cases hT : T ∈ C.basicTriangles x
    · exact .inr ⟨rfl,.inl (A.short_basic B hT)⟩
    have hh := mem_sdiff.mpr ⟨ht,hT⟩
    rw [A.one_short h hi H A.basic.1 J,mem_singleton] at hh
    exact .inl (hd σ c T (.inr hh) hu)
  rw [A.singleton h H,mem_singleton] at ht
  exact .inl (hd σ c T (.inl ht) hu)

end Shared

include h hi in
/-- The three individual designations required by the exterior short
addition. Every tails incidence is paid locally. -/
theorem different_three22 (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r) (J : C.SideBase S e f b l s)
    (hs : s ∉ extended G F) :
    ∃ U : Finset (Edges V), U.card ≤ 3 ∧ (∀ T ∈ U, C.DraftDuty S T .standard) ∧
      K.DraftPlan S (fun coin T => coin = true ∧ T ∈ U) (3 * Offer.standard.price) := by
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have hp := A.different_partners h H ho hn (.inr rfl) B.triangle B.partner
  have hB : C.DraftDuty S {f,a,r} .standard :=
    ⟨⟨⟨f,A.second,B.basic,.inl (by decide +kernel)⟩,hp⟩,
      f,A.second,a,r,B,rfl,.option A.last A.gm.symm (H.exterior ho) hn⟩
  have hD' : C.DraftDuty S {e,w,r} .standard :=
    ⟨⟨⟨e,A.first,D.basic,.inl (by decide +kernel)⟩,
      A.different_partners h H ho hn (.inl rfl) D.triangle D.partner⟩,
      e,A.first,w,r,D,rfl,.option A.last A.fm.symm (H.exterior ho) hn⟩
  have ht : s ≠ t := (A.short_distinct h H ho J (.inl ⟨hs,rfl⟩ : C.Tag s s)).2
  have hZ' : C.DraftDuty S {e,q,t} .standard :=
    ⟨⟨⟨e,A.first,Z.basic,.inl (by decide +kernel)⟩,
      A.long_partner h H ho J Z.triangle Z.partner⟩,
      e,A.first,q,t,Z,rfl,.option A.second A.fg.symm (J.exterior hs) ht⟩
  have hS : C.OnlySingles S f := fun T hT => (A.short_basic B hT).symm ▸ hp
  have hJ : C.LightEligible S {f,b,s} :=
    ⟨f,A.second,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨J.triangle,_,_,_,J.call,J.red,rfl⟩,s,by simp,hs⟩,hS.free h.feasible A.single A.second⟩
  obtain ⟨R,hR,hq,hd⟩ := lights22 K h.feasible A.single (A.third_light H ho) hJ
  obtain ⟨P,hP,hl,hc⟩ := different_tails22 h hi K A H ho hn
  refine ⟨{{f,a,r},{e,w,r},{e,q,t}},?_,?_,R,P,hR,fun σ => (hl σ).mono (by decide),?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  · simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> assumption
  · norm_num [Offer.price,Offer.units]
    linarith only [hP,hq]
  rintro (_|_) σ c T x k I _ hu hm
  · exact (hc _ σ c T hu hm ⟨rfl,_,_,I⟩).elim
  have hT := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · have hlim := A.one_extra h hi H ho hn
    rw [A.one_short h hi H ho J,card_singleton] at hlim
    have hh := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp
      (show (C.fullTriangles x \ C.basicTriangles x).card = 0 by omega))
    exact .inr ⟨rfl,by simp only [mem_insert,mem_singleton]; exact .inr (A.long_basic h H ho hn D Z (hh hT))⟩
  · by_cases hU : T ∈ C.basicTriangles x
    · exact .inr ⟨rfl,mem_insert.mpr (.inl (A.short_basic B hU))⟩
    have hh := mem_sdiff.mpr ⟨hT,hU⟩
    rw [A.one_short h hi H ho J,mem_singleton] at hh
    exact .inl (hd σ c T (.inr hh) hu)
  rw [A.singleton h H,mem_singleton] at hT
  exact .inl (hd σ c T (.inl hT) hu)

section Pair
variable (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r)
include A h H ho hn

/-- The manuscript's direct 84.75 payment when J is absent. There is no
permission at either end of the first common red. -/
theorem different_none22 (he : C.fullTriangles e ⊆ C.basicTriangles e)
    (hf : C.fullTriangles f ⊆ C.basicTriangles f) :
    ∃ R : DraftRow K S, R.requests = ∅ ∧ markBill (C := C) R.pay + R.ticket.fee ≤ 339/4 := by
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have hh : ∀ T ∈ ({({g,p,t} : Edges V)} : Finset _), C.LightEligible S T := by
    intro T hT
    obtain rfl := mem_singleton.mp hT
    exact A.third_light H ho
  obtain ⟨R,_,hR,hq,hd⟩ := TicketSite.light_receipt h.feasible A.single hh
  have h1 := C.single_edge_blue h.feasible A.single A.first
  have h2 := C.single_edge_blue h.feasible A.single A.second
  have h3 := C.single_edge_blue h.feasible A.single A.last
  have hne : ({e,q,t} : Edges V) ≠ {g,p,t} := by
    intro heq
    have hm : e ∈ ({g,p,t} : Finset _) := by rw [← heq]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.fm hh
    · exact H.contact.miss h.feasible A.single A.first rfl
    exact ho (mem_union_left _ (IsFeasible.single_sub A.single A.first))
  have Y := BlockKit.OfferedPart.common (K := K) B.triangle D.triangle
    (B.red_diff h D A.single A.second A.first A.fg.symm) h2 B.trial.blue h1 D.trial.blue true
  have W := BlockKit.OfferedPart.common (K := K) Z.triangle H.triangle hne h1 Z.trial.blue h3
    (H.call.blue h.feasible) false
  obtain ⟨P,hP,hl,hc⟩ := (Y.pair W).pair (heads Z.triangle h1 Z.trial.blue)
  have htot : markBill (C := C) P + R.fee ≤ 339/4 := by
    rw [hq,card_singleton,Nat.cast_one]
    simp only [↓reduceIte,Bool.false_eq_true] at hP
    linarith only [hP]
  refine ⟨⟨.standard,∅,by simp,by simp,R,hR,P,fun σ => (hl σ).mono (by decide),
    by simp; linarith only [htot],?_⟩,rfl,htot⟩
  intro coin σ c T x k I _ hu hm
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · rcases A.long_basic h H ho hn D Z (he ht) with hT|hT
    · exact (hc _ σ c T hu hm (.inl (.inl ⟨.inr rfl,.inr hT⟩))).elim
    cases coin
    · exact (hc _ σ c T hu hm (.inl (.inr ⟨.inl rfl,.inl hT⟩))).elim
    exact (hc _ σ c T hu hm (.inr ⟨rfl,hT⟩)).elim
  · exact (hc _ σ c T hu hm (.inl (.inl ⟨.inr rfl,.inl (A.short_basic B (hf ht))⟩))).elim
  rw [A.singleton h H,mem_singleton] at ht
  cases coin
  · exact (hc _ σ c T hu hm (.inl (.inr ⟨.inl rfl,.inr ht⟩))).elim
  exact .inl (hd K σ c T (mem_singleton.mpr ht) hu)

include hi in
/-- For a long exterior J with no long spoke, give the class-P pair a
combined 28, of which 16.5 is already included in the tails payment.
The pair permission is kept distinct from two independent quotes. -/
theorem different_pair22 (J : C.SideBase S g e b l s) (hs : s ∉ extended G F)
    (hJ : ({e,b,s} : Edges V) ∈ C.fullTriangles e \ C.basicTriangles e)
    (hfree : ¬C.HasBasicSpoke e) :
    ∃ T R, C.DraftDuty S T .standard ∧ C.DraftDuty S R .standard ∧ T ≠ R ∧
      K.DraftPlan S (bothRequests T R) (28 - 33/2) := by
  obtain ⟨a,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have hB : C.DraftDuty S {f,a,r} .standard :=
    ⟨⟨⟨f,A.second,B.basic,.inl (by decide +kernel)⟩,
      A.different_partners h H ho hn (.inr rfl) B.triangle B.partner⟩,
      f,A.second,a,r,B,rfl,.option A.last A.gm.symm (H.exterior ho) hn⟩
  have hD' : C.DraftDuty S {e,w,r} .standard :=
    ⟨⟨⟨e,A.first,D.basic,.inl (by decide +kernel)⟩,
      A.different_partners h H ho hn (.inl rfl) D.triangle D.partner⟩,
      e,A.first,w,r,D,rfl,.option A.last A.fm.symm (H.exterior ho) hn⟩
  have hL : C.LightEligible S {e,b,s} :=
    ⟨e,A.first,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨J.triangle,_,_,_,J.call,J.red,rfl⟩,s,by simp,hs⟩,hfree⟩
  obtain ⟨R,hR,hq,hd⟩ := lights22 K h.feasible A.single (A.third_light H ho) hL
  have he := C.single_edge_blue h.feasible A.single A.first
  have Y := different_tails22 h hi K A H ho hn
  obtain ⟨P,hP,hl,hc⟩ := Y.pair (heads Z.triangle he Z.trial.blue)
  refine ⟨_,_,hB,hD',B.red_diff h D A.single A.second A.first A.fg.symm,R,P,hR,
    fun σ => (hl σ).mono (by decide),by linarith only [hP,hq],?_⟩
  rintro (_|_) σ c T x k I _ hu hm
  · exact (hc _ σ c T hu hm (.inl ⟨rfl,_,_,I⟩)).elim
  have hlim := A.one_extra h hi H ho hn
  have hp := card_pos.mpr (show (C.fullTriangles e \ C.basicTriangles e).Nonempty from ⟨_,hJ⟩)
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · by_cases hT : T ∈ C.basicTriangles x
    · rcases A.long_basic h H ho hn D Z hT with hT|hT
      · exact .inr (.inr ⟨rfl,hT⟩)
      exact (hc _ σ c T hu hm (.inr ⟨rfl,hT⟩)).elim
    have hh : (C.fullTriangles x \ C.basicTriangles x).card ≤ 1 := by omega
    exact .inl (hd σ c T (.inr (card_le_one.mp hh _ (mem_sdiff.mpr ⟨ht,hT⟩) _ hJ)) hu)
  · have hh := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp
      (show (C.fullTriangles x \ C.basicTriangles x).card = 0 by omega))
    exact .inr (.inl ⟨rfl,A.short_basic B (hh ht)⟩)
  rw [A.singleton h H,mem_singleton] at ht
  exact .inl (hd σ c T (.inl ht) hu)

end Pair

/-- The two prices below occur only at the five-contact list. The
constructor with three contacts does not assert a two-request bound,
and the paired debit has not been replaced by two standard debits. -/
inductive Different22 (K : C.BlockKit) (S : Edges V) (e f g : Sym2 V) : Prop
  | row : Nonempty (DraftRow K S) → Different22 K S e f g
  | three (U : Finset (Edges V)) : U.card ≤ 3 → (∀ T ∈ U, C.DraftDuty S T .standard) →
      K.DraftPlan S (fun coin T => coin = true ∧ T ∈ U) (3 * Offer.standard.price) →
      Different22 K S e f g
  | paired (T R : Edges V) : C.DraftDuty S T .standard → C.DraftDuty S R .standard → T ≠ R →
      K.DraftPlan S (bothRequests T R) (28 - 33/2) → Different22 K S e f g
  | spoke {b l s : Sym2 V} : C.SideBase S g e b l s → s ∉ extended G F →
      ({e,b,s} : Edges V) ∈ C.fullTriangles e \ C.basicTriangles e →
      C.HasBasicSpoke e → Different22 K S e f g

include h hi in
theorem different_cases22 (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r) : Different22 K S e f g := by
  by_cases he : C.fullTriangles e ⊆ C.basicTriangles e ∧ C.fullTriangles f ⊆ C.basicTriangles f
  · obtain ⟨R,_,_⟩ := different_none22 h K A H ho hn he.1 he.2
    exact .row ⟨R⟩
  rcases different22 h hi K A H ho hn with H'|⟨x,b,l,s,hx,J,hs,hJ⟩
  · exact .row H'
  rcases hx with rfl|rfl
  · by_cases hS : C.HasBasicSpoke x
    · exact .spoke J hs hJ hS
    obtain ⟨T,R,hT,hR,htr,hd⟩ := different_pair22 h hi K A H ho hn J hs hJ hS
    exact .paired T R hT hR htr hd
  have J' : C.SideBase S e x b l s := {J with other := A.fg.symm}
  obtain ⟨U,hu,hT,hd⟩ := different_three22 h hi K A H ho hn J' hs
  exact .three U hu hT hd

end
end Tuza.ColorPlan.RegularIndex.Draft14
