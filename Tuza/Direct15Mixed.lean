import Tuza.Direct15Early
import Tuza.Draft22Rows
import Tuza.Direct16Safe

/-! # Section 17. A light H and a conditional J
At a long demand with a basic spoke, J has the heads price only on
activation without C. No light ticket is used there. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15.Pair
open Finset Sym2 FullCut Tuza.Requests Draft14
open Tuza.Credits (Permission bit)
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (P : X.Plans)
    (D B : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {S T R W Z : Edges V} {e f r k : Sym2 V} {b : Bool} {s : Coin V}
    {a p q g m d t l n u w : Sym2 V}



theorem two_tickets {N M : C.TicketSite S} (hN : N.contacts = {T}) (hM : M.contacts = {R})
    (hr : N.DuoRoles) (hr' : M.DuoRoles) (hne : T ≠ R) :
    ∃ Y : C.TicketSite S, Y.DuoRoles ∧ Y.fee ≤ 27/2 ∧
      ∀ W b c, N.Due W b c ∨ M.Due W b c → Y.Due W b c := by
  let x : N.contacts := ⟨T,by simp [hN]⟩
  let y : M.contacts := ⟨R,by simp [hM]⟩
  let E : Finset (Edges V) := {T,R}
  let row (j : E) := if j.val = T then N.request x else M.request y
  have hl (j : E) : ((row j).role = .light ∨ (row j).role = .heads) ∧ (row j).paired = false := by
    unfold row
    split
    · exact hr _
    exact hr' _
  have hn (j : E) : (row j).role ≠ .both := by
    rcases (hl j).1 with hh|hh <;> simp [hh]
  have hh (j : E) : (row j).contact = j.val := by
    unfold row
    split
    · rename_i hj
      rw [N.id,hj]
    rename_i hj
    rw [M.id]
    exact (mem_singleton.mp ((mem_insert.mp j.property).resolve_left hj)).symm
  have hu (j : E) : (row j).demand ∈ S := by
    unfold row
    split
    · exact N.demand _
    exact M.demand _
  let Y : C.TicketSite S := ⟨N.single,E,row,hh,hu,fun j _ h => (hn j h).elim⟩
  refine ⟨Y,hl,?_,?_⟩
  · have hc : Fintype.card E = 2 := by rw [Fintype.card_coe,card_pair hne]
    refine le_trans (b := ∑ _j : E, (27/4 : ℚ)) ?_ ?_
    · apply sum_le_sum
      intro j _
      change (row j).role.rate ≤ _
      rcases (hl j).1 with hh|hh <;> norm_num [hh,TicketRole.rate]
    rw [sum_const,card_univ,hc]
    norm_num
  intro W b c hw
  rcases hw with ⟨j,rfl,hj⟩|⟨j,rfl,hj⟩
  · obtain rfl : x = j := Subtype.ext (mem_singleton.mp (hN ▸ j.property : j.val ∈ ({T} : Finset _))).symm
    have he : Y.request ⟨T,by simp [Y,E]⟩ = N.request x := by simp [Y,row]
    exact ⟨_,by rw [he],by rw [he]; exact hj⟩
  obtain rfl : y = j := Subtype.ext (mem_singleton.mp (hM ▸ j.property : j.val ∈ ({R} : Finset _))).symm
  have he : Y.request ⟨R,by simp [Y,E]⟩ = M.request y := by simp [Y,row,hne.symm]
  exact ⟨_,by rw [he],by rw [he]; exact hj⟩

include h in
theorem no_spoke (hs : {S} ∈ F) (he : e ∈ S)
    (hh : SinglePartner F S T) : ¬C.BasicSpoke e T := by
  rintro ⟨ht,p,r,⟨i,hi,hp,_⟩,hred,rfl⟩
  obtain ⟨R,hr,hne,hd⟩ := hh
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
  rw [mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact hne (singleton_injective (h.feasible.owner hr hs (by simpa using hx') (by simpa using he)))
  · have hi' := h.feasible.owner (mem_sdiff.mp (mem_filter.mp hi).1).1 hr hp (by simpa using hx')
    have hc := (mem_filter.mp hi).2
    simp [hi'] at hc
  exact hred (mem_union_left _ (IsFeasible.single_sub hr hx'))

variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d t)
    (ho : t ∉ extended G F) (hn : t ≠ r)
    (J : C.SideBase S m f w l u) (D₁ : C.Primary f p r) (Z₁ : C.Primary f q t)
include h A H ho hn J D₁ Z₁ in
theorem second_ticket (hu : u ∉ extended G F) :
    ∃ N : C.TicketSite S, N.contacts = {{f,w,u}} ∧ N.DuoRoles ∧
      ∀ (K : C.BlockKit) σ c, ¬K.secured true σ c {f,w,u} → ¬act f q c →
        N.Due {f,w,u} true c := by
  have hd := A.different_partners h H ho hn (.inl rfl) D₁.triangle D₁.partner
  have hsingle : ∀ T, C.BasicSpoke f T → T = {f,q,t} := by
    intro T hT
    rcases A.long_basic h H ho hn D₁ Z₁ hT.basic with rfl|he
    · exact (no_spoke h A.single A.first hd hT).elim
    exact he
  rcases Z₁.other h A.single A.first with hq|hs
  · have hnamed : C.NamedSpoke f q t := ⟨⟨_,A.single,A.first⟩,hq,ho,Z₁.triangle⟩
    have hh := hnamed.conditional h.feasible A.single A.first A.first (J.exterior hu)
      J.triangle (.inl rfl) hsingle (fun hh => (hh rfl).elim)
    obtain ⟨N,hN,hr,_,hbuy⟩ := TicketSite.conditional_receipt h.feasible A.single (act f q)
      (U := {{f,w,u}}) (by intro T ht; obtain rfl := mem_singleton.mp ht; exact hh)
    exact ⟨N,hN,hr,fun K σ c => hbuy K σ c _ (mem_singleton_self _)⟩
  have he : ¬C.HasBasicSpoke f := by
    rintro ⟨T,hT⟩
    obtain rfl := hsingle T hT
    exact no_spoke h A.single A.first hs hT
  have hL : C.LightEligible S {f,w,u} :=
    ⟨f,A.first,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨J.triangle,_,_,_,J.call,J.red,rfl⟩,u,by simp,hu⟩,he⟩
  obtain ⟨N,hN,hr,_,hbuy⟩ := TicketSite.light_receipt h.feasible A.single
      (U := {{f,w,u}}) (by intro T ht; obtain rfl := mem_singleton.mp ht; exact hL)
  exact ⟨N,hN,hr,fun K σ c hh _ => hbuy K σ c _ (mem_singleton_self _) hh⟩

include h A H ho hn J D₁ Z₁ in
theorem tickets :
    ∃ N : C.TicketSite S, N.DuoRoles ∧ N.fee ≤ 27/2 ∧
      (∀ (K : C.BlockKit) σ c, ¬K.secured true σ c {m,a,t} → N.Due {m,a,t} true c) ∧
      (∀ (K : C.BlockKit) σ c, ¬K.secured true σ c {f,w,u} → ¬act f q c →
        N.Due {f,w,u} true c) := by
  obtain ⟨N,hN,hr,hfee,hbuy⟩ := TicketSite.light_receipt h.feasible A.single
    (U := {{m,a,t}}) (by intro T ht; obtain rfl := mem_singleton.mp ht; exact A.third_light H ho)
  by_cases hu : u ∉ extended G F
  · obtain ⟨M,hM,hr',hbuy'⟩ := second_ticket h A H ho hn J D₁ Z₁ hu
    have hne : ({m,a,t} : Edges V) ≠ {f,w,u} := by
      intro he
      have hm : m ∈ ({f,w,u} : Edges V) := by rw [←he]; simp
      rw [mem_insert,mem_insert,mem_singleton] at hm
      rcases hm with hh|rfl|rfl
      · exact A.fm hh.symm
      · exact J.contact.miss h.feasible A.single A.last rfl
      exact hu (mem_union_left _ (IsFeasible.single_sub A.single A.last))
    obtain ⟨Y,hY,hc,hd⟩ := two_tickets hN hM hr hr' hne
    exact ⟨Y,hY,hc,
      fun K σ c hh => hd _ _ _ (.inl (hbuy K σ c _ (mem_singleton_self _) hh)),
      fun K σ c hh hn => hd _ _ _ (.inr (hbuy' K σ c hh hn))⟩
  refine ⟨N,hr,by rw [hfee]; norm_num,fun K σ c => hbuy K σ c _ (mem_singleton_self _),?_⟩
  intro K σ c hh _
  have ha := BlockKit.unpaid_act hh (C.single_edge_blue h.feasible A.single A.first)
    (J.call.blue h.feasible)
  exact (hh ⟨u,by simp,.inr (K.paid_head h.feasible σ (J.red.resolve_left hu)
    (red_same J.triangle c ha))⟩).elim
end
end Tuza.ColorPlan.RegularIndex.Direct15.Pair
