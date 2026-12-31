import Tuza.Direct15Mixed

/-! # Section 17. A different tip with J on the long demand
The shared short red receives the class-P pair price in Section 14.
The 1/16 event for C,J without H uses a single payment on tails. -/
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



def pairBuy (i : Fin (singleCount F)) (f g n p r : Sym2 V) : SplitPurchase V :=
  cancelPair (gate X D B i {g,n,r}) (gate X D B i {f,p,r}) (act g n) (act f p) r

def extraBuy (f q m a w t : Sym2 V) : SplitPurchase V := fun coin _ c =>
  if coin then (if act f q c then {f} else ∅) else shortTail f q m a w t c

def localBuy (i : Fin (singleCount F)) (f g m n p r q a w t : Sym2 V) :
    SplitPurchase V := fun coin s c =>
  pairBuy X D B i f g n p r coin s c ∪ extraBuy f q m a w t coin s c

theorem locality (i : Fin (singleCount F)) (f g m n p r q a w t : Sym2 V) (s : Coin V) :
    Cut.Reads 12 (localBuy X D B i f g m n p r q a w t true s) := by
  have hp : Cut.Reads 8 (pairBuy X D B i f g n p r true s) := by
    unfold pairBuy cancelPair
    apply buy_local
    exact (act_local g n).pair (act_local f p) fun ha hb =>
      (¬gate X D B i {g,n,r} true s ∧ ha) ∨ (¬gate X D B i {f,p,r} true s ∧ hb)
  have he : Cut.Reads 4 (extraBuy f q m a w t true s) := by
    apply (act_local f q).by_one
    intro c d ha
    simp only [extraBuy,↓reduceIte,ha]
  exact hp.binary he

theorem owned (i : Fin (singleCount F)) (f g m n p r q a w t : Sym2 V)
    (s : Coin V) (c : V → Bool) (hh : e ∈ localBuy X D B i f g m n p r q a w t true s c) :
    e = f ∨ e = r := by
  simp only [localBuy,pairBuy,extraBuy,cancelPair,buy,↓reduceIte] at hh
  split_ifs at hh <;> simp at hh <;> tauto

theorem extra_price (hC : {f,q,t} ∈ triangles G) (hH : {m,a,t} ∈ triangles G)
    (hJ : {f,w,u} ∈ triangles G) (hne : ({f,q,t} : Edges V) ≠ {m,a,t})
    (hs : Tickets.mass (fun c => act f q c ∧ act f w c ∧ ¬act m a c) = 1/16) :
    Tuza.Requests.bill (extraBuy f q m a w t) ≤ 171/4 := by
  have hm (c : V → Bool) :
      ((if act f q c then ({f} : Edges V) else ∅).card : ℚ) = bit (act f q c) := by
    by_cases hh : act f q c <;> simp [hh]
  unfold Tuza.Requests.bill Tuza.Requests.price
  rw [branches (fun coin => 𝔼 s, 𝔼 c, ((extraBuy f q m a w t coin s c).card : ℚ))]
  simp only [extraBuy,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,hm]
  have hv := Tuza.Requests.activation hC
  unfold Tickets.mass at hv
  linarith only [hv,shortTail_cost hC hH hJ hne hs]

variable (A : C.ThirdGrowth (X.entry i) f g m r) (H : C.SideBase (X.entry i) f m a d t)
    (ho : t ∉ extended G F) (hn : t ≠ r)
    (J : C.SideBase (X.entry i) m f w l u) (B₁ : C.Primary g n r)
    (D₁ : C.Primary f p r) (Z₁ : C.Primary f q t)

include h A H ho hn J B₁ D₁ Z₁ in
theorem price (i' : Fin (singleCount F)) :
    Tuza.Requests.bill (localBuy X D B i' f g m n p r q a w t) +
      (X.designationFee i' {g,n,r} true + X.designationFee i' {f,p,r} true) + 27/2 ≤ 337/4 := by
  have hne : ({f,q,t} : Edges V) ≠ {m,a,t} := by
    intro heq
    have hm : f ∈ ({m,a,t} : Finset _) := by rw [←heq]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.fm hh
    · exact H.contact.miss h.feasible A.single A.first rfl
    exact ho (mem_union_left _ (IsFeasible.single_sub A.single A.first))
  have J' : C.SideBase (X.entry i) g f w l u := { J with other := A.fg }
  have he := extra_price Z₁.triangle H.triangle J.triangle hne
    (A.long_saving h H ho hn J' Z₁.triangle)
  have hh := B₁.red_diff h D₁ A.single A.second A.first A.fg.symm
  have hc := (matched_red B₁.triangle D₁.triangle hh).ordinary
    (kind X D B i' {g,n,r}) (kind X D B i' {f,p,r})
    (X.splitSide i' {g,n,r}) (X.splitSide i' {f,p,r}) hh r
  rw [fee_eq,fee_eq] at hc
  change 58 + Tuza.Requests.bill (pairBuy X D B i' f g n p r) + _ + _ ≤ _ at hc
  have hu := bill_union (pairBuy X D B i' f g n p r) (extraBuy f q m a w t)
  unfold localBuy
  linarith only [hu,hc,he]

def released (i : Fin (singleCount F)) (f g r : Sym2 V) (Q : X.Orders)
    (s : Coin V) (b : Bool) (T : Edges V) :=
  (T ∈ C.basicTriangles f ∨ T ∈ C.basicTriangles g) ∧ r ∈ T ∧
  SinglePartner F (X.entry i) T ∧
  ((X.ToRegular i T ∧ X.fulfills i T Q b) ∨ (¬X.ToRegular i T ∧ gate X D B i T b s))

structure Receipt (X : C.RegularIndex) (P : X.Plans) (D B : Finset (Fin (singleCount F)))
    (i : Fin (singleCount F)) (f g r : Sym2 V) where
  site : C.TicketSite (X.entry i)
  roles : site.DuoRoles
  orders : X.Orders
  buy : SplitPurchase V
  bound : ∀ s, Cut.Reads 12 (buy true s)
  cost : (Tuza.Requests.bill buy : ℝ) + X.totalOrders P orders + (site.fee : ℝ) ≤ 337/4
  own : ∀ s c, ∀ e ∈ buy true s c, e ∈ X.entry i ∨ e ∉ extended G F
  cover : ∀ (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬K.secured b σ c T → Disjoint T (buy b s c) →
    site.Due T b c ∨ released X D B i f g r orders s b T

include h hi A H ho hn J B₁ D₁ Z₁ in
theorem classify (hJ : ({f,w,u} : Edges V) ∈ C.fullTriangles f \ C.basicTriangles f)
    (I : C.Incidence (X.entry i) T e k) :
    T = {g,n,r} ∨ T = {f,p,r} ∨ T = {f,q,t} ∨ T = {m,a,t} ∨ T = {f,w,u} := by
  have hlim := A.one_extra h hi H ho hn
  have hp := card_pos.mpr (show (C.fullTriangles f \ C.basicTriangles f).Nonempty from ⟨_,hJ⟩)
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · by_cases hT : T ∈ C.basicTriangles e
    · rcases A.long_basic h H ho hn D₁ Z₁ hT with hT|hT
      · exact .inr (.inl hT)
      exact .inr (.inr (.inl hT))
    have hh : (C.fullTriangles e \ C.basicTriangles e).card ≤ 1 := by omega
    exact .inr (.inr (.inr (.inr (card_le_one.mp hh _ (mem_sdiff.mpr ⟨ht,hT⟩) _ hJ))))
  · have hh := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp
      (show (C.fullTriangles e \ C.basicTriangles e).card = 0 by omega))
    exact .inl (A.short_basic B₁ (hh ht))
  rw [A.singleton h H,mem_singleton] at ht
  exact .inr (.inr (.inr (.inl ht)))

include h A H J Z₁ in
theorem other_cover {N : C.TicketSite (X.entry i)}
    (hH : ∀ (K : C.BlockKit) σ c, ¬K.secured true σ c {m,a,t} → N.Due {m,a,t} true c)
    (hJ : ∀ (K : C.BlockKit) σ c, ¬K.secured true σ c {f,w,u} → ¬act f q c →
        N.Due {f,w,u} true c)
    {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    (ht : T = {f,q,t} ∨ T = {m,a,t} ∨ T = {f,w,u})
    (hu : ¬K.secured b σ c T) (hx : Disjoint T (extraBuy f q m a w t b s c)) :
    N.Due T b c := by
  cases b
  · have hit := shortTail_hits (e:=f) (a:=q) (f:=m) (b:=a) (p:=w) (r:=t) (s:=u) c
    suffices Hits (shortTail f q m a w t c) T by
      obtain ⟨e,he,he'⟩ := this
      exact (disjoint_left.mp hx he' he).elim
    rcases ht with rfl|rfl|rfl
    · exact hit.1 (BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.first)
        Z₁.trial.blue)
    · exact hit.2.1 (BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.last)
        (H.call.blue h.feasible))
    exact hit.2.2 (BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.first)
      (J.call.blue h.feasible))
  rcases ht with rfl|rfl|rfl
  · have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.first)
      Z₁.trial.blue
    exact (disjoint_left.mp hx (by simp : f ∈ _) (by simp [extraBuy,ha])).elim
  · exact hH K σ c hu
  exact hJ K σ c hu fun ha => disjoint_left.mp hx (by simp : f ∈ _) (by simp [extraBuy,ha])

include h hi A H ho hn J in
theorem receipt (hJ : ({f,w,u} : Edges V) ∈ C.fullTriangles f \ C.basicTriangles f) :
    Nonempty (Receipt X P D B i f g r) := by
  obtain ⟨n,B₁⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z₁⟩ := hZ.primary
  obtain ⟨p,D₁⟩ := hD.primary
  obtain ⟨N,hr,hfee,hH,hJ'⟩ := tickets h A H ho hn J D₁ Z₁
  obtain ⟨Q,hQ,h₁,h₂⟩ := X.route_pair h hi P i {g,n,r} {f,p,r} true true
  refine ⟨⟨N,hr,Q,localBuy X D B i f g m n p r q a w t,
    locality X D B i f g m n p r q a w t,?_,?_,?_⟩⟩
  · have hprice := (Rat.cast_le (K := ℝ)).mpr (price X h D B A H ho hn J B₁ D₁ Z₁ i)
    have hx := (Rat.cast_le (K := ℝ)).mpr hfee
    push_cast at hprice hQ hx ⊢
    linarith only [hprice,hQ,hx]
  · intro s c e hh
    rcases owned X D B i f g m n p r q a w t s c hh with rfl|rfl
    · exact .inl A.first
    exact .inr B₁.outer
  intro K coin σ c s T x k I hu hm
  obtain ⟨hpair,hextra⟩ := disjoint_union_right.mp hm
  rcases classify X h hi A H ho hn J B₁ D₁ Z₁ hJ I with rfl|rfl|he
  · refine .inr ⟨.inr B₁.basic,by simp,
      A.different_partners h H ho hn (.inr rfl) B₁.triangle B₁.partner,?_⟩
    by_cases hreg : X.ToRegular i {g,n,r}
    · exact .inl ⟨hreg,h₁ coin (.inl rfl)⟩
    refine .inr ⟨hreg,?_⟩
    exact (keep_pair (gate X D B i {g,n,r}) (gate X D B i {f,p,r}) (act g n) (act f p)
      r coin s c (fun hh => disjoint_left.mp hpair (by simp : r ∈ _) hh)).1
      (BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.second) B₁.trial.blue)
  · refine .inr ⟨.inl D₁.basic,by simp,
      A.different_partners h H ho hn (.inl rfl) D₁.triangle D₁.partner,?_⟩
    by_cases hreg : X.ToRegular i {f,p,r}
    · exact .inl ⟨hreg,h₂ coin (.inl rfl)⟩
    refine .inr ⟨hreg,?_⟩
    exact (keep_pair (gate X D B i {g,n,r}) (gate X D B i {f,p,r}) (act g n) (act f p)
      r coin s c (fun hh => disjoint_left.mp hpair (by simp : r ∈ _) hh)).2
      (BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.first) D₁.trial.blue)
  exact .inl (other_cover X h A H J Z₁ hH hJ' he hu hextra)

include h hi A H ho hn in
theorem on_long (hJ : (C.fullTriangles f \ C.basicTriangles f).Nonempty) :
    Nonempty (Receipt X P D B i f g r) := by
  obtain ⟨T,hT⟩ := hJ
  obtain ⟨w,l,u,J,_,rfl⟩ := A.extra h hi H ho (.inl rfl) (fun _ => hn) hT
  exact receipt X h hi P D B A H ho hn J hT

end
end Tuza.ColorPlan.RegularIndex.Direct15.Pair
