import Tuza.DuoHybrid

/-! # The net charge when a priority join forces the second red -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z u v : V}

include h in
theorem TicketUse.duo_member (A : C.TicketUse x u α) :
    {s(α,x),s(x,u),s(α,u)} ∈ C.exteriorBases s(α,x) := by
  obtain ⟨_,ha⟩ := A.base
  refine mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
    ⟨?_,_,_,_,ha,.inl A.red.rev.out,rfl⟩,_,by simp,A.red.rev.out⟩
  rw [←tri_edges,tri_rotate]
  exact A.triangle h.feasible

namespace DuoTriple
variable (W : C.DuoTriple α x y u v)
  (A : C.ShortDuo S s(α,x) s(α,y) g r s(α,v))
  {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
include h W A

theorem hybrid_left (B : C.Primary s(α,x) p r) (he : (C.exteriorBases s(α,x)).card = 2)
    (I : C.Incidence S T s(α,x) k) (hn : ¬K.secured true σ c T)
    (hs : Disjoint T (hybrid s(α,x) s(α,y) p s(x,v) s(y,v) s(α,v) c)) :
    T = {s(α,x),s(x,u),s(α,u)} := by
  have hb := C.single_edge_blue h.feasible A.single A.left
  rcases (I.at_outer h.feasible hn).1 with H|H
  · obtain rfl := B.singleton A.count_first (I.basic H)
    exact False.elim (hybrid_hits r (.inl ⟨rfl,BlockKit.unpaid_act hn hb B.trial.blue⟩) hs)
  have hne : s(α,u) ≠ s(α,v) := by rw [ne_eq,Sym2.eq_iff]; have := W.ne; grind only
  rw [←card_exteriorOptions A.single A.left] at he
  have heq : ({s(α,u),s(α,v)} : Finset _) = C.exteriorOptions s(α,x) :=
    eq_of_subset_of_card_le (insert_subset (mem_exteriorOptions.mpr (W.xu.duo_option h.feasible))
      (singleton_subset_iff.mpr (mem_exteriorOptions.mpr (W.xv.duo_option h.feasible))))
      (by rw [card_pair hne,he])
  have hk := mem_exteriorOptions.mpr H
  rw [←heq,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact I.at_given H.1 ((C.mem_baseTriangles.mp (mem_exteriorBases.mp (W.xu.duo_member h)).1).1)
  obtain rfl := I.at_given (p := s(x,v)) H.1 ((C.mem_baseTriangles.mp (mem_exteriorBases.mp (W.xv.duo_member h)).1).1)
  exact False.elim (hybrid_hits r (.inr (.inl ⟨rfl,BlockKit.unpaid_act hn hb
    (W.xv.base.blue h.feasible)⟩)) hs)

theorem hybrid_right (hf : (C.exteriorBases s(α,y)).card = 1)
    (I : C.Incidence S T s(α,y) k) (hn : ¬K.secured true σ c T)
    (hs : Disjoint T (hybrid s(α,x) s(α,y) p s(x,v) s(y,v) s(α,v) c)) :
    T = {s(α,y),s(y,u),s(α,u)} := by
  have hb := C.single_edge_blue h.feasible A.single A.right
  rcases A.swap.duo_old h.feasible I hn W.yv with rfl|H
  · exact False.elim (hybrid_hits r (.inr (.inr ⟨rfl,BlockKit.unpaid_act hn hb W.yv.trial.blue⟩)) hs)
  exact card_le_one.mp hf.le _ H _ (W.yu.duo_member h)

end DuoTriple

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}

include h hi

theorem duo_hybrid_net (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 1)
    (hp : C.DuoPriority (X.entry i) f s) (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P D L M i (195/2) := by
  obtain ⟨α,x,y,u,v,_,rfl,rfl,rfl,W⟩ := A.triple_form h hi he.ge hf.ge hp
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨_,_,E,J⟩ := A.both_grow h hi he.ge hf.ge
  let Z := DuoTriple.hybrid s(α,x) s(α,y) p s(x,v) s(y,v) s(α,v)
  let R : Finset (Edges V) := {{s(α,x),s(x,u),s(α,u)},{s(α,y),s(y,u),s(α,u)}}
  have hh : ∀ T ∈ R, C.LightEligible (X.entry i) T := by
    intro T ht
    simp only [R,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact ⟨_,A.left,W.xu.duo_member h,OnlySingles.free h.feasible A.single A.left E⟩
    exact ⟨_,A.right,W.yu.duo_member h,OnlySingles.free h.feasible A.single A.right J⟩
  obtain ⟨Y,hc,hr,_,hd⟩ := TicketSite.light_receipt h.feasible A.single hh
  refine ⟨Y,X.fixed_home K P D L M Y.netFee rfl Y hr Z (A.empty_tail h K hg).home_at
    (X.empty_bill K P D L i) (fun w t b c T h => (hm w t b c T h).elim) ?_ ?_⟩
  · intro σ c T d k I _ hn hs
    left
    apply hd K σ c T _ hn
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem_insert.mpr (.inl (W.hybrid_left h A B he I hn hs))
    · exact mem_insert_of_mem (mem_singleton.mpr (W.hybrid_right h A hf I hn hs))
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  have hy := hr.net_cap
  rw [hc] at hy
  have hc' : (R.card : ℚ) ≤ 2 := by exact_mod_cast (show R.card ≤ 2 from card_le_two)
  rw [add_zero]
  rw [show (195:ℝ)/2 = ((195/2:ℚ):ℝ) by norm_num,Rat.cast_le]
  unfold Z
  linarith only [hy,hc',W.hybrid_total h B]

end RegularIndex
end
end Tuza.ColorPlan
