import Tuza.DuoForcedMass

/-! # Covering the five contacts for at most 54 on heads -/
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


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace DuoTriple
open DoubleOption
variable (M : C.DuoTriple α x y u v)
    (D : C.ShortDuo S s(α,x) s(α,y) g r s(α,v))
    {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
include h M D

theorem cover_left (A : C.Primary s(α,x) p r) (he : (C.exteriorBases s(α,x)).card = 2)
    (I : C.Incidence S T s(α,x) k) (hn : ¬K.secured true σ c T) :
    ¬Disjoint T (purchase α x y u v p s(y,y) c) := by
  have hb := C.single_edge_blue h.feasible D.single D.left
  apply buys_left α x y u v p s(y,y) r
  rcases (I.at_outer h.feasible hn).1 with B|B
  · obtain rfl := A.singleton D.count_first (I.basic B)
    exact .inl ⟨rfl,BlockKit.unpaid_act hn hb A.trial.blue⟩
  right
  have hne : s(α,u) ≠ s(α,v) := by rw [ne_eq,Sym2.eq_iff]; have := M.ne; grind only
  rw [←card_exteriorOptions D.single D.left] at he
  have heq : ({s(α,u),s(α,v)} : Finset _) = C.exteriorOptions s(α,x) :=
    eq_of_subset_of_card_le (insert_subset (mem_exteriorOptions.mpr (M.xu.duo_option h.feasible))
      (singleton_subset_iff.mpr (mem_exteriorOptions.mpr (M.xv.duo_option h.feasible))))
      (by rw [card_pair hne,he])
  have hk := mem_exteriorOptions.mpr B
  rw [←heq,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · have ht : {s(α,x),s(x,u),s(α,u)} ∈ triangles G := by
      rw [←tri_edges,tri_rotate]
      exact M.xu.triangle h.feasible
    obtain rfl := I.at_given B.1 ht
    exact .inl ⟨rfl,BlockKit.unpaid_act hn hb (M.xu.base.blue h.feasible)⟩
  have ht : {s(α,x),s(x,v),s(α,v)} ∈ triangles G := by
    rw [←tri_edges,tri_rotate]
    exact M.xv.triangle h.feasible
  obtain rfl := I.at_given B.1 ht
  exact .inr ⟨rfl,BlockKit.unpaid_act hn hb (M.xv.base.blue h.feasible)⟩

theorem cover_right (p : Sym2 V) (hf : (C.exteriorBases s(α,y)).card = 1)
    (I : C.Incidence S T s(α,y) k) (hn : ¬K.secured true σ c T) :
    ¬Disjoint T (purchase α x y u v p s(y,y) c) := by
  have hb := C.single_edge_blue h.feasible D.single D.right
  rw [purchase_swap]
  apply buys_left α y x u v s(y,y) p r
  right
  rcases D.swap.duo_old h.feasible I hn M.yv with rfl|B
  · exact .inr ⟨rfl,BlockKit.unpaid_act hn hb M.yv.trial.blue⟩
  have ht : {s(α,y),s(y,u),s(α,u)} ∈ triangles G := by
    rw [←tri_edges,tri_rotate]
    exact M.yu.triangle h.feasible
  obtain rfl := sole_option hf (M.yu.duo_option h.feasible) ht B
  exact .inl ⟨rfl,BlockKit.unpaid_act hn hb (M.yu.base.blue h.feasible)⟩

end DuoTriple

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)


include h hi

theorem duo_forced_cover (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 2) (hf : (C.exteriorBases f).card = 1)
    (hp : C.DuoPriority (X.entry i) f s) : X.MarkClaim K P D L i 98 := by
  obtain ⟨α,x,y,u,v,_,rfl,rfl,rfl,W⟩ := A.triple_form h hi he.ge hf.ge hp
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨Y,hY,hy⟩ := (A.empty_tail h K hg).home_at
  let Z : C.MarkBuy := fun b σ c => if b then DoubleOption.purchase α x y u v p s(y,y) c else Y c σ
  refine ⟨TicketSite.nil C A.single,fun _ => X.noRequests,fun _ _ => Z,?_,?_,
    fun j => False.elim (notMem_empty _ j.property)⟩
  · have hZ : markBill (C := C) Z ≤ 98 := by
      simp only [Z,markBill,↓reduceIte,Bool.false_eq_true,Fintype.expect_const]
      linarith only [hy,W.cost h B]
    simpa only [Fintype.expect_const,X.no_orders P,TicketSite.nil_fee,zero_add,Rat.cast_zero,
      add_zero,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hZ
  intro w b σ c s T d k I hd hn hs
  exfalso
  cases b
  · exact hY c σ T d k I hd hn hs
  change Disjoint T (DoubleOption.purchase α x y u v p s(y,y) c) at hs
  have hm := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact W.cover_left h A B he I hn hs
  · exact W.cover_right h A p hf I hn hs
  exact notMem_empty _ (hg ▸ I.full)

end RegularIndex
end
end Tuza.ColorPlan
