import Tuza.DuoCheapZero
/-! # One shared red on the two short lists -/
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
open Credits (bit)
open scoped Classical

namespace DuoTriple

variable (hs : {tri α x y} ∈ F) (U : C.TicketUse x v α)
  (H : C.Primary s(α,y) s(y,v) s(α,v))
include h hs U H

theorem shared_saving (A : C.Primary s(α,x) p r) :
    1/16 ≤ mass (discount s(α,x) s(α,y) p s(x,v) s(y,v)) := by
  obtain ⟨z,b,_,_,hαz,hxz,hyz,_,hzv,hz⟩ := inactive_left h hs U U A
  have hαx := (U.single.rev.adj h.feasible).ne
  have hαy := (show G.Adj α y from h.feasible.occupied_edges
    (IsFeasible.single_sub hs (tip_edge α x y))).ne
  have hαv := U.red.rev.adj.ne
  have hxy := (show G.Adj x y from h.feasible.occupied_edges
    (IsFeasible.single_sub hs (by simp [tri] : s(x,y) ∈ _))).ne
  have hxv := (U.base.adj h.feasible).ne
  have hyv := (show G.Adj y v from triangle_subset_edges G H.triangle (by simp : s(y,v) ∈ _)).ne
  let bits (a : V) := if a = z then b else if a = v then true else false
  let U : Finset V := {x,y,z,v}
  have hU : α ∉ U := by simp [U,hαx,hαy,hαz,hαv]
  have hc : U.card = 4 := by
    unfold U
    rw [card_insert_of_notMem,card_insert_of_notMem,card_pair]
    all_goals simp; grind only
  have hh := all_spins α U bits hU
  rw [hc,show Credits.halfPow 4 = 1/16 by decide +kernel] at hh
  rw [←hh]
  apply mass_le
  intro c H
  simp only [U,forall_mem_insert] at H
  simp [bits,hxz,hxv,hyz,hyv,hzv.symm] at H
  obtain ⟨hx,hy,hz',hv⟩ := H
  exact ⟨hz c hx hz',(DoubleOption.active_state hx hv hx).1,(DoubleOption.active_state hy hv hy).1⟩

theorem shared_total (A : C.Primary s(α,x) p r) :
    72 * (𝔼 c, ((hybrid s(α,x) s(α,y) p s(x,v) s(y,v) s(α,v) c).card : ℚ)) ≤ 81/2 := by
  have hf : C.Tests s(α,x) {p,s(x,v)} := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact A.trial
    exact Four.option_trial h.feasible U
  have hh := demand_rate h.feasible (U.single.rev.adj h.feasible) hf
  have hl := Credits.halfPow_anti (show ({p,s(x,v)} : Finset _).card ≤ 2 from card_le_two)
  rw [show Credits.halfPow 2 = 1/4 by decide +kernel] at hl
  have he := expect_le_expect (s := univ) fun c _ =>
    hybrid_cost s(α,x) s(α,y) p s(x,v) s(y,v) s(α,v) c
  rw [expect_add_distrib,expect_add_distrib] at he
  have hd := shared_saving h hs U H A
  have hy := Requests.activation H.triangle
  unfold mass at hd hh hy
  linarith only [hd,he,hy,hh,hl]

end DuoTriple

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V) (M : Contract C)

include h in
theorem duo_shared_single (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1)
    (H : C.ExteriorOption e s) (hn : ¬C.HasBasicSpoke f)
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P D L M i 91 := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,Q⟩ := A.second.basic.primary
  obtain ⟨b,d,J⟩ := H.side A.left A.ef
  have hprice : 72 * (𝔼 c, ((DuoTriple.hybrid e f p b q s c).card : ℚ)) ≤ 81/2 := by
    obtain ⟨α,x,y,hS,rfl,rfl⟩ := triangle_common_order
      ((h.feasible.valid _ A.single).subset (mem_singleton_self _)) A.left A.right A.ef
    have hs := hS ▸ A.single
    have hxy := (show G.Adj x y from h.feasible.occupied_edges
      (IsFeasible.single_sub hs (by simp [tri] : s(x,y) ∈ _))).ne
    obtain ⟨v,rfl,rfl,rfl⟩ := two_red_sides hs H.1 J.triangle Q.triangle hxy
    have Y : TicketOuter G F α v :=
      ⟨triangle_subset_edges G J.triangle (by simp : s(α,v) ∈ _),H.1⟩
    have U : C.TicketUse x v α := ⟨⟨_,J.call⟩,⟨_,hs,by rw [eq_swap];simp [tri]⟩,Y.rev⟩
    exact DuoTriple.shared_total h hs U Q B
  have hh : ∀ T ∈ C.exteriorBases f, C.LightEligible (X.entry i) T :=
    fun _ ht => ⟨_,A.right,ht,hn⟩
  obtain ⟨Y,hc,hr,_,hd⟩ := TicketSite.light_receipt h.feasible A.single hh
  refine ⟨Y,X.fixed_home K P D L M Y.netFee rfl Y hr (DuoTriple.hybrid e f p b q s)
    (A.empty_tail h K hg).home_at (X.empty_bill K P D L i)
    (fun w t b c T h => (hm w t b c T h).elim) ?_ ?_⟩
  · intro σ c T m k I _ hu ha
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rcases A.duo_old h.feasible I hu B with rfl|ht
      · exact False.elim (DuoTriple.hybrid_hits r (.inl
          ⟨rfl,BlockKit.unpaid_act hu I.2.2.2.1 B.trial.blue⟩) ha)
      obtain rfl := sole_option he H J.triangle ht
      exact False.elim (DuoTriple.hybrid_hits r (.inr (.inl
        ⟨rfl,BlockKit.unpaid_act hu I.2.2.2.1 (J.call.blue h.feasible)⟩)) ha)
    · rcases A.swap.duo_old h.feasible I hu Q with rfl|ht
      · exact False.elim (DuoTriple.hybrid_hits r (.inr (.inr
          ⟨rfl,BlockKit.unpaid_act hu I.2.2.2.1 Q.trial.blue⟩)) ha)
      exact .inl (hd K σ c T ht hu)
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  have hy := hr.net_cap
  rw [hc,hf] at hy
  rw [add_zero,show (91:ℝ) = ((91:ℚ):ℝ) by norm_num,Rat.cast_le]
  norm_num at hy
  linarith only [hy,hprice]

end RegularIndex
end
end Tuza.ColorPlan
