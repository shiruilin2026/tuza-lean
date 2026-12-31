import Tuza.TripleFifth

/-! # Covering the long list and its paired addition by one registered mixed use -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests Tuza.Tickets
variable {p q d t b : Sym2 V} {U W Z : Edges V}

namespace TripleOne
variable (A : C.TripleOne S e f g r t)
include A h


include hi in
theorem fifth_data (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    ∃ (N : C.Nomination) (p q k : Sym2 V), N.role = .late ∧ N.paired = false ∧ N.demand = f ∧
      C.baseTriangles f = {N.contact} ∧ t ∈ N.contact ∧
      C.Primary e p t ∧ C.Trial e q ∧ C.baseTriangles e = {{e,q,k}} ∧
      (∀ c, N.active c → N.lateException c → act e p c ∧ ¬ act e q c) := by
  obtain ⟨a,x,y,rfl,rfl,rfl,rfl⟩ := A.coordinates h.feasible
  obtain ⟨v,rfl,H⟩ := A.long_join h.feasible J
  obtain ⟨W,hW⟩ := hb
  obtain ⟨N,hr,hp,hd,hf,hm,he⟩ := registered h A H hW
  have hw : C.baseTriangles s(x,y) = {W} := eq_singleton_iff_unique_mem.mpr
    ⟨hW,fun _ hu => card_le_one.mp (A.long_limit h hi J) _ hu _ hW⟩
  obtain ⟨ht,q,d,k,hq,hk,rfl⟩ := C.mem_baseTriangles.mp hW
  refine ⟨N,s(y,v),q,k,hr,hp,hd,hf,hm,⟨H.longTri,H.longEdge,H.red.rev.out⟩,
    ⟨hq.blue h.feasible,k,hk,ht⟩,hw,?_⟩
  intro c hc hx
  obtain ⟨hl,p,hp,⟨d,hd⟩,hn⟩ := he c hc hx
  obtain rfl := A.call_on_long h hk hd hp
  exact ⟨hl,hn⟩

theorem primary_singles (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    ∃ p q, C.Primary f p r ∧ C.Primary g q r ∧
      SinglePartner F S {f,p,r} ∧ SinglePartner F S {g,q,r} := by
  obtain ⟨k,hk⟩ := base_triangles_nonempty hb
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨q,B⟩ := A.second.basic.primary
  exact ⟨p,q,H,B,A.first_single h hk H.basic,A.second_single h J B.basic⟩


include hi in
theorem fifth_pay (I : Type*) [DecidableEq I] [Fintype I]
    (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty)
    (H : C.Primary f p r) (B : C.Primary g q r) :
    ∃ (N : C.Nomination) (M : Tuza.Requests.Purchase I V), N.role = .late ∧ N.paired = false ∧
      N.demand = f ∧ Tuza.Requests.bill M ≤ 87/2 ∧
      ∀ (K : C.BlockKit) b σ c s W l k, C.Incidence S W l k →
        ¬K.secured b σ c W → Disjoint W (M b s c) →
        (W = N.contact ∧ N.required b c) ∨ W = {f,p,r} ∨ W = {g,q,r} := by
  obtain ⟨N,d,a,k,hr,hp,hd,hf,hm,P,R,he,hx⟩ := A.fifth_data h hi J hb
  refine ⟨N,Gpayment I e d a t false,hr,hp,hd,
    Gcost I h.feasible P.triangle P.trial.blue (.inl P.outer) R false,?_⟩
  intro K b σ c s W l j I' hn hs
  have hl := I'.2.2.1
  have hw := I'.full
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hl
  have h₀ := C.single_edge_blue h.feasible A.single A.long
  rcases hl with hl|hl|hl <;> subst l
  · rw [A.long_list h J,he,mem_union,mem_singleton] at hw
    rcases hw with hW|hW
    · obtain rfl := P.singleton (one_count A.single A.long A.mid) hW
      have ha := BlockKit.unpaid_act hn h₀ P.trial.blue
      by_cases h₂ : Gsecond a e false b c
      · exact False.elim (disjoint_left.mp hs (by simp : e ∈ _) (by simp [Gpayment,h₂]))
      exact False.elim (disjoint_left.mp hs (by simp : t ∈ _) (by simp [Gpayment,h₂,ha]))
    subst W
    have h₂ : Gsecond a e false b c := ⟨.inr rfl,BlockKit.unpaid_act hn h₀ R.blue⟩
    exact False.elim (disjoint_left.mp hs (by simp : e ∈ _) (by simp [Gpayment,h₂]))
  · rw [(A.short_lists h).1,hf,mem_union,mem_singleton] at hw
    rcases hw with hW|hW
    · exact .inr (.inl (H.singleton (one_count A.single A.left A.first) hW))
    subst W
    have ha := N.activated h.feasible hn
    refine .inl ⟨rfl,ha,?_⟩
    rw [hr]
    intro hE
    obtain ⟨ha',hn'⟩ := hx c ha hE
    have h₂ : ¬Gsecond a e false b c := fun h => hn' h.2
    exact disjoint_left.mp hs hm (by simp [Gpayment,h₂,ha'])
  rw [A.no_other_growth h J] at hw
  exact .inr (.inr (B.singleton (one_count A.single A.right A.second) hw))

end TripleOne
end
end Tuza.ColorPlan
