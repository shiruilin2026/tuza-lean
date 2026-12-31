import Tuza.ScarceLGuard
import Tuza.TicketNames

/-! # From a list of §20 lights to an actual register of released bases -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {K : C.BlockKit} {c : V → Bool} {σ : C.B → Fin 3}
    {L : Finset (Finset (Sym2 V))}

def LightContact (C : ColorPlan G F) (T : Finset (Sym2 V)) : Prop :=
  ∃ S, {S} ∈ F ∧ C.LightEligible S T

theorem LightContact.name (H : C.LightContact T)
    (b x : C.release → V) (hn : ∀ i, x i ≠ b i)
    (hf : ∀ i, s(b i,x i) ∈ fixedEdges i.val) (hv : IsFeasible (triangles G) F) :
    ∃ i a, C.FreeUse (C.names (b i) (x i) (hn i) id (fun _ => true)) a ∧
      T = tri (b i) (x i) a := by
  obtain ⟨S,hs,e,he,ht,hnone⟩ := H
  obtain ⟨hT,r,hr,hout⟩ := mem_exteriorBases.mp ht
  obtain ⟨hT,f,d,s,hb,_,rfl⟩ := C.mem_baseTriangles.mp hT
  have hn₁ := mem_union_left (supplement G F) (IsFeasible.single_sub hs he)
  have hn₂ := mem_union_left (supplement G F) (in_old_support (core_subset _ hb.base_core))
  rw [mem_insert,mem_insert,mem_singleton] at hr
  obtain rfl := (hr.resolve_left (ne_of_mem_of_not_mem hn₁ hout).symm).resolve_left
    (ne_of_mem_of_not_mem hn₂ hout).symm
  obtain ⟨j,hj,hf',hd⟩ := hb
  let i : C.release := ⟨j,hj⟩
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary hj)
  have hm := (hv.valid _ (mem_sdiff.mp ho).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hm
  obtain rfl := card_le_one.mp (by omega : (fixedEdges j).card ≤ 1) _ hf' _ (hf i)
  obtain ⟨a,ha,he',_,heq⟩ := name_contact (hn i) id (fun _ => true) hT hs he
    (show C.Calls s(b i,x i) d from ⟨j,hj,hf',hd⟩) hout
  exact ⟨i,a,⟨ha,he' ▸ hnone⟩,heq⟩

def Register.HasLight (R : C.Register) (T : Finset (Sym2 V)) : Prop :=
  ∃ i, ∃ a ∈ (R.portfolio i).B, T = tri (R.data i).b (R.data i).x a

theorem Register.HasLight.hit {R : C.Register} (H : R.HasLight T)
    (hv : IsFeasible (triangles G) F) (hn : ¬ K.secured true σ c T) :
    ¬Disjoint T (R.edges true c) := by
  obtain ⟨i,a,ha,rfl⟩ := H
  obtain ⟨_,heq,⟨S,hs,hd⟩,_⟩ := ((R.portfolio i).group.light _ ha).use.presentation hv
  have hc : Simultaneous c (demandAt (R.data i) a) (R.edge i) :=
    ⟨Bool.eq_false_iff.mpr fun he => hn ⟨_,by rw [heq]; simp,
      .inl ⟨C.single_edge_blue hv hs hd,he⟩⟩,
     Bool.eq_false_iff.mpr fun he => hn ⟨_,by rw [heq]; simp,
      .inl ⟨(R.uses i).blue hv,he⟩⟩⟩
  exact not_disjoint_iff.mpr ⟨_,by rw [heq]; simp,
    mem_biUnion.mpr ⟨i,mem_univ _,(R.portfolio i).light_hit ha hc⟩⟩

def lightPortfolio (C : ColorPlan G F) (D : Tickets.Tests V)
    (L : Finset (Finset (Sym2 V))) : C.TicketPortfolio D where
  L := ∅
  M := ∅
  B := univ.filter (fun a => C.FreeUse D a ∧ tri D.b D.x a ∈ L)
  I := ∅
  Z := ∅
  group := ⟨by simp,fun _ ha => (mem_filter.mp ha).2.1,by simp,by simp⟩
  extra := by simp
  separate := by simp
  distinct := by simp
  paired := ∅
  Y := id
  W := id
  T := fun _ => true
  individual := by simp
  mixed := by simp
  reserve := ∅
  offLeft := by simp
  offRight := by simp
  fresh := by simp
  small := by simp

theorem light_quote (C : ColorPlan G F) (D : Tickets.Tests V)
    (L : Finset (Finset (Sym2 V))) :
    (C.lightPortfolio D L).localDebit = 0 ∧
    (C.lightPortfolio D L).select.2 = 27/4 * (C.lightPortfolio D L).count := by
  norm_num [TicketPortfolio.localDebit,TicketPortfolio.pairedMode,TicketPortfolio.rebate,
    TicketPortfolio.select,TicketPortfolio.many,TicketPortfolio.basic,
    TicketPortfolio.exceptional,TicketPortfolio.contribution,TicketPortfolio.count,
    Credits.C,lightPortfolio]
  split_ifs <;> rfl

include h in
theorem register_lights (HL : ∀ T ∈ L, C.LightContact T) :
    ∃ R : C.Register, (∀ T ∈ L, R.HasLight T) ∧
      R.outlay ≤ 14 * C.release.card + 27/4 * L.card := by
  choose b x hn hf using C.release_ends h.feasible
  let D (i) := C.names (b i) (x i) (hn i) id (fun _ => true)
  let R : C.Register := ⟨D,hf,fun i => C.lightPortfolio (D i) L⟩
  refine ⟨R,?_,?_⟩
  · intro T ht
    obtain ⟨i,a,ha,rfl⟩ := (HL T ht).name b x hn hf h.feasible
    exact ⟨i,a,mem_filter.mpr ⟨mem_univ _,ha,ht⟩,rfl⟩
  have hsub : R.contacts ⊆ L := by
    intro T ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have hh : C.FreeUse (D i) a ∧ tri (D i).b (D i).x a ∈ L := by
      simpa [R,TicketPortfolio.users,lightPortfolio] using ha
    exact hh.2
  have hd : R.debit = 0 := sum_eq_zero fun i _ => (C.light_quote (D i) L).1
  have hc : R.charge = 27/4 * R.contacts.card := by
    rw [R.contacts_card h.feasible,Nat.cast_sum,mul_sum]
    exact sum_congr rfl fun i _ => (C.light_quote (D i) L).2
  have hm : (R.contacts.card : ℚ) ≤ L.card := by exact_mod_cast card_le_card hsub
  linarith only [R.budget h,hc,hd,hm]


end
end Tuza.ColorPlan

