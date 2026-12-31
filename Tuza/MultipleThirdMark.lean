import Tuza.MultipleClaim

/-! # The discount for a mark among three full contacts on either demand (§16) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace BlockKit
variable (K : C.BlockKit)

theorem three_discount (hf : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (hx : (C.fullTriangles e).card ≤ 3) (ht : {e,f,r} ∈ triangles G)
    (hb : f ∈ C.blue) (hr : r ∈ C.marks) : 3/32 ≤ K.fullChance e := by
  let J := (C.fullTriangles e).erase {e,f,r}
  have hc : J.card ≤ 2 := by
    have hm : {e,f,r} ∈ C.fullTriangles e := C.mem_fullTriangles.mpr ⟨ht,f,hb,r,.inr hr,rfl⟩
    rw [show J = _ from rfl,card_erase_of_mem hm]
    omega
  have hu (T : J) : ∃ p ∈ T.val, p ≠ f ∧ C.Trial e p := by
    obtain ⟨T, hT⟩ := T
    obtain ⟨hne,hm⟩ := mem_erase.mp hT
    obtain ⟨ht',p,hp,t,hr',rfl⟩ := C.mem_fullTriangles.mp hm
    refine ⟨p,by simp,?_,hp,t,hr',ht'⟩
    rintro rfl
    exact hne (contact_of_same_red ht' ht
      (show ({e,p,t} : Edges V) = {e,t,p} by rw [pair_comm])
      (show ({e,p,r} : Edges V) = {e,r,p} by rw [pair_comm]))
  choose p hp hn hP using hu
  let W := univ.image p
  have hw : C.Tests e W := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hP i
  have ha : W.card ≤ 2 := card_image_le.trans (by simpa using hc)
  refine K.discount hf hw he ha ht hb hr ?_ ?_
  · intro hm
    obtain ⟨i,_,hh⟩ := mem_image.mp hm
    exact hn i hh
  intro T hT
  by_cases hm : T = {e,f,r}
  · exact .inl hm
  let i : J := ⟨T,mem_erase.mpr ⟨hm,hT⟩⟩
  exact .inr ⟨p i,mem_image_of_mem _ (mem_univ _),hp i⟩

end BlockKit
namespace MultipleLengths
variable (A : C.MultipleLengths u v x) (hg : C.fullTriangles s(u,v) = ∅)

include h
theorem short_marked (hb : (C.baseTriangles s(u,x)).card = 2)
    (hy : (C.exteriorBases s(u,x)).card ≤ 1) :
    ∃ a r, {s(u,x),a,r} ∈ triangles G ∧ a ∈ C.blue ∧ r ∈ C.marks := by
  have hn : ¬C.baseTriangles s(u,x) ⊆ C.exteriorBases s(u,x) := by
    intro he
    have := card_le_card he
    omega
  obtain ⟨T,hT,hT'⟩ := not_subset.mp hn
  have hm := hT
  obtain ⟨ht,a,d,r,H,hr,rfl⟩ := C.mem_baseTriangles.mp hm
  exact ⟨_,_,ht,H.blue h.feasible,hr.resolve_left fun ho =>
    hT' (mem_exteriorBases.mpr ⟨hT,r,by simp,ho⟩)⟩

include A hg hinj
theorem one_home (K : C.BlockKit) (hy : (C.exteriorBases s(u,x)).card ≤ 1) :
    K.HomeCost (tri u v x) (319/8) := by
  by_cases hb : (C.baseTriangles s(u,x)).card = 2
  case neg => exact A.many_home h hinj hg K (by have := A.bases; omega)
  obtain ⟨a,r,ht,ha,hr⟩ := short_marked h hb hy
  have hh : C.fullTriangles s(u,x) ⊆ C.basicTriangles s(u,x) ∪ C.baseTriangles s(u,x) :=
    fun _ ht => mem_union.mpr (A.short_list ht)
  have hc := (card_le_card hh).trans (card_union_le _ _)
  rw [hb,A.short] at hc
  have he := h.feasible.occupied_edges (IsFeasible.single_sub A.single (A.arms h).2.1)
  have hp : K.TailBudget (tri u v x) (fun e _ _ => e = s(u,x)) (143/8) := by
    refine ⟨fun c σ => K.payFull s(u,x) σ c,?_,?_⟩
    · rintro c σ T e k I rfl
      exact K.payFull_hits I σ c
    linarith only [K.payFull_mean he,K.three_discount h.feasible he hc ht ha hr]
  obtain ⟨B,hB,hq⟩ := hp.union (K.one_demand (h.feasible.occupied_edges
    (IsFeasible.single_sub A.single (A.arms h).1)))
  exact ⟨B,fun c σ T e k I _ => hB c σ T e k I (where_paid hg I),by linarith only [hq]⟩

end MultipleLengths
end
end Tuza.ColorPlan
