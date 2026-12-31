import Tuza.ThirdDirect

/-! # A direct marked policy for every different-tip third growth
Only H needs a light ticket. When one extra contact is present, the
transversal at its opposite demand is taken into account before paying. -/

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
  {U W : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d s)
    (ho : s ∉ extended G F) (hn : s ≠ r)
include A h H ho

theorem bill_third (B : K.OfferedPart U P N) (hp : P + 27/4 ≤ 86) (hl : N ≤ 21)
    (hc : ∀ coin T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
      U coin T ∨ coin = true ∧ T = {m,a,s}) :
    K.DuoPlan S (fun _ _ => False) 0 := by
  have ht : ∀ T ∈ ({({m,a,s} : Edges V)} : Finset _), C.LightEligible S T := by
    intro T hT
    obtain rfl := mem_singleton.mp hT
    exact A.third_light H ho
  obtain ⟨R,_,hR,hq,hd⟩ := TicketSite.light_receipt h.feasible A.single ht
  obtain ⟨Y,hy,hloc,hh⟩ := B
  refine ⟨R,Y,hR,fun σ => (hloc σ).mono hl,?_,?_⟩
  · rw [hq,card_singleton,Nat.cast_one]
    linarith
  intro coin σ c T e k I hn hu hm
  obtain ⟨rfl,rfl⟩ := (hc coin T e k I hn).resolve_left (hh coin σ c T hu hm)
  exact .inl (hd K σ c _ (mem_singleton_self _) hu)

include hn
open BlockKit.OfferedPart

theorem bill_on_long (J : C.SideBase S m f b l t)
    (hg : C.fullTriangles g ⊆ C.basicTriangles g) : K.DuoPlan S (fun _ _ => False) 0 := by
  obtain ⟨p,B⟩ := A.basic.primary
  have hf := C.single_edge_blue h.feasible A.single A.first
  have hm := C.single_edge_blue h.feasible A.single A.last
  have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) A.first
  refine A.bill_third h H ho ((BlockKit.OfferedPart.blue hf he).pair (tails H.triangle hm (H.call.blue h.feasible)))
    (by norm_num) (by decide) ?_
  intro coin T e k I hd
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · obtain ⟨_,_,_,_,_,rfl⟩ := C.mem_fullTriangles.mp ht
    exact .inl (.inl (by simp))
  · obtain rfl := A.short_basic B (hg ht)
    exact False.elim (hd (A.skip_short h H ho hn J B I))
  rw [A.singleton h H,mem_singleton] at ht
  cases coin
  · exact .inl (.inr ⟨rfl,ht⟩)
  exact .inr ⟨rfl,ht⟩

theorem bill_off_long (Z : C.Primary f q s) (B : C.Primary f p r)
    (hf : C.fullTriangles f ⊆ C.basicTriangles f)
    (Y : K.OfferedPart U (87/2) 8)
    (hg : ∀ T ∈ C.fullTriangles g, ∀ coin, U coin T)
    (hB : ∀ k, C.Incidence S {f,p,r} f k → ¬ C.Dispensable S {f,p,r} →
      ∀ coin, U coin {f,p,r}) :
    K.DuoPlan S (fun _ _ => False) 0 := by
  have h1 := C.single_edge_blue h.feasible A.single A.first
  have h3 := C.single_edge_blue h.feasible A.single A.last
  have hne : ({f,q,s} : Edges V) ≠ {m,a,s} := by
    intro he
    have hm : f ∈ ({m,a,s} : Finset _) := by rw [← he]; simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hh|rfl|rfl
    · exact A.fm hh
    · exact H.contact.miss h.feasible A.single A.first rfl
    exact ho (mem_union_left _ (IsFeasible.single_sub A.single A.first))
  have V' := common (K := K) Z.triangle H.triangle hne h1 Z.trial.blue h3 (H.call.blue h.feasible) false
  refine A.bill_third h H ho ((Y.pair V').pair (heads Z.triangle h1 Z.trial.blue))
    (by norm_num) (by decide) ?_
  intro coin T e k I hd
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · rcases A.long_basic h H ho hn B Z (hf ht) with rfl|rfl
    · exact .inl (.inl (.inl (hB _ I hd coin)))
    cases coin
    · exact .inl (.inl (.inr ⟨.inl rfl,.inl rfl⟩))
    exact .inl (.inr ⟨rfl,rfl⟩)
  · exact .inl (.inl (.inl (hg T ht coin)))
  rw [A.singleton h H,mem_singleton] at ht
  cases coin
  · exact .inl (.inl (.inr ⟨.inl rfl,.inr ht⟩))
  exact .inr ⟨rfl,ht⟩

include hinj
theorem different_plan (K : C.BlockKit) : K.DuoPlan S (fun _ _ => False) 0 := by
  have hlim := A.one_extra h hinj H ho hn
  by_cases hx : (C.fullTriangles f \ C.basicTriangles f).Nonempty
  · obtain ⟨T,ht⟩ := hx
    have hh := card_pos.mpr (show (C.fullTriangles f \ C.basicTriangles f).Nonempty from ⟨_,ht⟩)
    obtain ⟨b,l,t,J,_,_⟩ := A.extra h hinj H ho (.inl rfl) (fun _ => hn) ht
    exact A.bill_on_long h H ho hn J (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  have hf := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hx)
  obtain ⟨p,B⟩ := A.basic.primary
  obtain ⟨hD,hZ,_⟩ := A.two_long h H ho hn
  obtain ⟨q,Z⟩ := hZ.primary
  obtain ⟨w,D⟩ := hD.primary
  have hg := C.single_edge_blue h.feasible A.single A.second
  by_cases hy : (C.fullTriangles g \ C.basicTriangles g).Nonempty
  · obtain ⟨T,ht⟩ := hy
    obtain ⟨b,l,t,J,_⟩ := A.actual_short ht
    have V' := BlockKit.OfferedPart.two (K := K) hg B.trial.blue (J.call.blue h.feasible) B.triangle J.triangle
      (.inl B.outer) J.red h.feasible
    refine A.bill_off_long h H ho hn Z D hf V' ?_ (fun _ I hd => (hd
      (A.skip_long h H ho hn J D I)).elim)
    intro T hT _
    by_cases hh : T ∈ C.basicTriangles g
    · exact .inl (A.short_basic B hh)
    have ht' := mem_sdiff.mpr ⟨hT,hh⟩
    rw [A.one_short h hinj H ho J,mem_singleton] at ht'
    exact .inr ht'
  have hh := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hy)
  have V' := common (K := K) B.triangle D.triangle
    (B.red_diff h D A.single A.second A.first A.fg.symm) hg B.trial.blue
    (C.single_edge_blue h.feasible A.single A.first) D.trial.blue true
  exact A.bill_off_long h H ho hn Z D hf V' (fun _ ht _ => ⟨.inr rfl,.inl
    (A.short_basic B (hh ht))⟩) (fun _ _ _ _ => ⟨.inr rfl,.inr rfl⟩)

end ThirdGrowth
end
end Tuza.ColorPlan
