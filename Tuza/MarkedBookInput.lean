import Tuza.BookTypes

/-! # Two marked book contacts on a demand force a paid block (§8.1) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z d u v t : V} {i j b : PageGroup (Sym2 V)}
    {T U : Finset (Sym2 V)} {e : Sym2 V}

def MarkedSpoke (C : ColorPlan G F) (e : Sym2 V) (T : Finset (Sym2 V)) : Prop :=
  T ∈ triangles G ∧ ∃ f r, C.OrdinarySpoke f ∧ r ∈ C.marks ∧ T = {e,f,r}

/-- Once an input is present, the full cut buys every noncrossing
edge of this block, on either outcome of the common coin. -/
theorem paid_block_of_input (h : IsFeasible (triangles G) F) (hb : b ∈ C.B)
    (hi : (blockInputs G (F \ C.B) b).Nonempty) (K : FullCut.Block V)
    (hK : K.inputs = blockInputs G (F \ C.B) b) (he : K.edges = blockSet G b)
    (coin : Bool) (pair : Fin 3) (bits : V → Bool) (hm : e ∈ C.zone b)
    (hs : Cut.same bits e = true) : e ∈ K.buy G coin pair bits := by
  have ho := (mem_filter.mp (C.sub hb)).1
  refine K.buy_mem pair (.inr (hK.symm ▸ hi)) (C.zone_edge h ho hm) ?_ hs
  rw [he,(h.valid _ ho).blockSet_eq (mem_filter.mp (C.sub hb)).2 (C.closes _ hb).1]
  rwa [zone,ite_eq_left hb] at hm

namespace BookRows
variable (L : C.BookRows x y z d i j) (h : IsOptimal (triangles G) F)
include L h

theorem marked_iff : C.MarkedSpoke s(x, z) T ↔
    ∃ u, T = tri x z u ∧ C.SpokeAt x z u ∧ s(z, u) ∈ C.marks := by
  constructor
  · rintro ⟨ht,f,r,hf,hr,rfl⟩
    obtain ⟨u,rfl,rfl,A⟩ := L.position h ht hf (.inr hr)
    exact ⟨u,(book_sides _ _ _).symm,A,hr⟩
  · rintro ⟨u,rfl,A,hr⟩
    exact ⟨A.triangle,_,_,A.spoke,hr,book_sides _ _ _⟩

/-- The two contact tips are exactly the two tips of the book of xd.
Their joining edge belongs to the block of the two marks, and is an
ordinary closing, hence a block input. -/
theorem two_marked_input (A : C.MarkedSpoke s(x, z) T) (B : C.MarkedSpoke s(x, z) U)
    (hne : T ≠ U) :
    ∃ u v w b, b ∈ C.B ∧ T = tri x z u ∧ U = tri x z v ∧
      i = {tri x w u,tri x w v} ∧ s(z, u) ∈ C.marks ∩ C.zone b ∧
      s(z, v) ∈ C.marks ∩ C.zone b ∧ s(u, v) ∈ closings G i ∧
      s(u, v) ∈ blockInputs G (F \ C.B) b := by
  obtain ⟨u,rfl,Au,hmu⟩ := (L.marked_iff h).mp A
  obtain ⟨v,rfl,Bv,hmv⟩ := (L.marked_iff h).mp B
  have huv : u ≠ v := fun he => hne (by rw [he])
  obtain ⟨w,hw⟩ := L.two_tips h Au Bv huv
  obtain ⟨b,hb,hu⟩ := C.inBlock _ hmu
  obtain ⟨c,hc,hv⟩ := C.inBlock _ hmv
  have D := L.two_imply_right h Au Bv huv
  obtain ⟨k,hk⟩ := C.tag_of_red D.red
  have heq : b = c := C.injective hb hc
    ((Au.opp D L.single L.choice (k := C.extra b) (.inr ⟨b,hb,rfl,hu⟩) hk h).trans
      (Bv.opp D L.single L.choice (k := C.extra c) (.inr ⟨c,hc,rfl,hv⟩) hk h).symm)
  subst c
  obtain ⟨hbf,hbc⟩ := mem_filter.mp (C.sub hb)
  have hvalid := h.feasible.valid _ hbf
  have huv' := hvalid.block_pair hbc (C.closes _ hb).1
    (block_endpoint (C.closes _ hb).1 hu (by simp : u ∈ s(z, u)))
    (block_endpoint (C.closes _ hb).1 hv (by simp : v ∈ s(z, v))) huv
  have he := hvalid.block_edge (C.closes _ hb).1 huv'
  have hcl : s(u, v) ∈ closings G i := by
    have hi := h.feasible.valid _ (mem_sdiff.mp (mem_filter.mp L.choice.left).1).1
    rw [hw] at hi ⊢
    exact pair_closing_mem (hi.subset (by simp)) (hi.subset (by simp)) he
  have hnc : s(u, v) ∉ core (F \ C.B) := fun hm =>
    disjoint_left.mp (C.block_disjoint_ordinary h.feasible hb) (core_subset _ hm) huv'
  refine ⟨u,v,w,b,hb,rfl,rfl,hw,mem_inter.mpr ⟨hmu,?_⟩,mem_inter.mpr ⟨hmv,?_⟩,hcl,
    mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,L.choice.left,hcl⟩,hnc⟩,?_⟩⟩
  · rwa [zone,ite_eq_left hb]
  · rwa [zone,ite_eq_left hb]
  · rwa [hvalid.blockSet_eq hbc (C.closes _ hb).1]

theorem two_marked_paid (A : C.MarkedSpoke s(x, z) T) (B : C.MarkedSpoke s(x, z) U)
    (hne : T ≠ U) :
    ∃ b ∈ C.B, C.MarkedRow x z b ∧ C.MarkedRow y z b ∧
      (blockInputs G (F \ C.B) b).Nonempty ∧
      ∀ K : FullCut.Block V, K.inputs = blockInputs G (F \ C.B) b →
        K.edges = blockSet G b → ∀ coin pair bits, ∀ r ∈ C.zone b,
          Cut.same bits r = true → r ∈ K.buy G coin pair bits := by
  obtain ⟨u,v,_,b,hb,rfl,rfl,_,hu,hv,_,hi⟩ := L.two_marked_input h A B hne
  obtain ⟨u',heq,Au,_⟩ := (L.marked_iff h).mp A
  obtain ⟨v',heq',Bv,_⟩ := (L.marked_iff h).mp B
  obtain rfl := tri_tip_inj Au.triangle heq.symm
  obtain rfl := tri_tip_inj Bv.triangle heq'.symm
  have D := L.two_imply_right h Au Bv (fun he => hne (by rw [he]))
  have hu' := (mem_inter.mp hu).2
  rw [zone,ite_eq_left hb] at hu'
  have hy := L.swap.marked_row h Au hb hu'
  obtain ⟨_,hd,_,_,hd'⟩ := hy _ (.inr D.contact)
  obtain rfl := tri_tip_inj D.triangle hd
  rw [zone,ite_eq_left hb] at hd'
  exact ⟨b,hb,L.marked_row h D hb hd',hy,⟨_,hi⟩,fun K hK he coin pair bits _ hm hs =>
    paid_block_of_input h.feasible hb ⟨_,hi⟩ K hK he coin pair bits hm hs⟩

end BookRows
end Tuza.ColorPlan
