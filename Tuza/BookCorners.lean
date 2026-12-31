import Tuza.UnequalArms

/-! # Spoke positions in the common book of a priority adjacency -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}
variable {δ : V}

/-- With base αβ and tips γδ. -/
def Rib (α β γ δ u v : V) :=
  ((u = α ∨ u = β) ∧ (v = γ ∨ v = δ)) ∨
    ((v = α ∨ v = β) ∧ (u = γ ∨ u = δ))

structure Corners (C : ColorPlan G F) (i : PageGroup (Sym2 V)) (α β γ δ : V) : Prop where
  book : i ∈ books (F \ C.B)
  shape : i = {tri α β γ,tri α β δ}
  distinct : [α,β,γ,δ].Nodup
  fixed : fixedEdges i = {s(α,β)}

theorem corners_of_book (hf : IsFeasible (triangles G) F) (hi : i ∈ books (F \ C.B)) :
    ∃ α β γ δ, C.Corners i α β γ δ := by
  obtain ⟨him,hic⟩ := mem_filter.mp hi
  have hv := hf.valid _ (mem_sdiff.mp him).1
  obtain ⟨α,β,γ,δ,rfl,hgd,hfix⟩ := hv.shape hic
  refine ⟨_,_,_,_,hi,rfl,?_,by rw [fixed_pair,hfix]⟩
  have h₁ := tri_distinct (hv.subset (by simp : tri α β γ ∈ _))
  have h₂ := tri_distinct (hv.subset (by simp : tri α β δ ∈ _))
  simp
  grind only

namespace Corners
variable (K : C.Corners i α β γ δ)
include K

theorem on_iff : OnGroup i u ↔ u = α ∨ u = β ∨ u = γ ∨ u = δ := by
  rw [K.shape,on_pair]

theorem spoke_iff : s(u,v) ∈ support i ∧ s(u,v) ∉ fixedEdges i ↔ Rib α β γ δ u v := by
  have hd := K.distinct
  rw [K.fixed,K.shape]
  simp only [support_pair,mem_union,book_sides,mem_insert,mem_singleton,Sym2.eq_iff,
    Rib,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at *
  grind (splits := 16) only

theorem rib (hm : s(u,v) ∈ support i) (hn : s(u,v) ∉ core (F \ C.B)) :
    Rib α β γ δ u v :=
  K.spoke_iff.mp ⟨hm,fun hc => hn (mem_biUnion.mpr ⟨_,(mem_filter.mp K.book).1,hc⟩)⟩

theorem ordinary (hf : IsFeasible (triangles G) F) (hr : Rib α β γ δ u v) :
    C.OrdinarySpoke s(u,v) := by
  obtain ⟨hm,hn⟩ := K.spoke_iff.mpr hr
  refine ⟨i,K.book,hm,?_⟩
  rintro he
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp he
  obtain rfl := hf.owner (mem_sdiff.mp hj).1 (mem_sdiff.mp (mem_filter.mp K.book).1).1
    (fixed_subset _ hj') hm
  exact hn hj'

theorem not_rib (hf : IsFeasible (triangles G) F) (hc : C.Calls s(u,v) d) :
    ¬ Rib α β γ δ u v := fun hh => (K.ordinary hf hh).off_ordinary_core hc.base_core

theorem positions (hu : OnGroup i u) (hv : OnGroup i v)
    (huz : Rib α β γ δ u z) (hvw : Rib α β γ δ v w)
    (hvz_ne : v ≠ z) (huw_ne : u ≠ w) (hno : ¬Rib α β γ δ v z) :
    (∃ p, i = {tri v z u,tri v z p}) ∨ (∃ p, i = {tri u w v,tri u w p}) := by
  have hc := K.distinct
  rw [K.on_iff] at hu hv
  have hor {a b t : V} (hab : (a = α ∧ b = β) ∨ (a = β ∧ b = α)) (ht : t = γ ∨ t = δ) :
      ∃ p, i = {tri a b t,tri a b p} := by
    rw [K.shape]
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ht with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,pair_comm _ _⟩
    · exact ⟨δ,by simp only [tri_swap a b]⟩
    · exact ⟨γ,by simp only [tri_swap a b]; exact pair_comm _ _⟩
  by_cases hvz : v = α ∨ v = β
  · left
    apply hor <;> unfold Rib at * <;> simp at hc <;> grind only
  right
  apply hor <;> unfold Rib at * <;> simp at hc <;> grind only

end Corners
end Tuza.ColorPlan

