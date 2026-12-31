import Tuza.Joint18Batch

/-! # Orienting every maximal pair by reading its two single edges -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace PrimeBatch
variable (B : C.PrimeBatch J) (h : IsOptimal (triangles G) F) {i j k : J}

structure Ends (B : C.PrimeBatch J) (T : B.pairs) where
  left : J
  right : J
  distinct : left ≠ right
  fst : B.request left = T.val
  snd : B.request right = T.val
  source : C.PairSource
  basic : tri source.r source.u source.w = T.val
  first : source.first = B.contact left
  second : source.second = B.contact right

include h
theorem orient (T : B.pairs) : Nonempty (B.Ends T) := by
  obtain ⟨i,j,hn,hi,hj⟩ := (mem_filter.mp T.property).2
  obtain ⟨ht,p,_,q,hq,he⟩ := C.mem_basicTriangles.mp (B.rule i).primary
  have hji := hj.trans hi.symm
  obtain rfl := B.edge_at_partner h hn hji hq he
  obtain ⟨x,u,w,hf,hk,rfl,ht'⟩ := named_contact ht he
  obtain ⟨v,hv⟩ := B.face h (i := i) (hf ▸ (B.rule i).short)
  obtain ⟨z,hz⟩ := B.face h (i := j) (hk ▸ (B.rule j).short)
  have hadj : G.Adj u w := triangle_subset_edges G ht (by rw [he]; simp : s(u,w) ∈ _)
  have R : C.RequestPair x u w v z := ⟨hv ▸ (B.rule i).single,hz ▸ (B.rule j).single,
    fun hh => hn (B.unique (hv.trans (hh.trans hz.symm))),hadj,hq⟩
  have A := B.rule i
  have D := B.rule j
  have h₁ := A.short_length h (B.different i)
  have h₂ := D.short_length h (B.different j)
  rw [hv,ht'] at A
  rw [hz,hji,ht'] at D
  rw [hf] at h₁
  rw [hk] at h₂
  exact ⟨⟨i,j,hn,hi,hj,PairSource.of_rules R h.feasible A D h₁ h₂,ht'.symm.trans hi,rfl,rfl⟩⟩

def ends (T : B.pairs) := Classical.choice (B.orient h T)
def index := Sum.elim (fun T => (B.ends h T).left) (fun T => (B.ends h T).right)

theorem index_inj : Function.Injective (B.index h) := by
  intro x y he
  cases x with
  | inl T =>
    cases y with
    | inl U =>
      have ht := (B.ends h T).fst
      change (B.ends h T).left = (B.ends h U).left at he
      rw [he,(B.ends h U).fst] at ht
      rw [Subtype.ext ht]
    | inr U =>
      have ht := (B.ends h T).fst
      change (B.ends h T).left = (B.ends h U).right at he
      rw [he,(B.ends h U).snd] at ht
      obtain rfl := Subtype.ext ht
      exact ((B.ends h _).distinct he).elim
  | inr T =>
    cases y with
    | inl U =>
      have ht := (B.ends h T).snd
      change (B.ends h T).right = (B.ends h U).left at he
      rw [he,(B.ends h U).fst] at ht
      obtain rfl := Subtype.ext ht
      exact ((B.ends h _).distinct he.symm).elim
    | inr U =>
      have ht := (B.ends h T).snd
      change (B.ends h T).right = (B.ends h U).right at he
      rw [he,(B.ends h U).snd] at ht
      rw [Subtype.ext ht]

theorem indexed (j : J) : (∃ t, B.index h t = j) ↔ B.request j ∈ B.pairs := by
  constructor
  · rintro ⟨T,rfl⟩
    cases T with
    | inl T => exact (B.ends h T).fst.symm ▸ T.property
    | inr T => exact (B.ends h T).snd.symm ▸ T.property
  intro hj
  let T : B.pairs := ⟨_,hj⟩
  let E := B.ends h T
  rcases B.no_third h E.distinct (E.snd.trans E.fst.symm)
      (show B.request j = B.request E.left from E.fst.symm) with hh|hh
  · exact ⟨.inl T,hh.symm⟩
  exact ⟨.inr T,hh.symm⟩

end PrimeBatch

end
end Tuza.ColorPlan

