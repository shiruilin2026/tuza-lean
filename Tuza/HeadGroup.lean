import Tuza.YLedger
import Tuza.ShortLedger
import Tuza.RouteEstimate

/-! # Joint protection of groups which only delegate on heads (§§14–15)

The rule covers every incidence, including dispensable ones, except for
a possible delegation to a different group. Regular requests are recorded
on the actual edges. No independence of decisions inside a group is used.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (K : C.BlockKit)
abbrev GroupLaw (V : Type*) := Edges V → Sym2 V → Sym2 V → Sym2 V → Prop

def HeadGroup (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : GroupLaw V) (p : ℝ) : Prop :=
  ∃ (A : C.MarkBuy) (Q : X.Orders), (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤ p ∧
    ∀ b σ c, ∀ S ∈ D, ∀ T e k, C.Incidence S T e k → ¬K.secured b σ c T →
      Disjoint T (A b σ c) → b = true ∧
      ∃ U g t, C.PriorityJoin S U e g t ∧ T = {e,g,t} ∧ L S e g t ∧ U ∉ D ∧
        ¬C.Dispensable U T ∧
        ∀ z, U = X.single z → ∀ w, e ∈ (Q w z g).active true

theorem paired_price (U W : X.Orders) :
    X.totalOrders P (X.combineOrders (fun j : Bool => if j then U else W)) ≤
      X.totalOrders P U + X.totalOrders P W := by
  refine (X.combineOrders_price P _).trans ?_
  rw [Fintype.sum_bool]
  exact le_rfl

variable {D E' : Finset (Edges V)} {L M : GroupLaw V} {p q : ℝ}

theorem partner (J : C.PriorityJoin S T e f r) (hf : IsFeasible (triangles G) F) :
    C.Incidence T {e,f,r} f r :=
  ⟨J.contact,(J.common hf).contact hf,J.second,C.single_edge_blue hf J.right J.second,e,
    C.single_edge_blue hf J.left J.first,r,.inl J.outer,.inl ⟨J.outer,rfl⟩,insert_comm _ _ _⟩

theorem reverse_edges {U : Edges V} {g t : Sym2 V}
    (J : C.PriorityJoin S T e f r) (J' : C.PriorityJoin T U f g t)
    (he : ({e,f,r} : Edges V) = {f,g,t}) (h : IsOptimal (triangles G) F) :
    g = e ∧ t = r := by
  have hx : g ∈ ({e,f,r} : Edges V) := by rw [he]; simp
  have ht : t ∈ ({e,f,r} : Edges V) := by rw [he]; simp
  have hgf := (J'.common h.feasible).separate h.feasible
  have hgn : g ≠ f := fun hh => disjoint_left.mp hgf J'.first (hh ▸ J'.second)
  have hgr : g ≠ r := ne_of_mem_of_not_mem
    (IsFeasible.single_sub (C.single_ordinary J'.right) J'.second) (C.red_out h.feasible (.inl J.outer))
  have hte : t ≠ e := ne_of_mem_of_not_mem
    (IsFeasible.single_sub (C.single_ordinary J.left) J.first) (C.red_out h.feasible (.inl J'.outer)) |>.symm
  have htf : t ≠ f := ne_of_mem_of_not_mem
    (IsFeasible.single_sub (C.single_ordinary J.right) J.second) (C.red_out h.feasible (.inl J'.outer)) |>.symm
  simp only [mem_insert,mem_singleton] at hx ht
  tauto

include h

theorem merge_head (H : X.HeadGroup K P D L p) (B : X.HeadGroup K P E' M q)
    (cross : ∀ S U e f r, C.PriorityJoin S U e f r → L S e f r → M U f e r → False) :
    X.HeadGroup K P (D ∪ E') (fun S e f r => L S e f r ∨ M S e f r) (p + q) := by
  obtain ⟨A,Q,hA,hD⟩ := H
  obtain ⟨B,R,hB,hE⟩ := B
  let W := fun j : Bool => if j then Q else R
  refine ⟨fun b σ c => A b σ c ∪ B b σ c,X.combineOrders W,?_,?_⟩
  · have hp := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound A B)
    rw [Rat.cast_add] at hp
    unfold W
    linarith only [hA,hB,hp,X.paired_price P Q R]
  intro b σ c S hs T e k I hn hd
  have ha := hd.mono_right subset_union_left
  have hb := hd.mono_right subset_union_right
  rcases mem_union.mp hs with hs|hs
  · obtain ⟨rfl,U,f,r,J,rfl,hL,hu,hn',hq⟩ := hD b σ c S hs T e k I hn ha
    refine ⟨rfl,U,f,r,J,rfl,.inl hL,?_,hn',
      fun z hz w => X.combineOrders_sub W true w z f true (hq z hz w)⟩
    intro hU
    obtain ⟨_,V',g,t,J',he,hM,_⟩ := hE true σ c U ((mem_union.mp hU).resolve_left hu) _
      f r (partner J h.feasible) hn hb
    obtain ⟨rfl,rfl⟩ := reverse_edges J J' he h
    exact cross _ _ _ _ _ J hL hM
  obtain ⟨rfl,U,f,r,J,rfl,hM,hu,hn',hq⟩ := hE b σ c S hs T e k I hn hb
  refine ⟨rfl,U,f,r,J,rfl,.inr hM,?_,hn',
    fun z hz w => X.combineOrders_sub W false w z f true (hq z hz w)⟩
  intro hU
  obtain ⟨_,V',g,t,J',he,hL,_⟩ := hD true σ c U ((mem_union.mp hU).resolve_right hu) _
    f r (partner J h.feasible) hn ha
  obtain ⟨rfl,rfl⟩ := reverse_edges J J' he h
  exact cross _ _ _ _ _ J.flip hL hM

end
end Tuza.ColorPlan.RegularIndex
