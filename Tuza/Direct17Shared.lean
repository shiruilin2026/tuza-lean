import Tuza.Direct17Ledger

/-! ## §17. Shared base red, with the three cases of the draft -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

open Direct17 (special unserved limit works)
namespace SharedRow
variable {q₀ : ℚ} {D₁ : Finset (Edges V)} {μ : Moves V}

variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit)
    (P : X.Plans) {b₀ : Sym2 V}
    (A : C.ThirdGrowth (X.entry i) f g m r) (H : C.SideBase (X.entry i) f m a d r)
    (J : C.SideBase (X.entry i) f g b₀ l t)

include h A
theorem separated : Disjoint (C.basicTriangles f) (C.basicTriangles g) := by
  refine disjoint_left.mpr fun T ht hu => ?_
  obtain ⟨_,_,_,_,_,he⟩ := C.mem_basicTriangles.mp hu
  have hg : g ∈ T := by rw [he];simp
  obtain ⟨ht,p,_,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  rw [mem_insert,mem_insert,mem_singleton] at hg
  have heq : g = p := (hg.resolve_left A.fg.symm).resolve_right
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub A.single A.second)) hr)
  have D : C.PriorityJoin (X.entry i) (X.entry i) f p r :=
    ⟨A.single,A.single,A.first,heq ▸ A.second,hr,ht⟩
  exact disjoint_left.mp (D.separate h.feasible) A.first A.first

theorem singles (hn : ¬ThirdGrowth.spokeCase C g r) : C.OnlySingles (X.entry i) g := by
  obtain ⟨p,B⟩ := A.basic.primary
  intro T ht
  rw [A.short_basic B ht]
  exact (B.other h A.single A.second).resolve_left (fun ha => hn ⟨p,B.triangle,ha⟩)

include hi H J
theorem others (ht : T ∈ C.basicTriangles f) (hn : T ∉ special C f t) :
    C.Dispensable (X.entry i) T := by
  obtain ⟨U,p,q,D,hq,rfl⟩ := A.common_long h H ht
  refine (A.shared_basic h hi H J D hq).1.resolve_left ?_
  rintro rfl
  exact hn (mem_filter.mpr ⟨ht,by simp,hq⟩)

theorem free (ht : t ∈ extended G F ∨ ThirdGrowth.spokeCase C g r) :
    Available h K P i := by
  have B : List X i f t 0 ∅ := by
    refine ⟨A.first,by simp,?_,fun _ => others h hi A H J,by simp⟩
    intro T hT
    have ho := (mem_filter.mp hT).2.2
    exact ⟨g,m,r,a,d,b₀,l,A,H,J,ho,by simp [ThirdGrowth.cap,ht.resolve_left ho]⟩
  refine ⟨simple B.row,?_⟩
  intro W₀ E μ v₀ long _ he _ _ _ hm
  have hh : inbox C f t μ ⊆ C.basicTriangles f :=
    fun _ hT => (mem_sdiff.mp (mem_filter.mp hT).1).1
  apply feasible B hm h hi K P _ he
  have hy : Nonempty (Pay.{v,v} K (X.entry i)
      (unserved C f t (inbox C f t μ) (gates μ))
      (limit C f t (inbox C f t μ) (net X i ∅ 0 μ))) := by
    by_cases ho : t ∈ extended G F
    · exact Direct17.marked h hi K A H J _ _ _ ho hh
    exact Direct17.spoke h hi K A H J _ _ _ ho (ht.resolve_left ho) hh
      (fun _ => feasible_R B hm)
  have heq : omitRow C f t ∅ μ = unserved C f t (inbox C f t μ) (gates μ) := by
    ext w s b T
    simp [omitRow,opening]
  rwa [heq,charge,sum_empty,Rat.cast_zero,sub_zero]


theorem available_shared : Available h K P i := by
  by_cases he : t ∈ extended G F ∨ ThirdGrowth.spokeCase C g r
  · exact free h hi K P A H J he
  obtain ⟨ht,hn⟩ := not_or.mp he
  have hs := singles h A hn
  have B : List X i f t 5 (C.basicTriangles g) := by
    refine ⟨A.first,separated h A,fun _ _ => ?_,fun _ => others h hi A H J,?_⟩
    · exact ⟨g,m,r,a,d,b₀,l,A,H,J,ht,by norm_num [ThirdGrowth.cap,hn]⟩
    intro T hT
    obtain ⟨p,D⟩ := A.basic.primary
    exact ⟨⟨⟨g,A.second,hT,.inl (by decide +kernel)⟩,hs _ hT⟩,
      g,A.second,p,r,D,A.short_basic D hT,.inl rfl⟩
  refine ⟨simple B.row,?_⟩
  intro W₀ E μ v₀ long _ he _ _ _ hm
  have hh : inbox C f t μ ⊆ C.basicTriangles f :=
    fun _ hT => (mem_sdiff.mp (mem_filter.mp hT).1).1
  apply feasible B hm h hi K P _ he
  exact Direct17.single h hi K A H J _ (gates μ) (net X i (C.basicTriangles g) 5 μ)
    ht hs hh (fun _ => feasible_R B hm) (fun _ => feasible_A B hm)
end SharedRow
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
