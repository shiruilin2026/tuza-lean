import Tuza.Direct17Long

/-! ## §17. The light pair and the double conditional pair -/
namespace Tuza.ColorPlan.RegularIndex.Direct17
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p b d t r k e l : Sym2 V}
    {u v' x z : V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {X : C.RegularIndex} {i : Fin (singleCount F)} (K : C.BlockKit)


private theorem twoLights {R W : Edges V} (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (hR : C.LightEligible S R) (hW : C.LightEligible S W) :
    ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee ≤ 27/2 ∧
      ∀ σ c T, (T = R ∨ T = W) → ¬K.secured true σ c T → P.Due T true c := by
  have hh : ∀ T ∈ ({R,W} : Finset _), C.LightEligible S T := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl) <;> assumption
  obtain ⟨P,_,hP,hq,hd⟩ := TicketSite.light_receipt h hs hh
  refine ⟨P,hP,?_,fun σ c T hT => hd K σ c T (by simpa only [mem_insert,mem_singleton] using hT)⟩
  rw [hq]
  have hn : (({R,W} : Finset _).card : ℚ) ≤ 2 := by exact_mod_cast (card_le_two : ({R,W} : Finset _).card ≤ 2)
  linarith only [hn]


variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t)

include h A in
theorem named : ∃ u v x, S = tri u v x ∧ f = s(u,v) ∧ g = s(v,x) ∧ m = s(u,x) := by
  have hf := A.first
  have hg := A.second
  have hm := A.last
  have hfg := A.fg
  have hfm := A.fm
  have hgm := A.gm
  induction f using Sym2.ind with | h u v =>
  obtain ⟨a,b,c,_,_,_,hs⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  rw [hs] at hf
  obtain ⟨x,hx⟩ := page_form hf
  have hu := hs.trans hx
  rw [hu,tri_edges,mem_insert,mem_insert,mem_singleton] at hg hm
  rcases hg.resolve_left hfg.symm with rfl|rfl
  · exact ⟨u,v,x,hu,rfl,rfl,(hm.resolve_left hfm.symm).resolve_left hgm.symm⟩
  exact ⟨v,u,x,hu.trans (tri_swap _ _ _),Sym2.eq_swap,rfl,
    (hm.resolve_left hfm.symm).resolve_right hgm.symm⟩

include h hi A H J
theorem shortSpoke (ho : t ∉ extended G F) (he : ThirdGrowth.spokeCase C g r) :
    ∃ P Y y, Tuza.ColorPlan.Short18.{v,j} C S f P Y y (205/4) := by
  obtain ⟨u,v,x,rfl,rfl,rfl,rfl⟩ := named h A
  obtain ⟨p,ht,hp⟩ := he
  obtain ⟨z,_,_,_,B⟩ := A.spoke_form h H ht hp
  exact B.full18 h hi J ho

theorem longBasic {σ c} (I : C.Incidence S T f k) (hn : ¬K.secured true σ c T) :
    T ∈ C.basicTriangles f := by
  have hk : k ∉ extended G F := fun hm => hn (BlockKit.OfferedPart.history h I hm)
  obtain ⟨ht,_,_,_,p,hp,q,hq,hq',rfl⟩ := I
  obtain rfl := C.exterior_tag hq' hk
  by_cases hb : p ∈ bases (F \ C.B)
  · obtain ⟨i,hi',hbi⟩ := mem_biUnion.mp hb
    have hr := C.released_base hi' hp hbi
    obtain ⟨l,hl,_⟩ := C.input _ hr
    have hm := C.mem_baseTriangles.mpr ⟨ht,p,l,q,⟨_,hr,hbi,hl⟩,hq,rfl⟩
    rw [A.no_long_base h hi H A.basic.1 J] at hm
    exact (notMem_empty _ hm).elim
  exact C.mem_basicTriangles.mpr ⟨ht,p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hb⟩,q,hk,rfl⟩

theorem shortSingle (ho : t ∉ extended G F)
    (hs : C.OnlySingles S g) :
    ∃ R ∈ C.basicTriangles g, C.DraftDuty S R .relaxed ∧
    K.DraftPlan S (fun coin T => coin = true ∧ (T = R ∨ T ∈ C.basicTriangles f)) (103/4) := by
  obtain ⟨a,B⟩ := A.basic.primary
  have hB : C.DraftDuty S {g,a,r} .relaxed :=
    ⟨⟨⟨g,A.second,B.basic,.inl (by decide +kernel)⟩,hs _ B.basic⟩,
      g,A.second,a,r,B,rfl,.inl rfl⟩
  have hJ : C.LightEligible S {g,b,t} :=
    ⟨g,A.second,mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨J.triangle,_,_,_,J.call,J.red,rfl⟩,t,by simp,ho⟩,hs.free h.feasible A.single A.second⟩
  obtain ⟨R,hR,hq,hd⟩ := twoLights K h.feasible A.single (A.third_light H A.basic.1) hJ
  obtain ⟨P,hP,hl,hc⟩ := Draft14.shared_tails22 h hi K A H J
  refine ⟨_,B.basic,hB,R,P,hR,fun σ => (hl σ).mono (by decide),by linarith only [hP,hq],?_⟩
  rintro (_|_) σ c T x k I _ hu hm
  · exact (hc _ σ c T hu hm ⟨rfl,_,_,I⟩).elim
  have ht := I.full
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · exact .inr ⟨rfl,.inr (longBasic h hi K A H J I hu)⟩
  · by_cases hT : T ∈ C.basicTriangles x
    · exact .inr ⟨rfl,.inl (A.short_basic B hT)⟩
    have hh := mem_sdiff.mpr ⟨ht,hT⟩
    rw [A.one_short h hi H A.basic.1 J,mem_singleton] at hh
    exact .inl (hd σ c T (.inr hh) hu)
  rw [A.singleton h H,mem_singleton] at ht
  exact .inl (hd σ c T (.inl ht) hu)


end
end Tuza.ColorPlan.RegularIndex.Direct17
