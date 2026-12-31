import Tuza.UnsharedExterior
import Tuza.ThirdRetained
import Tuza.ShortBasePrice
import Tuza.DuoProbe
import Tuza.LateG

/-! # A local fallback for the U contact with one exterior short addition -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace Giant
variable (A : C.Giant S f g m a r i) (J : C.SideBase S f g b d t)
    (ho : t ∉ extended G F) (he : C.fullTriangles m = ∅)
    (hg : C.fullTriangles g = {{g,a,r},{g,b,t}}) (K : C.BlockKit)
include A h

omit h in
theorem named_short : C.NamedSpoke g a r :=
  ⟨⟨_,A.single,A.second⟩,A.ordinary,A.outer,A.triangle⟩

include J ho in
theorem short_site :
    ∃ P : C.TicketSite S, P.DuoRoles ∧ P.fee = 5 ∧
      ∀ σ c, ¬K.secured true σ c {g,b,t} → ¬act g a c → P.Due {g,b,t} true c := by
  have hs : ∀ T, C.BasicSpoke g T → T = {g,a,r} := by
    rintro T ⟨hT,p,s,hp,hs,rfl⟩
    obtain rfl := A.unique s ⟨hs,p,hp.nonbase,hT⟩
    exact contact_of_same_red hT A.triangle rfl rfl
  have H := A.named_short.conditional h.feasible A.single A.second A.second (J.exterior ho)
    J.triangle (.inl rfl) hs (fun hn => False.elim (hn rfl))
  have hv : ∀ T ∈ ({{g,b,t}} : Finset (Edges V)), C.ConditionalUser S T g a :=
    fun T hT => (mem_singleton.mp hT).symm ▸ H
  obtain ⟨P,hr,hq,hd⟩ := conditional_site h.feasible A.single hv
  exact ⟨P,hr,by simpa using hq,fun σ c => hd K σ c _ (mem_singleton_self _)⟩

include J he hg in
theorem short_home : K.HomeCost S (77/2) := by
  have hf := C.single_edge_blue h.feasible A.single A.first
  have hF := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
    (mem_singleton_self _)) A.first
  have hG := triangle_subset_edges G A.triangle (by simp : g ∈ _)
  have hgb := C.single_edge_blue h.feasible A.single A.second
  have ha := C.nonbase_blue A.ordinary.nonbase
  have hb := J.call.blue h.feasible
  have hw : K.OfferedPart (fun z T => z = false ∧ (T = {g,a,r} ∨ T = {g,b,t})) (33/2) 0 := by
    refine BlockKit.OfferedPart.one (fun z => if z then fun _ => False else
      fun c => act g a c ∨ act g b c) g ?_ (.const _) ?_
    · have hm := double_rate h.feasible hG (C := C)
        (show C.Trial g a from ⟨ha,_,.inl A.outer,A.triangle⟩)
        (show C.Trial g b from ⟨hb,_,J.red,J.triangle⟩)
      simp only [↓reduceIte,Bool.false_eq_true]
      have hz : mass (fun _ : V → Bool => False) = 0 := by simp [mass]
      rw [hz]
      linarith only [hm]
    rintro _ σ c T hn ⟨rfl,hT|hT⟩ <;> subst T
    · exact ⟨by simp,.inl (BlockKit.unpaid_act hn hgb ha)⟩
    exact ⟨by simp,.inr (BlockKit.unpaid_act hn hgb hb)⟩
  obtain ⟨Z,hZ,_,hU⟩ := hw.pair (BlockKit.OfferedPart.blue_tail hf hF)
  refine ⟨fun c σ => Z false σ c,?_,?_⟩
  · intro c σ T p k I _ hn hd
    apply hU _ _ _ _ hn hd
    have hp := I.2.2.1
    rw [A.face,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact .inr ⟨rfl,I.demand_mem⟩
    · exact .inl ⟨rfl,by simpa only [hg,mem_insert,mem_singleton] using I.full⟩
    exact False.elim (notMem_empty _ (he ▸ I.full))
  unfold markBill at hZ
  have hn : 0 ≤ 𝔼 c, 𝔼 σ, ((Z true σ c).card : ℚ) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [hZ,hn]

end Giant
end
end Tuza.ColorPlan
