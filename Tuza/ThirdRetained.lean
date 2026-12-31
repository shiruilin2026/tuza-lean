import Tuza.ThirdDirect

/-! # What a retained long contact can see when the third and short demands share a red -/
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


namespace BlockKit.OfferedPart

theorem blue_tail (he : e ∈ C.blue) (he' : e ∈ G.edgeSet) :
    K.OfferedPart (fun b T => b = false ∧ e ∈ T) 22 0 := by
  refine one (fun b => if b then fun _ => False else crossing e) e ?_ (.const _) ?_
  · have hm : mass (crossing e) = 1/2 := by
      rw [mass, ← Cut.edge_half he' false]
      refine expect_congr rfl fun c _ => ?_
      cases hx : Cut.same c e <;> simp [bit,crossing,hx]
    simp only [↓reduceIte, Bool.false_eq_true,hm]
    norm_num [mass]
  rintro _ σ c T hu ⟨rfl,ht⟩
  exact ⟨ht,Bool.eq_false_iff.mpr fun h' => hu ⟨_,ht,.inl ⟨he,h'⟩⟩⟩

include h in
theorem history (I : C.Incidence S T f k) (hk : k ∈ extended G F) :
    K.secured true σ c T := by
  by_contra hu
  obtain ⟨_,q,hq,hr,hc⟩ := I.unpaid hu
  have ht := I.key_of_red h.feasible hq hr
  rcases hr with hr|hr
  · exact hr ((C.tag_exterior hr ht).symm ▸ hk)
  exact hu ⟨_,hq,.inr (K.paid_head h.feasible σ hr hc)⟩

end BlockKit.OfferedPart

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t)
include A h H J hinj

theorem retained_match (I : C.Incidence S T f k) (hd : ¬ C.Dispensable S T)
    (ht : C.Tag t s) : k = s := by
  have hn : k ≠ r := by
    intro he
    subst k
    apply A.missed h (.inr (H.exterior A.basic.1).2)
    exact I.any
  by_contra hne
  exact hd (A.certify h I (J.at_single h.feasible A.single ht)
    (H.at_single h.feasible A.single (.inl ⟨A.basic.1,rfl⟩ : C.Tag r r))
    hne hn (A.short_distinct h H A.basic.1 J ht).2 (A.shared_single h hinj H J I.full))

theorem retained_exterior (ho : t ∉ extended G F) (I : C.Incidence S T f k)
    (hd : ¬ C.Dispensable S T) :
    ∃ p, p ∈ C.blue ∧ {f,p,t} ∈ triangles G ∧ T = {f,p,t} := by
  obtain rfl := A.retained_match h hinj H J I hd (.inl ⟨ho,rfl⟩ : C.Tag t t)
  obtain ⟨ht,_,_,_,p,hp,q,_,hq,rfl⟩ := I
  obtain rfl := C.exterior_tag hq ho
  exact ⟨_,hp,ht,rfl⟩

end ThirdGrowth
end
end Tuza.ColorPlan
