import Tuza.Direct22At

/-! ## §§14, 19, 22. A request to an earlier site outside the priority team -/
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
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

variable {R : Registry L} {P : X.Plans} {W₀ : Wire X} {v₀ : JointDraw V → Supply F}
    {long : Fin (singleCount F) → Edges V → Prop}
namespace Outside
variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def OneEnd (X : C.RegularIndex) (T : Edges V) :=
  ∀ z : Ends X T, z.i ∈ late X → z.j ∉ late X

theorem single_owner (h : IsOptimal (triangles G) F) (ho : OneEnd X T)
    (z : Ends X T) (hz : z.i ∈ late X)
    (y : Ends X T) (hy : y.i ∈ late X) : z = y := by
  apply z.unique y h
  exact (y.owner h z.meet).resolve_right fun he => ho y hy (he ▸ hz)

theorem no_red (hc : ¬Nonempty (Call X T)) (hl : i ∈ late X)
    (a : C.scarceSites) (J : C.PriorityJoin a.val (X.entry i) p e r) (he : T = {p,e,r}) : False := by
  obtain ⟨j,hj⟩ := (X.mem _).mp J.left
  have ht : j ∈ team X := (in_team X).mpr (mem_union_right _
    (mem_union_left _ (hj.symm ▸ a.property)))
  exact hc ⟨⟨i,j,e,p,r,hl,ht,by rw [hj];exact J.flip,he.trans (insert_comm ..)⟩⟩

theorem no_team (hc : ¬Nonempty (Call X T)) (hl : i ∈ late X)
    (D : Direct20.Policy X) : ¬ D.refers P w i T := by
  rintro ⟨S,hs,p,q,r,J,rfl,_⟩
  obtain ⟨j,rfl⟩ := (X.mem _).mp J.left
  exact hc ⟨⟨_,_,_,_,_,hl,(in_team X).mpr hs,J.flip,insert_comm ..⟩⟩

include h
theorem owes_early (hc : ¬Nonempty (Call X T)) (hl : i ∈ late X) (hl' : i' ∉ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) (he : T = {f,g,r})
    (hn : ¬ X.ToRegular i T)
    (hd : (W₀.policy h).owed P v₀ long w s i T b) :
    i' ∈ early X ∧ assigned X long (v₀ w) i' T b s := by
  have hu : i' ∈ X.outsideSites := mem_sdiff.mpr ⟨mem_univ _,fun ha =>
    hn ⟨⟨_,ha⟩,g,f,r,J.flip.common h.feasible,he.trans (insert_comm ..)⟩⟩
  let z : Ends X T := ⟨_,_,_,_,_,J,he⟩
  rcases hd with ⟨_,hd,_⟩|⟨_,j,hj,hne,hm,ha⟩|⟨_,hs⟩
  · exact (no_team hc hl _ hd).elim
  · have hj' : j = i' := (z.owner h hm).resolve_left hne
    subst j
    have hnear : ¬X.Near X.mainGroup i' T := by
      rintro ⟨j,hne,hj,hT⟩
      have he : j = i := (z.owner h hT).resolve_right hne
      exact (mem_sdiff.mp hl).2 ((in_team X).mpr (he ▸ hj))
    simp only [assigned,Direct20.Policy.give,hnear,↓reduceIte] at ha
    exact ⟨hj,ha⟩
  exact (hs ⟨i',hu,hl',(z.ne h).symm,g,r,z.right h,fun _ => .inr J.outer⟩).elim

theorem long_side (hv : validLong X long)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) (he : T = {f,g,r})
    (hm : long i' T) : C.AtM (X.entry i') g := by
  obtain ⟨_,e,he',hT⟩ := hv _ _ hm
  have ht : e ∈ X.entry i' := by obtain ⟨_,_,_,_,B⟩ := he';exact B.lists.long
  obtain ⟨_,_,_,_,_,hx⟩ := C.mem_basicTriangles.mp hT
  obtain rfl := X.join_right h J ht (by rw [←he,hx]; simp)
  exact he'

end Outside
end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
