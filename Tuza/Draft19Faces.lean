import Tuza.Draft22Shared
import Tuza.Draft19Alone

/-! # §§19, 22. Identifying the partner of a D′ request -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)

variable (D' : ∀ j : late X, Draft19.Client C (X.entry j))


def clients : Draft19.Batch C (late X) :=
  ⟨fun j => X.entry j,fun _ _ he => Subtype.ext (X.entry.injective he),D'⟩

def noLongM :=
  ∀ j : late X, j ∈ (clients X D').singlesLeft →
    ∀ i ∈ early X, ∀ g, C.AtM (X.entry i) g → (D' j).request ∉ C.basicTriangles g

def partners := ∀ j : late X,
  SinglePartner F (X.entry j) (D' j).request

include h in
theorem plain_request (hn : X.mainGroup = ∅) (hs : partners X D') (hp : noLongM X D')
    {w s} {j : late X} (hj : j ∈ (clients X D').singlesLeft)
    (I : C.Incidence (X.entry j) T e k) (he : T = (D' j).request)
    (hd : due X L (fun i T => splitRule (X.splitSide i) T) w s j T true)
    (hr : ¬X.ToRegular j T) :
    ∃ i : late X, i ≠ j ∧ ∃ f r, C.Incidence (X.entry i) T f r := by
  subst T
  rcases hd with (⟨_,⟨Z,hZ,_⟩,_⟩|⟨_,i,hm,_,_,ht⟩)|⟨_,hx⟩
  · exact (notMem_empty Z (hn ▸ hZ)).elim
  · obtain ⟨_,_,g,H,hg⟩ := ht.resolve_left (by decide)
    exact (hp j hj i hm g H hg).elim
  obtain ⟨l,hl,hne,f,r,_,_,J⟩ := X.opposite_outside h I (hs j) hr
  have hm : l ∈ late X := by
    by_contra hh
    exact hx ⟨l,hl,hh,hne,fun ht => (notMem_empty _ (hn ▸ (in_team X).mp ht)).elim,f,k,J⟩
  exact ⟨⟨l,hm⟩,fun h => hne (congrArg Subtype.val h),f,k,J⟩

theorem unpaired {J : Type*} [Fintype J] (B : Draft19.Batch C J)
    {i j : J} (hj : j ∈ B.singlesLeft) (hne : i ≠ j)
    (he : B.request i = B.request j) : False := by
  apply (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_image_of_mem B.request (mem_univ j),i,j,hne,he,rfl⟩

theorem empty_honor (hn : X.mainGroup = ∅) :
    Honors K (fun _ _ _ => ∅)
      (X.claimList (late X) (fun i => TicketSite.nil C (X.entry_single i))) := by
  intro b c σ T hs
  rcases hs with ⟨_,j,_⟩|⟨i,_,u,_⟩
  · have he : j.val ∈ X.mainGroup := mem_union_right _ (mem_union_left _ j.property)
    exact (notMem_empty _ (hn ▸ he)).elim
  exact (notMem_empty _ u.property).elim

end Draft14
end
end Tuza.ColorPlan.RegularIndex
