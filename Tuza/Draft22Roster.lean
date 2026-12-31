import Tuza.Draft22Proof
import Tuza.Draft21TeamPaid

/-! # §§17–22. Building rows for the joint payment

The configuration with three standard requests pays the entire
three-request price even if two of its triangles coincide. The charge
for a pair of dependent permissions is treated separately in the draft
and is not replaced here by the price of independent requests.
-/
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


open Tuza.Requests (Offer)

variable {S : Edges V} {g p d t a l : Sym2 V}

/-- A third short request is allowed when its full price was paid. -/
theorem three_requests (U : Finset (Edges V)) (hu : U.card ≤ 3)
    (hd : ∀ T ∈ U, C.DraftDuty S T .standard)
    (hp : K.DraftPlan S (fun coin T => coin = true ∧ T ∈ U) (3 * Offer.standard.price)) :
    Nonempty (DraftRow K S) := by
  obtain ⟨P,Y,hP,hl,hb,hc⟩ := hp
  refine ⟨⟨.standard,U,hu,hd,P,hP,Y,hl,?_,hc⟩⟩
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ?_)) hb
  · exact_mod_cast hu
  unfold Offer.price
  positivity

include h hi in
theorem short_growth (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d t)
    (ho : t ∉ extended G F) (hn : t ≠ r) (J : C.SideBase S e f a l k)
    (hs : k ∉ extended G F) : Nonempty (DraftRow K S) := by
  obtain ⟨U,hu,hd,hp⟩ := different_three22 h hi K A H ho hn J hs
  exact three_requests K _ hu hd hp

include h hi in
theorem shared_mark (A : C.ThirdGrowth S e f g r) (H : C.SideBase S e g p d r)
    (J : C.SideBase S e f a l k) (hm : k ∈ extended G F)
    (hf : ∀ T t, C.Incidence S T e t → t ∉ extended G F → ¬C.Dispensable S T) :
    Nonempty (DraftRow K S) := by
  obtain ⟨R,Y,hR,hl,hp,hc⟩ := shared_mark22 h hi K A H J hm
    (show C.Tests e ∅ from by simp [Tests])
  refine ⟨⟨.standard,∅,by simp,by simp,R,hR,Y,hl,by simpa using hp,?_⟩⟩
  intro b σ c T f q I hd hn0 hy
  rcases hc b σ c T f q I hd hn0 hy with hr|⟨_,hD,⟨m,M⟩,_⟩
  · exact .inl hr
  have ho : OpenTriad G F T := by
    have hq := hd.resolve_left (fun h => h hD)
    obtain ⟨_,_,_,_,_,_,p,_,ht,rfl⟩ := I
    have he := C.exterior_tag ht hq
    exact ⟨p,by simp,he.symm ▸ hq⟩
  have x : m ∉ extended G F := by
    obtain ⟨_,_,_,he,p,hp,t,_,H,rfl⟩ := M
    obtain ⟨z,hz,hn⟩ := ho
    rw [mem_insert,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact (hn (mem_union_left _ (in_old_support (mem_sdiff.mp he).1))).elim
    · exact (hn (mem_union_left _ (in_old_support (mem_sdiff.mp hp).1))).elim
    rwa [← C.tag_exterior hn H]
  exact (hf T m M x hD).elim

/-- Conditions on the lists, with no prior choice of a cover. -/
inductive ShortLists (X : C.RegularIndex) (i : Fin (singleCount F)) : Prop where
  | usual : Listed X i → ShortLists X i
  | growth {e f g r p d t a l k : Sym2 V} : C.ThirdGrowth (X.entry i) e f g r →
      C.SideBase (X.entry i) e g p d t → t ∉ extended G F → t ≠ r →
      C.SideBase (X.entry i) e f a l k → k ∉ extended G F → ShortLists X i
  | marked {e f g r p d a l k : Sym2 V} : C.ThirdGrowth (X.entry i) e f g r →
      C.SideBase (X.entry i) e g p d r → C.SideBase (X.entry i) e f a l k →
      k ∈ extended G F →
      (∀ T t, C.Incidence (X.entry i) T e t → t ∉ extended G F →
        ¬C.Dispensable (X.entry i) T) → ShortLists X i

include h hi in
theorem short_rows (H : ∀ i ∈ late X, ShortLists X i) :
    Nonempty (X.DraftFamily K (late X)) := by
  refine ⟨⟨fun i => Classical.choice ?_⟩⟩
  cases H i i.property with
  | usual hm => exact listed_row X h hi K hm
  | growth A B ho hn J hs => exact short_growth h hi K A B ho hn J hs
  | marked A B J hm hf => exact shared_mark h hi K A B J hm hf

def clearLists :=
  ∀ i ∈ late X, ∀ S ∈ C.scarceSites, ∀ f e r, C.PriorityJoin S (X.entry i) f e r →
    ¬ C.Dispensable S {f,e,r} ∧ ¬C.FanPriority S f ∧ ¬ C.AtY S f

include h hi in
theorem short_paid [Nonempty V] (H : ∀ i ∈ late X, ShortLists X i)
    (ho : clearLists X) :
    ∃ A : X.Balanced K P, Cut.IntegerBill 21 (15 * packingNumber G)
      (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨A⟩ := short_rows X h hi K H
  apply paid21YK X h hi K P A
  rintro i T _ S hS f e r J rfl
  exact ho i i.property S hS f e r J

end Draft14
end
end Tuza.ColorPlan.RegularIndex

namespace Tuza.NormalBlocks
open Finset Components Sym2 ColorPlan.RegularIndex.Draft14
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B)
    {C : ColorPlan G (B ∪ O)} (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card) (hi : C.DistinctInputs)
    (X : C.RegularIndex)
include N hb hm hr hi

theorem short_lists [Nonempty V] (H : ∀ i ∈ late X, ShortLists X i) (ho : clearLists X) :
    DraftResults G (B ∪ O) 21 21 (retained22 O B X) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  have hx := N.draft23 hb hm hr hi K X P (short_paid X N.optimal hi K P H ho)
  norm_num at hx
  exact hx
end
end Tuza.NormalBlocks
