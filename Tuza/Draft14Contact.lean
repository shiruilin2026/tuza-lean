import Tuza.Draft14Prices

/-! # §14. Complementary choices for a whole family of singles -/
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

variable (U : Supply F)

variable {b : Bool} {s : Draw (ContactIndex V)} {Q R' : X.Orders}

def between (i j : Fin (singleCount F)) (T : Edges V) (b : Bool)
    (s : Draw (ContactIndex V)) : Prop :=
  if isP X i ↔ isP X j then X.grants i T b s
  else if isP X i then b = false else b = true

include h

theorem within (H : C.Incidence (X.entry i) T e k)
    (hj : j ∈ D) (hn : j ≠ i) (hm : ¬Disjoint T (X.entry j))
    (nr : ¬ X.ToRegular i T) (hp : consent X D U i Q T b s) :
    between X i j T b s := by
  have he := beside_iff X h D H hj hn hm
  rcases hp.2.2 with hs|⟨hp,_,hb,hs⟩
  · by_cases ha : isP X i <;> by_cases hk : isP X j <;>
      simp [between,short,shortType,nr,he,ha,hk,issued,allow,grants,splitRule] at hs ⊢ <;>
      exact hs
  by_cases hk : isP X j
  · simpa [between,hp,hk] using hb
  simpa [longGate,he,nr,hk,between,hp,grants] using hs

theorem incompatible (H : C.Incidence (X.entry i) T e k)
    (hn : j ≠ i) (hm : ¬ Disjoint T (X.entry j))
    (ha : between X i j T b s) (hb : between X j i T b s) : False := by
  have hh := X.split_opposite h H hm hn
  by_cases hp : isP X i <;> by_cases hq : isP X j <;>
    simp only [between,hp,hq,grants,splitRule,issued,hh,mutual_exclusive] at ha hb <;>
    simp_all only [not_true_eq_false,iff_false,iff_true,
      ite_true,ite_false,Bool.false_eq_true]
  tauto

theorem no_pass_back (ho : D ⊆ X.outsideSites) (ha : i ∈ D) (hb : j ∈ D) (hn : j ≠ i)
    (H : C.Incidence (X.entry i) T e k) (J : C.Incidence (X.entry j) T f r)
    (hi : consent X D U i Q T b s) (hj : consent X D U j R' T b s) : False := by
  have ai := X.incident_meets H
  have aj := X.incident_meets J
  exact incompatible X h H hn aj
    (within X h D U H hb hn aj (X.no_partner_regular h H (ho hb) hn aj) hi)
    (within X h D U J ha hn.symm ai (X.no_partner_regular h J (ho ha) hn.symm ai) hj)

/-- Outside the family, the short duty is on tails only.
The heads alternative comes with the actual long edge and spoke witness. -/
theorem external (H : C.Incidence (X.entry i) T e k)
    (hj : j ∉ D) (hn : j ≠ i) (hm : ¬ Disjoint T (X.entry j))
    (nr : ¬ X.ToRegular i T) (hp : consent X D U i Q T b s) :
    b = false ∨ (b = true ∧ U i T b s ∧ ∃ g, C.AtM (X.entry i) g ∧ T ∈ C.basicTriangles g) := by
  have he (p : Prop) : ¬ beside X D i T p := by
    rintro ⟨l,hl,hn',hm',_⟩
    exact hj ((X.other_unique h H hm' hn' hm hn) ▸ hl)
  rcases hp.2.2 with hs|⟨_,hex,hb,hs⟩
  · exact .inl (by simpa [short,shortType,nr,he,issued,allow] using hs)
  exact .inr ⟨hb,by simpa [longGate,nr,he] using hs,hex⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
