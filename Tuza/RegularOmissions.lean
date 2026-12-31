import Tuza.RegularIndex

/-! # Actual graph rows of the regular omission program (§12)

One row per ordinary choice missed by the supplement. The left and
right columns are its spokes, both having capacity one. The repair
construction can also retain separate purchases for other omissions.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 Credits
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {S T E Q : Finset (Sym2 V)} {x y d : V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def rows : Finset (X.sites × Finset (Sym2 V)) := by
  classical
  exact univ.filter fun z => C.Regular (X.single z.1) (X.edge z.1) z.2 ∧
    Disjoint z.2 (supplement G F)

def owner (r : X.rows) : X.sites := r.val.1
def choice (r : X.rows) : Finset (Sym2 V) := r.val.2

theorem regular (r : X.rows) :
    C.Regular (X.single (X.owner r)) (X.edge (X.owner r)) (X.choice r) :=
  (mem_filter.mp r.property).2.1

theorem survives (r : X.rows) : Disjoint (X.choice r) (supplement G F) :=
  (mem_filter.mp r.property).2.2

theorem row_of_choice (s : X.sites) (A : C.Regular (X.single s) (X.edge s) T)
    (hs : Disjoint T (supplement G F)) : ∃ r, X.owner r = s ∧ X.choice r = T :=
  ⟨⟨(s,T),mem_filter.mpr ⟨mem_univ _,A,hs⟩⟩,rfl,rfl⟩

def left (r : X.rows) : Sym2 V := (card_eq_two.mp (X.regular r).count).choose
def right (r : X.rows) : Sym2 V := (card_eq_two.mp (X.regular r).count).choose_spec.choose

theorem distinct (r : X.rows) : X.left r ≠ X.right r :=
  (card_eq_two.mp (X.regular r).count).choose_spec.choose_spec.1

theorem pair (r : X.rows) :
    (X.choice r).erase (X.edge (X.owner r)) = {X.left r,X.right r} :=
  (card_eq_two.mp (X.regular r).count).choose_spec.choose_spec.2

theorem shape (r : X.rows) :
    X.choice r = {X.edge (X.owner r),X.left r,X.right r} := by
  rw [← X.pair,insert_erase (X.regular r).chosen]

theorem spokes (r : X.rows) : C.OrdinarySpoke (X.left r) ∧ C.OrdinarySpoke (X.right r) :=
  ⟨(X.regular r).spoke (by rw [X.pair]; simp),(X.regular r).spoke (by rw [X.pair]; simp)⟩

abbrev Plans := RegularPlan X.owner X.left X.right

theorem plan_exists : Nonempty X.Plans := regular_plan _ _ _ X.distinct

include h hinj

/-- All exposed triangles are covered by the other payments or supply
a surviving row with this exact pair of spokes. -/
theorem exposed (L : C.OmissionSelection (X.omissions ∪ E)) (B : C.PaysChoices E Q)
    (ht : T ∈ triangles G) (hm : ¬ Disjoint T (core F))
    (hd : Disjoint T (core F \ (X.omissions ∪ E))) (hs : Disjoint T (supplement G F)) :
    ¬ Disjoint T Q ∨ ∃ r, X.choice r = T := by
  obtain ⟨x,y,d,rfl,he,hc⟩ := L.exposed h hinj ht hm hd
  rcases mem_union.mp he with hX|hE
  · obtain ⟨s,_,hxy⟩ := mem_image.mp hX
    have H := X.site s
    rw [hxy] at H
    obtain ⟨i,j,A⟩ := hc.resolve_left H.openEdge
    have hr : C.Regular (X.single s) (X.edge s) (tri x y d) := by
      rw [hxy]
      exact H.regular h hinj A
    obtain ⟨r,_,hR⟩ := X.row_of_choice s hr hs
    exact .inr ⟨r,hR⟩
  left
  rcases hc with ⟨b,hb,hc⟩|⟨i,j,A⟩
  · exact B.closing _ hE b hb hc _ ht (by simp [tri])
  rcases B.choice x y d hE i j A with hx|hy
  · exact not_disjoint_iff.mpr ⟨_,tip_edge _ _ _,hx⟩
  exact not_disjoint_iff.mpr ⟨_,by simp [tri],hy⟩

def listsWith (L : C.OmissionSelection (X.omissions ∪ E)) (B : C.PaysChoices E Q)
    (he : Disjoint X.omissions E) : RepairLists G F X.owner X.left X.right where
  unused := X.edge
  distinct := X.edge_inj h.feasible
  old := X.core_mem
  otherOmit := E
  otherBuy := Q
  sub := Subset.trans subset_union_right L.localFacts.sub
  separate := fun s => disjoint_left.mp he (mem_image_of_mem _ (mem_univ s))
  exposed := by
    intro T ht hm hd hs
    rcases X.exposed h hinj L B ht hm hd hs with hb|⟨r,rfl⟩
    · exact .inl hb
    exact .inr ⟨r,by rw [X.shape]; simp⟩

def lists : RepairLists G F X.owner X.left X.right :=
  X.listsWith h hinj (E := ∅) (Q := ∅)
    (by rw [union_empty]; exact (X.lengths h hinj).selection h hinj)
    ⟨by simp,by simp⟩ (by simp)

theorem deterministic (P : X.Plans) :
    (coveringNumber G : ℝ) + 2 * (books F).card + (∑ s, (1 - P.p s)) ≤
      3 * (F.card : ℝ) + (supplement G F).card + 6 * ((packingNumber G - F.card : ℕ) : ℝ) := by
  let L := X.lists h hinj
  have hd := (Nat.cast_le (α := ℝ)).mpr ((L.repairs P).six h)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hd
  have hs : (∑ s, (1 - P.p s)) ≤ (P.omitted.card : ℝ) - P.bought.card := P.saving
  have hn := L.net P
  rw [show L.otherOmit = ∅ from rfl,show L.otherBuy = ∅ from rfl,card_empty,
    Nat.cast_zero,sub_self,add_zero] at hn
  linarith only [hd,hs,hn]

end
end Tuza.ColorPlan.RegularIndex
