import Tuza.SharedTicketsLabels

/-! # Constructing the mixed register from distinct contact triangles -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace TicketSheet
variable (A : C.TicketSheet J) (j : J) (i : C.release) (hv : IsFeasible (triangles G) F)


/-- An optional extra bit to guard a simultaneous substitution.
When no switch is possible the reserve can be empty. -/
structure Reserve (A : C.TicketSheet J) where
  pool : C.release → Finset V
  wanted : C.release → V → Bool
  offB : ∀ i, A.b i ∉ pool i
  offX : ∀ i, A.x i ∉ pool i
  fresh : ∀ i, Disjoint (A.rangeAt i .both ∪ A.rangeAt i .light) (pool i)
  small : ∀ i, (pool i).card ≤ 1

def plain : A.Reserve := ⟨fun _ => ∅,fun _ _ => true,by simp,by simp,by simp,by simp⟩

variable (U : A.Reserve)

include hv

omit [Fintype J] in
theorem at_pair {k : J} (hi : (A.row j).book = (A.row k).book)
    (ha : (A.row j).a = (A.row k).a) : j = k :=
  A.injective hv (Prod.ext hi ha)

theorem separate {r s} (hr : a ∈ A.rangeAt i r) (hs : a ∈ A.rangeAt i s) : r = s := by
  obtain ⟨u,hu,hr₁,rfl⟩ := (A.belongs i).mp hr
  obtain ⟨v,hv',hs₁,ha⟩ := (A.belongs i).mp hs
  obtain rfl := A.at_pair v hv (hv'.trans hu.symm) ha
  exact hr₁.symm.trans hs₁

theorem group : C.TicketGroup (A.data i) (A.rangeAt i .both)
    (A.rangeAt i .heads) (A.rangeAt i .light) := by
  have hs {r s} (hn : r ≠ s) : Disjoint (A.rangeAt i r) (A.rangeAt i s) :=
    disjoint_left.mpr fun _ hr hs => hn (A.separate i hv hr hs)
  refine ⟨?_,?_,hs (by decide),disjoint_union_left.mpr ⟨hs (by decide),hs (by decide)⟩⟩
  · intro a ha
    rcases mem_union.mp ha with hm|hm <;> obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i).mp hm <;>
      exact A.probe j hv (by simp [TicketRole.conditional,hr])
  intro a ha
  obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i).mp ha
  exact A.free j hv (by simp [TicketRole.conditional,hr])

def portfolio (hv : IsFeasible (triangles G) F) (U : A.Reserve) (i : C.release) :
    C.TicketPortfolio (A.data i) where
  L := A.rangeAt i .both
  M := A.rangeAt i .heads
  B := A.rangeAt i .light
  I := A.rangeAt i .prime
  Z := A.rangeAt i .late
  group := A.group i hv
  extra := by
    intro a ha
    rcases mem_union.mp ha with hm|hm <;> obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i).mp hm <;>
      exact A.free j hv (by simp [TicketRole.conditional,hr])
  separate := by
    have hs {r s} (hn : r ≠ s) : Disjoint (A.rangeAt i r) (A.rangeAt i s) :=
      disjoint_left.mpr fun _ hr hs => hn (A.separate i hv hr hs)
    simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨⟨hs (by decide),hs (by decide)⟩,hs (by decide)⟩,
      ⟨hs (by decide),hs (by decide)⟩,hs (by decide)⟩
  distinct := disjoint_left.mpr fun _ hr hs => (by decide : TicketRole.late ≠ .prime)
    (A.separate i hv hr hs)
  paired := A.pairedAt i
  Y := A.read (fun j => (A.row j).y) Prod.snd i
  W := A.read (fun j => (A.row j).w) Prod.snd i
  T := A.read A.sign (fun p => U.wanted p.1 p.2) i
  individual := by
    intro a ha hp
    obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i).mp ha
    obtain ⟨k,hk,hp₁,he⟩ := (A.paired _).mp hp
    obtain rfl := A.at_pair k hv hk he
    rw [A.at_row _ hv,A.at_row _ hv]
    exact A.prime _ hv hr hp₁
  mixed := by
    intro a ha
    obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i).mp ha
    rw [A.at_row _ hv,A.at_row _ hv,A.at_row _ hv]
    exact A.late _ hv hr
  reserve := U.pool i
  offLeft := U.offB i
  offRight := U.offX i
  fresh := U.fresh i
  small := U.small i

def register (hv : IsFeasible (triangles G) F) (U : A.Reserve) : C.Register :=
  ⟨A.data,A.base,A.portfolio hv U⟩

theorem edge : (A.register hv U).edge (A.row j).book = (A.row j).base :=
  (A.label j hv).symm

theorem contacts : (A.register hv U).contacts = univ.image (fun j => (A.row j).contact) := by
  apply Subset.antisymm
  · intro T ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have hit {r} (hr : a ∈ A.rangeAt i r) :
        tri (A.data i).b (A.data i).x a ∈ univ.image (fun j => (A.row j).contact) := by
      obtain ⟨j,rfl,_,rfl⟩ := (A.belongs i).mp hr
      exact mem_image.mpr ⟨_,mem_univ _,A.contact j hv⟩
    simp only [TicketPortfolio.users,mem_union] at ha
    rcases ha with ((ha|ha)|ha)|(ha|ha)
    · exact hit (r := .both) ha
    · exact hit (r := .heads) ha
    · exact hit (r := .light) ha
    · exact hit (r := .late) ha
    exact hit (r := .prime) ha
  intro T ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  refine mem_biUnion.mpr ⟨_,mem_univ (A.row j).book,mem_image.mpr
    ⟨(A.row j).a,?_,(A.contact j hv).symm⟩⟩
  have hh := A.member j
  simp only [register,portfolio,TicketPortfolio.users,mem_union]
  cases hr : (A.row j).role <;> rw [hr] at hh <;> tauto

omit hv in
def Separate : Prop := ∀ j k, (A.row j).role = .both → (A.row k).role = .both →
  (A.row j).demand = (A.row k).demand → (A.row j).book = (A.row k).book

theorem unique (hd : A.Separate) : (A.register hv U).Unique := by
  intro i k _ _ a ha y hy he
  obtain ⟨j,rfl,hr,rfl⟩ := (A.belongs i (r := .both)).mp ha
  obtain ⟨l,rfl,hl,rfl⟩ := (A.belongs k (r := .both)).mp hy
  exact hd j l hr hl ((A.demand j hv).symm.trans (he.trans (A.demand l hv)))

end TicketSheet


end
end Tuza.ColorPlan

