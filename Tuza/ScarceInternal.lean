import Tuza.ScarceSeries
import Tuza.Assign

/-! # Allocation of every basic contact between two §20 sites

A priority join not sent to a regular site or a K group remains
in the list of comparisons. Each such comparison uses the same order.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


theorem OptionSide.isBC (A : C.OptionSide S f g) : C.PriorityBC S f :=
  ⟨A.empty,_,A.edge,A.other,A.two⟩

theorem Scarce.side (A : C.Scarce S f g m) (hg : 2 ≤ (C.exteriorOptions g).card) :
    C.OptionSide S f g :=
  OptionSide.of_count A.second A.single A.fg.symm A.blank
    (by rw [← card_exteriorOptions A.single A.second]; exact hg)

variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    {m' n : Sym2 V}

include h in
theorem KLabels.opposite_bid (J : C.PriorityJoin S T f p t)
    (B : C.OptionSide T p n) (hw : C.Weak T) :
    p ∈ L.bids M pre I P S f g := by
  by_cases ho : C.ExteriorOption g t
  case neg => exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,_,_,_,J,B,ho⟩)
  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,_,J,ho⟩,?_⟩)
  intro hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨z,_,hz⟩ := (mem_filter.mp hp).2
    have he : T = I.single z := singleton_injective (h.feasible.owner J.right (I.site z).single
      (show p ∈ support {T} by simpa using J.second) (by simpa using hz))
    subst T
    exact hw.2.1 _ (I.site z).mem (I.site z).unused
  obtain ⟨W,hw',rfl⟩ := mem_image.mp (mem_inter.mp hp).1
  obtain ⟨_,_,H⟩ := L.valid W (L.ask_sub M pre hw')
  have he : T = W := singleton_injective (h.feasible.owner J.right H.single
    (show L.long W ∈ support {T} by simpa using J.second) (by simpa using H.first))
  subst T
  exact B.no_basic_spoke h J.right J.second _ H.second _
    ⟨H.triangle,_,_,H.ordinary,H.outer,rfl⟩

def Stalled (C : ColorPlan G F) (S : Finset (Sym2 V)) (f g : Sym2 V)
    (J : Finset (Sym2 V)) (π : Order V) (W : Finset (Sym2 V)) (t : Sym2 V) : Prop :=
  C.PriorityP S f ∨
  (∃ r, C.PriorityL S f g r ∧ ¬ splitDuty f (C.matchL S f) π W t) ∨
  (C.OptionSide S f g ∧ (3 ≤ (C.exteriorOptions g).card ∨ ¬ splitDuty f J π W t))

include h hi

theorem PriceRow.stalled {a : ScarceRate} (A : C.Scarce S f g m)
    (E : C.PriceRow S f g m a) (J : C.PriorityJoin S T f p t)
    (Q U : Finset (Sym2 V)) (π : Order V)
    (hn : ¬a.demand C S Q f U π {f,p,t} t) :
    C.Dispensable S {f,p,t} ∨ (¬C.Dispensable T {f,p,t} ∧ C.Stalled S f g U π {f,p,t} t) := by
  cases E with
  | direct _ => exact (hn trivial).elim
  | split _ _ _ => exact .inl (by_contra fun hd => hn (.inl hd))
  | B hg _ =>
    have B := A.side hg.ge
    refine .inr ⟨B.isBC.guard h hi (J.common h.feasible) J.outer,.inr (.inr ⟨B,.inr ?_⟩)⟩
    simp only [ScarceRate.demand] at hn
    split at hn
    · exact hn
    exact (hn trivial).elim
  | C3 hg _ =>
    have B := A.side (by omega)
    exact .inr ⟨B.isBC.guard h hi (J.common h.feasible) J.outer,.inr (.inr ⟨B,.inl hg.ge⟩)⟩
  | C4 hg _ =>
    have B := A.side (by omega)
    exact .inr ⟨B.isBC.guard h hi (J.common h.feasible) J.outer,.inr (.inr ⟨B,.inl (by omega)⟩)⟩
  | P _ _ _ H _ _ =>
    exact .inr ⟨H.guard h hi (J.common h.feasible) J.outer,.inl H⟩
  | L r _ hm H =>
    have he : ∀ e ∈ S, e ≠ f → e ≠ g → C.fullTriangles e = ∅ := by
      intro e he hef heg
      rw [A.face h,mem_insert,mem_insert,mem_singleton] at he
      rwa [(he.resolve_left hef).resolve_left heg]
    refine .inr ⟨H.guard h hi (J.common h.feasible) J.outer he,.inr (.inl ⟨r,H,?_⟩)⟩
    simp only [ScarceRate.demand] at hn
    split at hn
    · exact hn
    exact (hn trivial).elim

theorem PriorityJoin.two_sides (J : C.PriorityJoin S T f p t)
    (A : C.OptionSide S f g) (B : C.OptionSide T p n) :
    ¬3 ≤ (C.exteriorOptions g).card := by
  obtain ⟨_,_,_,U,ho,hn⟩ := B.away t
  have hc := A.card_two J.left (J.no_three_options h hi A U ho hn)
  rw [← card_exteriorOptions J.left A.edge] at hc
  omega

theorem no_stalled (J : C.PriorityJoin S T f p t) (hS : C.Weak S) (hT : C.Weak T)
    (π : Order V)
    (X : C.Stalled S f g (L.bids M pre I P S f g) π {f,p,t} t)
    (Y : C.Stalled T p n (L.bids M pre I P T p n) π {f,p,t} t) : False := by
  have hne : f ≠ p := fun he => disjoint_left.mp (J.separate h.feasible) J.first (he ▸ J.second)
  rcases X with A|⟨r,A,ha⟩|⟨A,ha⟩ <;> rcases Y with B|⟨s,B,hb⟩|⟨B,hb⟩
  · exact J.no_P_P h hi A B
  · exact J.flip.no_L_P h hi B A
  · exact J.no_P_BC h hi A B.isBC
  · exact J.no_L_P h hi A B
  · exact (split_protect π hne (mem_filter.mpr ⟨mem_univ _,_,_,_,_,J.flip,A⟩)
      (mem_filter.mpr ⟨mem_univ _,_,_,_,_,J,B⟩) (by simp : f ∈ ({f,p,t} : Finset _))
      (by simp) (k := t)).elim ha hb
  · exact J.no_L_BC h hi A B.isBC
  · exact J.flip.no_P_BC h hi B A.isBC
  · exact J.flip.no_L_BC h hi B A.isBC
  exact (split_protect π hne (L.opposite_bid h M pre I P J.flip A hS (g := n))
    (L.opposite_bid h M pre I P J B hT (g := g))
    (by simp : f ∈ ({f,p,t} : Finset _)) (by simp) (k := t)).elim
    (ha.resolve_left (J.two_sides h hi A B)) (hb.resolve_left (J.flip.two_sides h hi B A))

theorem ScarceTable.internal (Y : C.ScarceTable) (Q : C.scarceSites → Finset (Sym2 V))
    (i j : C.scarceSites) (J : C.PriorityJoin i.val j.val (Y.first i) (Y.first j) t)
    (π : Order V) :
    Y.obligation L M pre I P Q i π {Y.first i,Y.first j,t} t ∨
    Y.obligation L M pre I P Q j π {Y.first i,Y.first j,t} t := by
  by_contra! hn
  have ha := (Y.row i).stalled h hi (Y.face i) J (Q i)
    (L.bids M pre I P i.val (Y.first i) (Y.second i)) π hn.1
  have hb := (Y.row j).stalled h hi (Y.face j) J.flip (Q j)
    (L.bids M pre I P j.val (Y.first j) (Y.second j)) π
    (by rw [insert_comm]; exact hn.2)
  rw [insert_comm (Y.first j)] at hb
  rcases ha with ha|⟨ha,X⟩ <;> rcases hb with hb|⟨hb,Z⟩
  · exact (J.common h.feasible).ne (assign h hi J.left J.right ha hb)
  · exact hb ha
  · exact ha hb
  exact no_stalled h hi L M pre I P J (mem_filter.mp i.property).2.1
    (mem_filter.mp j.property).2.1 π X Z


end
end Tuza.ColorPlan

