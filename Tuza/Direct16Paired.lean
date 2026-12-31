import Tuza.Direct16Intake
import Tuza.LinkedGiant

/-! ## §16. Two exterior contacts on the short demand and one on the long one

The red common to both arms and the second option on the short arm
supply the two witnesses used by the exclusions in this paragraph. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


variable {s a b m n l q' : Sym2 V} {j : PageGroup (Sym2 V)}
    (J : C.PriorityJoin (X.entry i) S f g r)

include h hi

theorem linked_base16 (hp : A.joint16) :
    ∃ a d p l t a' d' t', C.LinkedBase (X.entry i) A.long A.short a d p l t ∧
      C.SideBase (X.entry i) A.long A.short a' d' t' ∧ t' ∉ extended G F ∧ t ≠ t' := by
  obtain ⟨hf,hg,hne⟩ := A.arms h
  have hc : (C.exteriorOptions A.long).card = 1 :=
    (card_exteriorOptions (X.entry_single i) hf).trans hp.1
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (C.exteriorOptions A.long).card by omega)
  obtain ⟨a,d,p,l,H⟩ := linked_of_exterior hg hf hne
    (mem_exteriorOptions.mp (A.sizes.shared_options h hi ht)) (mem_exteriorOptions.mp ht)
  have hb : (C.exteriorOptions A.short).card = 2 :=
    (card_exteriorOptions (X.entry_single i) hg).trans hp.2
  obtain ⟨t',ht',hne'⟩ := (option_two hb.ge).avoid t
  obtain ⟨a',d',U⟩ := ht'.side hg hne
  exact ⟨_,_,_,_,_,_,_,_,H,U,ht'.1,hne'.symm⟩

include J

omit hi in
theorem paired_arm16 (hp : A.paired16 {f,g,r}) : f = A.long := by
  rw [←A.join16 h J]
  exact ite_eq_left hp.2

theorem giant16 (hp : A.paired16 {f,g,r}) (B : C.Giant S g k n b s j)
    (Z : C.SideBase S g m q q' l) : s = r ∨ l = r := by
  obtain rfl := A.paired_arm16 h J hp
  obtain ⟨_,_,_,_,_,_,_,_,H,U,hU,hn⟩ := A.linked_base16 h hi hp.1
  exact H.giant h hi J U hU hn B Z

theorem priorityB16 (hp : A.paired16 {f,g,r}) (D : C.OptionSide S g k) :
    C.ExteriorOption k r ∧ ∃ a d p l t, C.LinkedBase (X.entry i) f A.short a d p l t ∧
    ∀ b m s, C.SideBase S g k b m s → s ∉ extended G F → s ≠ r → C.Clashes d m := by
  obtain rfl := A.paired_arm16 h J hp
  obtain ⟨_,_,_,_,_,_,_,_,H,U,hU,hn⟩ := A.linked_base16 h hi hp.1
  obtain ⟨he,hc⟩ := H.BC h hi J U hU hn D
  exact ⟨he,_,_,_,_,_,H,hc⟩

theorem noP16 (hp : A.paired16 {f,g,r}) : ¬C.PriorityP S g := by
  obtain rfl := A.paired_arm16 h J hp
  obtain ⟨_,_,_,_,_,_,_,_,H,_⟩ := A.linked_base16 h hi hp.1
  exact H.no_P h hi J

theorem noL16 (hp : A.paired16 {f,g,r}) : ¬C.PriorityL S g k s := by
  obtain rfl := A.paired_arm16 h J hp
  obtain ⟨_,_,_,_,_,_,_,_,H,_⟩ := A.linked_base16 h hi hp.1
  exact H.no_L h hi J

theorem priorityC16 (ht : {f,g,r} ∈ A.ask16) (B : C.OptionSide S g k)
    (hc : 3 ≤ (C.exteriorOptions k).card) : A.limit16 {f,g,r} = 12 := by
  apply A.twelve16 h hi J ht
  intro e s he hd ho
  obtain ⟨_,_,U⟩ := ho.side he hd
  by_contra hn
  apply J.flip.no_three_options h hi B U ho.1 hn
  simpa only [Three,two_lt_card_iff,mem_exteriorOptions] using
    (show 2 < (C.exteriorOptions k).card from hc)

omit h hi J in
private theorem option_side16 (B : C.Scarce S g k m) (hc : 2 ≤ (C.exteriorOptions k).card) :
    C.OptionSide S g k := ⟨B.blank,B.second,B.fg.symm,option_two hc⟩

variable {rate : ScarceRate} (B : C.Scarce S g k m) (D : C.PriceRow S g k m rate)
include B D

theorem scarce16 (ht : {f,g,r} ∈ A.ask16) (hp : A.paired16 {f,g,r})
    (hn : rate ≠ .direct) (hs : rate ≠ .split) : rate = .B ∧ C.ExteriorOption k r := by
  have h₃ (hc : 3 ≤ (C.exteriorOptions k).card) : False := by
    have H := A.priorityC16 h hi J ht (option_side16 B (by omega)) hc
    exact A.not_paired16 (by rw [H]; norm_num) hp
  cases D with
  | direct => contradiction
  | split => contradiction
  | B hc _ => exact ⟨rfl,(A.priorityB16 h hi J hp (option_side16 B hc.ge)).1⟩
  | C3 hc _ => exact (h₃ hc.ge).elim
  | C4 hc _ => exact (h₃ (by omega)).elim
  | L _ _ _ H => exact (A.noL16 h hi J hp H).elim
  | P _ _ _ H _ _ => exact (A.noP16 h hi J hp H).elim

theorem expensive16 (ht : {f,g,r} ∈ A.ask16)
    (he : rate = .C3 ∨ rate = .C4) : A.limit16 {f,g,r} = 12 := by
  have hc : 3 ≤ (C.exteriorOptions k).card := by
    rcases he with rfl|rfl <;> cases D <;> omega
  exact A.priorityC16 h hi J ht (option_side16 B (by omega)) hc

theorem Intake16.scarce (H : Intake16 C (X.entry i) f r) : rate = .direct ∨ rate = .split := by
  have h₁ := H.protectedAt h hi J
  have step (hc : 2 ≤ (C.exteriorOptions k).card) : False :=
    h₁.noBC ⟨B.blank,_,B.second,B.fg.symm,option_two hc⟩
  cases D with
  | direct => exact .inl rfl
  | split => exact .inr rfl
  | B hc _ => exact (step hc.ge).elim
  | C3 hc _ => exact (step (by omega)).elim
  | C4 hc _ => exact (step (by omega)).elim
  | L _ _ _ U => exact (H.no_L h hi J U).elim
  | P _ _ _ U _ _ => exact (h₁.noP U).elim


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
