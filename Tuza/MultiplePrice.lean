import Tuza.LinkedSavings
import Tuza.CreditsPrices

/-! # Costs of the long rules with multiple additions (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits
open scoped BigOperators Classical
noncomputable section
variable (I : C.RegularIndex) (P : I.Plans)

def RegularIndex.enabledBasic (S : Finset (Sym2 V)) (f : Sym2 V) : Finset I.sites :=
  univ.filter fun i => 0 < P.p i ∧ ∃ g t, C.CommonContact S (I.single i) f g t ∧ t ∉ extended G F

theorem RegularIndex.enabledBasic_choice {i : I.sites} (hi : i ∈ I.enabledBasic P S f) :
    ∃ g t m R, C.CommonContact S (I.single i) f g t ∧ t ∉ extended G F ∧
      C.Regular (I.single i) m R ∧ Disjoint R (supplement G F) := by
  obtain ⟨hp,_,_,W,ht⟩ := (mem_filter.mp hi).2
  obtain ⟨_,rfl,_⟩ := P.enabled_choice hp
  exact ⟨_,_,_,_,W,ht,I.regular _,I.survives _⟩

include h hinj in
theorem DoubleLinked.enabled (D : C.DoubleLinked S f e) :
    (I.enabledBasic P S f).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨_,_,_,_,W,ht,L,hs⟩ := I.enabledBasic_choice P hi
  obtain ⟨_,_,_,_,W',ht',L',hs'⟩ := I.enabledBasic_choice P hj
  exact I.single_inj (D.regular_unique h hinj W W' ht ht' L L' hs hs').1

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include A h hinj

theorem regular_count (hy : 3 ≤ (C.exteriorBases s(u,x)).card) :
    (I.enabledBasic P (tri u v x) s(v,x)).card ≤ 1 ∧
    (4 ≤ (C.exteriorBases s(u,x)).card → I.enabledBasic P (tri u v x) s(v,x) = ∅) := by
  constructor
  · refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨_,_,_,_,W,ht,L,hs⟩ := I.enabledBasic_choice P hi
    obtain ⟨_,_,_,_,W',ht',L',hs'⟩ := I.enabledBasic_choice P hj
    exact I.single_inj (A.regular_unique h hinj hy W W' ht ht' L L' hs hs').1
  intro hh
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨_,_,_,_,W,ht,L,hs⟩ := I.enabledBasic_choice P hi
  have := (A.regular_away h hinj hy W ht L hs).1
  omega

/-- Both long demands have two common exterior options. The
two Boolean arguments record whether a transfer has been received. -/
theorem double_cost (hx : 2 ≤ (C.exteriorBases s(v,x)).card) (long short : Bool) :
    ∃ y z, s(x,y) ≠ s(x,z) ∧ C.ExteriorOption s(v,x) s(x,y) ∧
      C.ExteriorOption s(v,x) s(x,z) ∧
      22 + 77/4 +
      (if long then 135/4 - 39/4 else 2*(27/4) + 5*((I.enabledBasic P (tri u v x) s(v,x)).card : ℚ) : ℚ) +
      (if short then 63/2 - 39/4 else 2*(27/4) + 5*((I.enabledBasic P (tri u v x) s(u,x)).card : ℚ) : ℚ) -
      (if long && short then 72 * (𝔼 c : V → Bool, bit (twoSavingsEvent (G := G) (F := F)
        (C.basicTips u x ∪ C.basicTips v x) u v x y z c)) else 0) ≤ 86 := by
  have D := A.double h hinj hx
  obtain ⟨y,z,hne,_,hy,_,hz,hc⟩ := A.savings h D
  have hf : ((I.enabledBasic P (tri u v x) s(v,x)).card : ℚ) ≤ 1 := by
    exact_mod_cast D.enabled h hinj I P
  have hg : ((I.enabledBasic P (tri u v x) s(u,x)).card : ℚ) ≤ 1 := by
    exact_mod_cast D.flip.enabled h hinj I P
  refine ⟨y,z,hne,hy,hz,?_⟩
  cases long <;> cases short <;> norm_num <;> linarith

theorem high_cost (hy : 3 ≤ (C.exteriorBases s(u,x)).card) (j : ℕ) :
    22 + 77/4 - 44/32 + (if (C.exteriorBases s(u,x)).card = 3 then 3*(27/4)+12 else 36) +
       5*((I.enabledBasic P (tri u v x) s(v,x)).card : ℚ) + boundedNet 1 (39/4) j ≤ 86 := by
  obtain ⟨hc,h₀⟩ := A.regular_count h hinj I P hy
  have hcc : ((I.enabledBasic P (tri u v x) s(v,x)).card : ℚ) ≤ 1 := by exact_mod_cast hc
  split
  · linarith [multiple_high j]
  rw [h₀ (by omega),card_empty,Nat.cast_zero]
  linarith [multiple_high j]

omit A in
theorem high_spoke_cost (hy : 3 ≤ (C.exteriorBases e).card) (B : C.ShortSpoke S f e a r i)
    (j : ℕ) :
    22 + 77/4 - 44/32 + 36 + 5*(I.enabledBasic P S f).card + boundedNet 1 (39/4) j ≤ 86 := by
  have h₀ : I.enabledBasic P S f = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,_,_,_,W,ht,L,hs⟩ := I.enabledBasic_choice P hi
    exact B.no_high_regular h hinj W ht L hs hy
  rw [h₀,card_empty,Nat.cast_zero]
  linarith [multiple_high j]

end MultipleLengths
end
end Tuza.ColorPlan
