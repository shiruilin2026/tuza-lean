import Tuza.OrdinarySpokes

/-! # Paying two contacts by a common edge -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
variable {U : Finset (Sym2 V)} {p q d : Sym2 V}

/-- Two active contacts sharing a purchasable edge. The events are defined
on the original vertex bits, so their joint law is available in either branch. -/
structure PaymentPair (C : ColorPlan G F) (T U : Finset (Sym2 V)) (r : Sym2 V)
    (X Y : Event V) : Prop where
  distinct : T ≠ U
  left : r ∈ T
  right : r ∈ U
  rates : Matched X Y
  need : ∀ (K : C.BlockKit) b σ c,
    (¬K.secured b σ c T → X c) ∧ (¬K.secured b σ c U → Y c)

variable {X Y : Event V} {I : Type*} [Fintype I] [DecidableEq I]

namespace PaymentPair
variable (D : C.PaymentPair T U r X Y)
include D

theorem flip : C.PaymentPair U T r Y X where
  distinct := D.distinct.symm
  left := D.right
  right := D.left
  rates := ⟨D.rates.second,D.rates.first,by
    rw [show (fun c => Y c ∧ X c) = (fun c => X c ∧ Y c) by ext c; exact and_comm]
    exact D.rates.joint⟩
  need K b σ c := (D.need K b σ c).symm

omit [Fintype I] [DecidableEq I] in
theorem protects (A B : Gate I) (K : C.BlockKit) (b : Bool) (σ : C.B → Fin 3)
    (c : V → Bool) (s : Draw I) :
    (¬K.secured b σ c T → Disjoint T (cancelPair A B X Y r b s c) → A b s) ∧
    (¬K.secured b σ c U → Disjoint U (cancelPair A B X Y r b s c) → B b s) := by
  constructor
  · intro hn hd
    exact (keep_pair A B X Y r b s c (disjoint_left.mp hd D.left)).1
      ((D.need K b σ c).1 hn)
  intro hn hd
  exact (keep_pair A B X Y r b s c (disjoint_left.mp hd D.right)).2
    ((D.need K b σ c).2 hn)

end PaymentPair

include h
theorem TwoEntries.payment (A : C.TwoEntries e f p r k) (hs : {S} ∈ F) (he : e ∈ S) :
    C.PaymentPair {e,f,r} {e,p,k} e (act e f) (act e p) ∨ {e,f,r} = ({e,p,k} : Finset _) := by
  by_cases hn : ({e,f,r} : Finset _) = {e,p,k}
  · exact .inr hn
  refine .inl ⟨hn,by simp,by simp,matched_list A h.feasible,?_⟩
  intro K b σ c
  have he' := C.nonbase_blue (C.single_nonbase h.feasible hs he)
  exact ⟨fun hm => ⟨Bool.eq_false_iff.mpr fun hh => hm ⟨e,by simp,.inl ⟨he',hh⟩⟩,
      Bool.eq_false_iff.mpr fun hh => hm ⟨f,by simp,.inl ⟨A.blue,hh⟩⟩⟩,
    fun hm => ⟨Bool.eq_false_iff.mpr fun hh => hm ⟨e,by simp,.inl ⟨he',hh⟩⟩,
      Bool.eq_false_iff.mpr fun hh => hm ⟨p,by simp,.inl ⟨A.other,hh⟩⟩⟩⟩

theorem list_payment (hs : {S} ∈ F) (he : e ∈ S) (hl : C.basicSize e = 2) :
    ∃ T U X Y, C.basicTriangles e = {T,U} ∧ C.PaymentPair T U e X Y := by
  obtain ⟨r,A⟩ := basicKey_positive (by omega : 1 ≤ C.basicSize e)
  obtain ⟨f,p,k,H⟩ := two_entries hs he hl A
  refine ⟨_,_,_,_,H.list,(H.payment h hs he).resolve_right ?_⟩
  intro hh
  unfold basicSize at hl
  simp [H.list,hh] at hl

theorem Primary.payment (A : C.Primary e f r) (B : C.Primary g d r)
    (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S) (hne : e ≠ g) :
    C.PaymentPair {e,f,r} {g,d,r} r (act e f) (act g d) := by
  have hn := A.red_diff h B hs he hg hne
  refine ⟨hn,by simp,by simp,matched_red A.triangle B.triangle hn,?_⟩
  intro K b σ c
  have he' := C.nonbase_blue (C.single_nonbase h.feasible hs he)
  have hg' := C.nonbase_blue (C.single_nonbase h.feasible hs hg)
  exact ⟨fun hm => ⟨Bool.eq_false_iff.mpr fun hh => hm ⟨e,by simp,.inl ⟨he',hh⟩⟩,
      Bool.eq_false_iff.mpr fun hh => hm ⟨f,by simp,.inl ⟨A.trial.1,hh⟩⟩⟩,
    fun hm => ⟨Bool.eq_false_iff.mpr fun hh => hm ⟨g,by simp,.inl ⟨hg',hh⟩⟩,
      Bool.eq_false_iff.mpr fun hh => hm ⟨d,by simp,.inl ⟨B.trial.1,hh⟩⟩⟩⟩

end
end Tuza.ColorPlan
