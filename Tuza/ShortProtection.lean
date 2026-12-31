import Tuza.CombinedLedger

/-! # Local coverage at K, including the optional short mark (§15) -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace ShortSpoke
variable (A : C.ShortSpoke S f e a r i)
    (K : C.BlockKit)
include A h

theorem missed_long {c : V → Bool} {coin : Bool} {selected : Prop} {σ}
    (ht : T ∈ C.fullTriangles f) (hu : ¬K.secured coin σ c T)
    (hd : Disjoint T (C.shortLong f e a r coin selected c)) :
    coin = true ∧ selected ∧ T ∉ C.longObligations f r ∧
      ∃ U g t, C.PriorityJoin S U f g t ∧ T = {f,g,t} := by
  obtain ⟨ht,g,hg,t,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  have h₁ : Cut.same c f = false := Bool.eq_false_iff.mpr fun he =>
    hu ⟨f,by simp,.inl ⟨C.single_edge_blue h.feasible A.single A.first,he⟩⟩
  have h₂ : Cut.same c g = false := Bool.eq_false_iff.mpr fun he =>
    hu ⟨g,by simp,.inl ⟨hg,he⟩⟩
  have ha : act f g c := ⟨h₁,h₂⟩
  have hh : coin = true ∧ selected := by
    have hn : ¬(coin = false ∨ ¬selected) := fun h =>
      disjoint_left.mp hd (by simp : f ∈ _) (shortLong_cross h₁ h)
    simp at hn
    exact hn
  obtain ⟨rfl,hsel⟩ := hh
  have hout : t ∉ extended G F := hr.resolve_right fun hm => hu ⟨t,by simp,
    .inr (K.paid_head h.feasible σ hm (Tuza.Requests.red_same ht c ha))⟩
  have hn : ({f,g,t} : Finset _) ∉ C.longObligations f r := fun he =>
    shortLong_obligation he hg hout ha hd
  refine ⟨rfl,hsel,hn,?_⟩
  obtain ⟨j,hj,hgj⟩ := mem_biUnion.mp (mem_sdiff.mp hg).1
  have hjF := (mem_sdiff.mp hj).1
  rcases h.feasible.valid _ hjF with ⟨U,_,rfl⟩|⟨U,_,Z,_,hne,_,rfl⟩
  · rw [support_singleton] at hgj
    exact ⟨_,_,_,⟨A.single,hjF,A.first,hgj,hout,ht⟩,rfl⟩
  have hB : ({U,Z} : PageGroup _) ∈ books (F \ C.B) := mem_filter.mpr ⟨hj,card_pair hne⟩
  by_cases hc : g ∈ core (F \ C.B)
  · obtain ⟨j,hj,hgj'⟩ := mem_biUnion.mp hc
    obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1 hjF (fixed_subset _ hgj') hgj
    have hrel := C.released_base hB hg hgj'
    obtain ⟨d,hcl,_⟩ := C.input _ hrel
    exact False.elim (hn (mem_union_right _ (mem_exteriorBases.mpr
      ⟨C.mem_baseTriangles.mpr ⟨ht,g,d,t,⟨_,hrel,hgj',hcl⟩,hr,rfl⟩,t,by simp,hout⟩)))
  exact False.elim (hn (mem_union_left _ (mem_obligations.mpr
    (.inl ⟨ht,g,t,⟨_,hB,hgj,hc⟩,hout,rfl⟩))))

end ShortSpoke

abbrev MarkBuy (C : ColorPlan G F) := Bool → (C.B → Fin 3) → (V → Bool) → Finset (Sym2 V)

def markBill (Y : C.MarkBuy) : ℚ :=
  72 * (𝔼 c, 𝔼 σ, ((Y true σ c).card : ℚ)) +
  44 * (𝔼 c, 𝔼 σ, ((Y false σ c).card : ℚ))

namespace KMember
variable (A : C.KMember S f e m a r i) (K : C.BlockKit)
include A h

theorem mark_payment (grouped : Bool) :
    ∃ Y : C.MarkBuy,
      markBill (C := C) Y ≤ (if C.OriginalShort S f e then 0 else if grouped then 11/2 else 11/3) ∧
      ∀ coin σ c, ∀ T ∈ C.fullTriangles e, ¬K.secured coin σ c T →
        ∀ Z : Finset (Sym2 V),
        (act e a c → ¬Disjoint {e,a,r} Z) →
        (grouped = false → coin = false → act e a c → e ∈ Z) →
        ¬Disjoint T (Z ∪ Y coin σ c) := by
  have onA {coin σ c} (hu : ¬K.secured coin σ c {e,a,r}) : act e a c :=
    ⟨Bool.eq_false_iff.mpr fun he => hu ⟨e,by simp,.inl
      ⟨C.single_edge_blue h.feasible A.single A.second,he⟩⟩,
     Bool.eq_false_iff.mpr fun ha => hu ⟨a,by simp,.inl ⟨A.ordinary.blue,ha⟩⟩⟩
  rcases A.extra with ⟨ho,he⟩|⟨b,d,s,J,hm,he⟩
  · refine ⟨fun _ _ _ => ∅,by simp [markBill,ho],?_⟩
    intro coin σ c T ht hu Z hZ _
    rw [he,mem_singleton] at ht
    subst T
    simpa using hZ (onA hu)
  have ho : ¬ C.OriginalShort S f e := fun hh =>
    notMem_empty _ (hh.2 e A.second A.diff.symm ▸ J.member)
  let P := fun c => grouped = true ∨ ¬act e a c
  let Y : C.MarkBuy := fun coin σ c => if coin then ∅ else K.payMark e b s P σ c
  refine ⟨Y,?_,?_⟩
  · simp only [markBill,Y,↓reduceIte,Bool.false_eq_true,card_empty,Nat.cast_zero,
      Fintype.expect_const,mul_zero,zero_add,ho]
    unfold P
    cases grouped
    · simpa using K.solo_mark h.feasible
        (show C.Trial e a from ⟨A.ordinary.blue,r,.inl A.outer,A.triangle⟩) J hm
    simpa using K.grouped_mark h.feasible J.triangle hm
  intro coin σ c T ht hu Z hZ htail
  rw [he,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact fun hd => hZ (onA hu) (hd.mono_right subset_union_left)
  have ha : act e b c :=
    ⟨Bool.eq_false_iff.mpr fun he => hu ⟨e,by simp,.inl
      ⟨C.single_edge_blue h.feasible A.single A.second,he⟩⟩,
     Bool.eq_false_iff.mpr fun hb => hu ⟨b,by simp,.inl ⟨J.call.blue h.feasible,hb⟩⟩⟩
  have hn : s ∉ K.buy coin σ c := fun hh => hu ⟨s,by simp,.inr hh⟩
  cases coin
  · refine not_disjoint_iff.mpr ⟨e,by simp,?_⟩
    by_cases hp : P c
    · exact mem_union_right _ ((K.mark_hits hp ha).resolve_left hn)
    have h₀ : grouped = false := Bool.eq_false_iff.mpr fun hh => hp (.inl hh)
    exact mem_union_left _ (htail h₀ rfl (by_contra fun hn => hp (.inr hn)))
  exact False.elim (hn (K.paid_head h.feasible σ hm (Tuza.Requests.red_same J.triangle c ha)))

end KMember
end
end Tuza.ColorPlan
