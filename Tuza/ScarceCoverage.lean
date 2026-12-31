import Tuza.ScarceInternal
import Tuza.WeakPartners

/-! # Coverage and boundary obligations for the family of §20 sites

Any incidence still uncovered on heads has an actual common contact
with a site outside this family. Its opposite cannot be dispensable.
A requested red class is always served. On tails an uncovered contact
must be dispensable, and its other end must be outside the family.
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


theorem PriorityJoin.incidence (J : C.PriorityJoin S T f p t)
    (hf : IsFeasible (triangles G) F) : C.Incidence S {f,p,t} f t :=
  ⟨J.contact,(J.common hf).contact hf,J.first,C.single_edge_blue hf J.left J.first,
   p,C.single_edge_blue hf J.right J.second,t,.inl J.outer,.inl ⟨J.outer,rfl⟩,rfl⟩

include h in
theorem PriceRow.partner {a : ScarceRate} (A : C.Scarce S f g m)
    (E : C.PriceRow S f g m a) (I : C.Incidence S W f k)
    (B : C.BasicKey f k) {Q U : Finset (Sym2 V)} {π : Order V}
    (hn : ¬a.demand C S Q f U π W k) :
    ∃ T p, C.PriorityJoin S T f p k ∧ W = {f,p,k} := by
  have hp : SinglePartner F S W := by
    have hc (hg : 2 ≤ (C.exteriorOptions g).card) : SinglePartner F S W :=
      (spoke_or_partner h A.single A.first (I.basic B)).resolve_left
        ((A.side hg).no_basic_spoke h A.single A.first _ A.first _)
    cases E with
    | direct _ => exact (hn trivial).elim
    | split _ _ _ =>
      have hd : C.Dispensable S W := by_contra fun hd => hn (.inl hd)
      exact hd.1
    | B hg _ => exact hc hg.ge
    | C3 hg _ => exact hc (by omega)
    | C4 hg _ => exact hc (by omega)
    | L _ _ _ H => exact H.single_partner h A.single A.first (I.basic B)
    | P _ _ _ H _ _ => exact H.single_partner h A.single A.first (I.basic B)
  obtain ⟨T,hT,hne,hc⟩ := hp
  obtain ⟨ht,_,_,_,p,_,r,_,hk,rfl⟩ := I
  obtain rfl := C.exterior_tag hk B.1
  obtain ⟨e,he,heT⟩ := not_disjoint_iff.mp hc
  rw [mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact (hne (singleton_injective (h.feasible.owner hT A.single
      (show e ∈ support {T} by simpa using heT) (by simpa using A.first)))).elim
  · exact ⟨_,_,⟨A.single,hT,A.first,heT,B.1,ht⟩,rfl⟩
  exact (B.1 (mem_union_left _ (IsFeasible.single_sub hT heT))).elim

namespace ScarceTable
variable (Y : C.ScarceTable) {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (Q : C.scarceSites → Finset (Sym2 V))
    {K : C.BlockKit} {c : V → Bool} {π : Order V} {σ : C.B → Fin 3}

include h hi

theorem head_boundary {B : Finset (Sym2 V)}
    (H : ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k →
      (e = Y.first i → C.BasicKey e k → Y.obligation L M pre I P Q i π W k) →
      ¬ K.secured true σ c W → ¬ Disjoint W B)
    (i : C.scarceSites) (J : C.Incidence i.val W e k)
    (hn : ¬K.secured true σ c W) (hd : Disjoint W B) :
    e = Y.first i ∧ k ∉ Q i ∧
    ∃ T p, T ∉ C.scarceSites ∧ C.PriorityJoin i.val T e p k ∧ W = {e,p,k} ∧
      ¬ C.Dispensable T W ∧ ¬ Y.obligation L M pre I P Q i π W k := by
  have hu : ¬ (e = Y.first i → C.BasicKey e k → Y.obligation L M pre I P Q i π W k) :=
    fun hh => H i W e k J hh hn hd
  push Not at hu
  obtain ⟨rfl,hb,hh⟩ := hu
  have hq : k ∉ Q i := fun hk => hh (ScarceRate.receives _ _ _ _ _ _ _ _ hk)
  obtain ⟨T,p,Z,rfl⟩ := (Y.row i).partner h (Y.face i) J hb hh
  have h₀ : ¬C.Dispensable T {Y.first i,p,k} := by
    rcases (Y.row i).stalled h hi (Y.face i) Z (Q i) _ π hh with h₁|h₁
    · exact fun h₂ => (Z.common h.feasible).ne (assign h hi Z.left Z.right h₁ h₂)
    exact h₁.1
  refine ⟨rfl,hq,T,p,?_,Z,rfl,h₀,hh⟩
  intro ht
  let j : C.scarceSites := ⟨T,ht⟩
  have hP : p = Y.first j :=
    by_contra fun he => (Y.face j).blank _ Z.second he _ (Z.flip.basic h.feasible)
  subst p
  have hc := (Y.internal h hi L M pre I P Q i j Z π).resolve_left hh
  have H' : C.Incidence j.val {Y.first i,Y.first j,k} (Y.first j) k := by
    rw [insert_comm]; exact Z.flip.incidence h.feasible
  exact H j _ _ _ H' (fun _ _ => hc) hn hd

end ScarceTable

include h hi in
theorem tail_boundary {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {B : Finset (Sym2 V)}
    (H : ∀ i : C.scarceSites, ∀ W e k, C.Incidence i.val W e k → ¬C.Dispensable i.val W →
      ¬ K.secured false σ c W → ¬ Disjoint W B)
    (i : C.scarceSites) (J : C.Incidence i.val W e k)
    (hn : ¬K.secured false σ c W) (hd : Disjoint W B) :
    C.Dispensable i.val W ∧ ∃ T p, T ∉ C.scarceSites ∧
      C.Incidence T W p k ∧ ¬ C.Dispensable T W := by
  have hd₁ : C.Dispensable i.val W := by_contra fun hh => H i W e k J hh hn hd
  have hs := (mem_filter.mp i.property).2.1.1
  obtain ⟨T,ht,hne,hp⟩ := hd₁.1
  have hd₂ : ¬C.Dispensable T W := fun hh => hne (assign h hi ht hs hh hd₁)
  obtain ⟨hw,hc,he,heB,p,hpB,r,hr,hrk,rfl⟩ := J
  obtain ⟨q,hq,hT⟩ := not_disjoint_iff.mp hp
  rw [mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact (hne (singleton_injective (h.feasible.owner ht hs
      (show q ∈ support {T} by simpa using hT) (by simpa using he)))).elim
  · have hu : C.Incidence T {e,q,r} q k :=
      ⟨hw,hc,hT,hpB,e,heB,r,hr,hrk,insert_comm _ _ _⟩
    exact ⟨hd₁,T,q,fun hT => H ⟨_,hT⟩ _ _ _ hu hd₂ hn hd,hu,hd₂⟩
  exact (C.red_out h.feasible hr (IsFeasible.single_sub (C.single_ordinary ht) hT)).elim


end
end Tuza.ColorPlan

