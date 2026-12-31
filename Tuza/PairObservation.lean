import Tuza.PairLabels

/-! # Compatible settlements for any two sites sharing a short request -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


def PrimeAt (i : Fin (singleCount F)) (T : Edges V) :=
  ∃ W e f r, C.PrimeRule (X.entry i) T W e f r

def PairTerms (i : Fin (singleCount F)) (T : Edges V) (H J : Event V) :=
  ∃ W e f r E, C.PrimeRule (X.entry i) T W e f r ∧ C.PaymentPair T W r E H ∧
    mass (fun c => (E c ∧ ¬ H c) ∧ ¬ J c) ≤ 1/16

include h

theorem entry_face {x y : V} (he : s(x,y) ∈ X.entry i) : ∃ z, X.entry i = tri x y z := by
  obtain ⟨a,b,c,_,_,_,ht⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ (X.entry_single i)).subset (mem_singleton_self _))
  rw [ht] at he ⊢
  exact page_form he

theorem common_orientation (hj : i ≠ j) (A : C.PrimeRule (X.entry i) T W e f r)
    (B : C.PrimeRule (X.entry j) T Z g k t) :
    ∃ x u w v z, C.RequestPair x u w v z ∧ T = tri x u w ∧
      X.entry i = tri x u v ∧ X.entry j = tri x w z := by
  obtain ⟨ht,p,_,q,hq,ht'⟩ := C.mem_basicTriangles.mp A.primary
  have hk : k ∈ T := by
    obtain ⟨_,_,_,_,_,ht''⟩ := C.mem_basicTriangles.mp B.primary
    rw [ht'']; simp
  have hd : Disjoint (X.entry i) (X.entry j) := by
    have hd : Disjoint (support {X.entry i}) (support {X.entry j}) :=
      h.feasible.disjoint (X.entry_single i) (X.entry_single j)
        (fun he => hj (X.entry.injective (singleton_inj.mp he)))
    simpa using hd
  have he : k = p := by
    rw [ht',mem_insert,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact False.elim (disjoint_left.mp hd A.short B.short)
    · rfl
    exact False.elim (hq (mem_union_left _ (IsFeasible.single_sub B.single B.short)))
  subst p
  obtain ⟨x,u,w,rfl,rfl,rfl,hT⟩ := named_contact ht ht'
  obtain ⟨v,hv⟩ := X.entry_face h A.short
  obtain ⟨z,hz⟩ := X.entry_face h B.short
  have hadj : G.Adj u w := triangle_subset_edges G ht (by rw [ht']; simp : s(u,w) ∈ _)
  exact ⟨x,u,w,v,z,⟨hv ▸ A.single,hz ▸ B.single,
    fun he => hj (X.entry.injective (hv.trans (he.trans hz.symm))),hadj,hq⟩,hT,hv,hz⟩


theorem pair_terms (hj : i ≠ j) (ha : X.PrimeAt i T) (hb : X.PrimeAt j T) :
    ∃ H J, X.PairTerms i T H J ∧ X.PairTerms j T J H := by
  obtain ⟨W,e,f,r,A⟩ := ha
  obtain ⟨Z,g,k,t,B⟩ := hb
  obtain ⟨x,u,w,v,z,R,hT,hS,hU⟩ := X.common_orientation h hj A B
  have hT' : T = tri x w u := hT.trans (by rw [tri_rotate,tri_swap,← tri_rotate])
  obtain ⟨y,y',a,b,H,hH⟩ := R.payment_side h (hS ▸ A.light) (hT ▸ A.payment)
  obtain ⟨d,d',m,n,J,hJ⟩ := R.swap.payment_side h (hU ▸ B.light) (hT' ▸ B.payment)
  rw [← hT] at hH
  rw [← hT'] at hJ
  exact ⟨act a b,act m n,⟨W,e,f,r,_,A,hH,(R.neither h H J).le⟩,
    ⟨Z,g,k,t,_,B,hJ,(R.swap.neither h J H).le⟩⟩

variable (M : Contract C)

theorem terms_net {H J : Event V} {u : Bool}
    (A : X.PairTerms i T H J) (hi' : i ∈ X.outsiders D) (hj : j ∈ X.outsiders D)
    (hm : Pledges M i T H J u) (hn : Pledges M j T J H (!u)) :
    X.NetClaim K P D L M i (687/8) := by
  obtain ⟨_,_,_,_,_,R,B,hs⟩ := A
  exact X.paired_side h K P D L M R B hs hi' hj hm hn

end
end Tuza.ColorPlan.RegularIndex

