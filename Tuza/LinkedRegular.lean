import Tuza.LinkedGiant

/-! # Uniqueness of the enabled regular neighbor in the two-linked case -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h in
theorem Paired.opposite_unique (P : C.Paired d l) (A : C.Calls a d) (B : C.Calls p l)
    (he : C.OrdinarySpoke e) (hf : C.OrdinarySpoke f)
    (he' : e ∉ supplement G F) (hf' : f ∉ supplement G F)
    (E : Tuza.Opposed (F \ C.B) d e) (H : Tuza.Opposed (F \ C.B) d f) : e = f := by
  obtain ⟨i,hi,hei,_⟩ := id he
  have hdi : d ∈ support i := by
    obtain ⟨j,hj,hdj,hej,_⟩ := E
    obtain rfl := (h.feasible.mono sdiff_subset).owner hj (mem_filter.mp hi).1 hej hei
    exact hdj
  have hd : C.OrdinarySpoke d := ⟨_,hi,hdi,C.calls_free h.feasible A⟩
  have hl : C.OrdinarySpoke l :=
    ⟨_,hi,P.at_ordinary h.feasible hi hdi,C.calls_free h.feasible B⟩
  have hds := A.in_supplement h.feasible hd
  have hls := B.in_supplement h.feasible hl
  have hdl : d ≠ l := by
    rintro rfl
    induction d using Sym2.ind with | h x y => exact P.ends x (by simp) (by simp)
  have hd' : d ∈ C.conflictSet d := mem_conflictSet.mpr (.inl rfl)
  have hl' : l ∈ C.conflictSet d := mem_conflictSet.mpr
    (.inr ⟨hl.off_ordinary_core,((P.clashes h.feasible).spoke h.feasible hl).ordinary⟩)
  have hcc := hd.conflict_card h.feasible
  have hle : (((C.conflictSet d).erase d).erase l).card ≤ 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hdl.symm,hl'⟩),card_erase_of_mem hd']
    omega
  exact card_le_one.mp hle _ (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hls he').symm,
    mem_erase.mpr ⟨(ne_of_mem_of_not_mem hds he').symm,
      mem_conflictSet.mpr (.inr ⟨he.off_ordinary_core,E⟩)⟩⟩) _
    (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hls hf').symm,mem_erase.mpr
      ⟨(ne_of_mem_of_not_mem hds hf').symm,mem_conflictSet.mpr
        (.inr ⟨hf.off_ordinary_core,H⟩)⟩⟩)

include h hinj in
theorem DoubleLinked.regular_unique (D : C.DoubleLinked S f e)
    {T' R' : Finset (Sym2 V)} {g' t' : Sym2 V}
    (W : C.CommonContact S T f g t) (W' : C.CommonContact S T' f g' t')
    (ht : t ∉ extended G F) (ht' : t' ∉ extended G F)
    (L : C.Regular T m R) (L' : C.Regular T' n R')
    (hs : Disjoint R (supplement G F)) (hs' : Disjoint R' (supplement G F)) :
    T = T' ∧ g = g' ∧ t = t' := by
  have ident {a d p l r k q} (A : C.LinkedBase S f e a d p l r) (P : C.Paired d q)
      (hk : C.Calls k q) :
      ∃ z ∈ R.erase m, z ∈ R'.erase n ∧ Tuza.Opposed (F \ C.B) d z := by
    obtain ⟨x,hx,hx'⟩ := W.base_opposite h ht L hs D.second D.diff A.side.call A.outer
      A.side.triangle (A.join_ne h (W.join ht)).symm
    obtain ⟨y,hy,hy'⟩ := W'.base_opposite h ht' L' hs' D.second D.diff A.side.call A.outer
      A.side.triangle (A.join_ne h (W'.join ht')).symm
    have heq := P.opposite_unique h A.side.call hk (L.spoke hx) (L'.spoke hy)
      (disjoint_left.mp hs (mem_erase.mp hx).2) (disjoint_left.mp hs' (mem_erase.mp hy).2)
      hx' hy'
    exact ⟨_,hx,heq.symm ▸ hy,hx'⟩
  obtain ⟨a,d,p,l,r,a',d',p',l',r',A,A',hne⟩ := D.rows
  obtain ⟨x,hx,hx',hxO⟩ := ident A
    (A'.separate_targets h hinj A.side A.outer hne.symm W.first).1.symm A'.main.call
  obtain ⟨y,hy,hy',hyO⟩ := ident A'
    (A.separate_targets h hinj A'.side A'.outer hne W.first).1.symm A.main.call
  have hxy : x ≠ y := fun he => (L.spoke hx).opposed_meet h.feasible hxO (he.symm ▸ hyO)
    (A.side.apart h hinj A'.side A.outer A'.outer hne)
  have h₁ := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [L.count,card_pair hxy])
  have h₂ := eq_of_subset_of_card_le (insert_subset hx' (singleton_subset_iff.mpr hy'))
    (by rw [L'.count,card_pair hxy])
  have hm : {m,x,y} ∈ triangles G := by rw [h₁,insert_erase L.chosen]; exact L.triangle
  have hn : {n,x,y} ∈ triangles G := by rw [h₂,insert_erase L'.chosen]; exact L'.triangle
  rw [insert_comm] at hm hn
  obtain rfl := partner_of_same_red hm hn
  obtain rfl := singleton_injective (h.feasible.owner L.single L'.single
    (by simpa using L.unused : m ∈ _) (by simpa using L'.unused))
  exact ⟨rfl,(W.swap.unique h L W'.swap).1,(W.swap.unique h L W'.swap).2.2⟩

end Tuza.ColorPlan
