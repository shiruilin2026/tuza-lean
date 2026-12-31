import Tuza.Prepared

/-! # The six-cycle and four-demand path as packings -/
namespace Tuza
open Finset Sym2

theorem Prepared.path {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H D : GroupFamily (Sym2 V)} {a b c x y : V}
    {u0 u1 u2 u3 : V} (hn : [a,b,c,x,y].Nodup)
    (h0 : AtDemand G H D b x u0) (ht0 : u0 ∉ ({a,b,c,x,y} : Finset V))
    (h1 : AtDemand G H D a x u1) (ht1 : u1 ∉ ({a,b,c,x,y} : Finset V))
    (h2 : AtDemand G H D a y u2) (ht2 : u2 ∉ ({a,b,c,x,y} : Finset V))
    (h3 : AtDemand G H D c y u3) (ht3 : u3 ∉ ({a,b,c,x,y} : Finset V))
    (hn01 : u0 ≠ u1) (hn12 : u1 ≠ u2) (hn23 : u2 ≠ u3) :
    ∃ Q, Prepared G H D {tri a b c} Q 4 := by
  simp at hn
  have ma : a ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y} : Finset V) := by simp
  have hin0 := on_triangle ma mb mc
  have hq : Prepared G H D {tri a b c} ∅ 0 := .empty
  have hp0 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri b x u0) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht0 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h0 hp0 (by
    simp)
  have hp1 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri a x u1) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht1 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h1 hp1 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact outside_separate ma mx mb mx ht1 ht0
      (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn01.symm))
  have hp2 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri a y u2) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht2 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h2 hp2 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨?_,?_⟩
    · exact outside_separate ma my ma mx ht2 ht1
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn12.symm)
    · exact outside_separate ma my mb mx ht2 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)))
  have hp3 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri c y u3) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht3 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h3 hp3 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨?_,?_,?_⟩
    · exact outside_separate mc my ma my ht3 ht2
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn23.symm)
    · exact outside_separate mc my ma mx ht3 ht1
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate mc my mb mx ht3 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)))
  exact ⟨_,hq⟩

theorem Prepared.cycle {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H D : GroupFamily (Sym2 V)} {a b c x y z : V}
    {u0 u1 u2 u3 u4 u5 : V} (hn : [a,b,c,x,y,z].Nodup)
    (h0 : AtDemand G H D a x u0) (ht0 : u0 ∉ ({a,b,c,x,y,z} : Finset V))
    (h1 : AtDemand G H D b x u1) (ht1 : u1 ∉ ({a,b,c,x,y,z} : Finset V))
    (h2 : AtDemand G H D b z u2) (ht2 : u2 ∉ ({a,b,c,x,y,z} : Finset V))
    (h3 : AtDemand G H D c z u3) (ht3 : u3 ∉ ({a,b,c,x,y,z} : Finset V))
    (h4 : AtDemand G H D c y u4) (ht4 : u4 ∉ ({a,b,c,x,y,z} : Finset V))
    (h5 : AtDemand G H D a y u5) (ht5 : u5 ∉ ({a,b,c,x,y,z} : Finset V))
    (hn01 : u0 ≠ u1) (hn05 : u0 ≠ u5) (hn12 : u1 ≠ u2) (hn23 : u2 ≠ u3) (hn34 : u3 ≠ u4) (hn45 : u4 ≠ u5) :
    ∃ Q, Prepared G H D {tri a b c} Q 6 := by
  simp at hn
  have ma : a ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mz : z ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have hin0 := on_triangle ma mb mc
  have hq : Prepared G H D {tri a b c} ∅ 0 := .empty
  have hp0 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri a x u0) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht0 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h0 hp0 (by
    simp)
  have hp1 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri b x u1) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht1 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h1 hp1 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact outside_separate mb mx ma mx ht1 ht0
      (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn01.symm))
  have hp2 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri b z u2) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht2 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h2 hp2 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨?_,?_⟩
    · exact outside_separate mb mz mb mx ht2 ht1
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn12.symm)
    · exact outside_separate mb mz ma mx ht2 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)))
  have hp3 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri c z u3) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht3 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h3 hp3 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨?_,?_,?_⟩
    · exact outside_separate mc mz mb mz ht3 ht2
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn23.symm)
    · exact outside_separate mc mz mb mx ht3 ht1
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate mc mz ma mx ht3 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)))
  have hp4 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri c y u4) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht4 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h4 hp4 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨?_,?_,?_,?_⟩
    · exact outside_separate mc my mc mz ht4 ht3
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn34.symm)
    · exact outside_separate mc my mb mz ht4 ht2
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate mc my mb mx ht4 ht1
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate mc my ma mx ht4 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)))
  have hp5 : ∀ T ∈ ({tri a b c} : Finset _), Disjoint (tri a y u5) T := by
    simp only [mem_singleton,forall_eq]
    exact outside_clear ht5 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h5 hp5 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact outside_separate ma my mc my ht5 ht4
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn45.symm)
    · exact outside_separate ma my mc mz ht5 ht3
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate ma my mb mz ht5 ht2
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate ma my mb mx ht5 ht1
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate ma my ma mx ht5 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn05.symm))
  exact ⟨_,hq⟩

end Tuza
