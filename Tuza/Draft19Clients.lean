import Tuza.Draft19Grouped
import Tuza.Joint18Partition

/-! ## All D′ requests, including those with an absent or marked addition

The short triangle determines a pair before a base schedule is chosen.
An exterior addition produces a ticket. The other ends pay for a possible
mark on tails and count as collective at their paired request. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}

structure Client (C : ColorPlan G F) (S : Edges V) where
  long : Sym2 V
  short : Sym2 V
  request : Edges V
  contact : Edges V
  outer : Bool
  single : {S} ∈ F
  first : long ∈ S
  second : short ∈ S
  basic : request ∈ C.basicTriangles short
  sole : (C.basicTriangles short).card ≤ 1
  exterior : outer = true → ∃ p, C.PrimeRule S request contact long short p
  plain : outer = false → (C.baseTriangles short).card ≤ 1 ∧
    (∀ b d t, C.SideBase S long short b d t → t ∈ C.marks) ∧
    (∀ T e k, C.Incidence S T e k → e = long ∨ T = request ∨
       ∃ b d t, C.SideBase S long short b d t ∧ T = {short,b,t})

def exteriorClient (h : IsOptimal (triangles G) F) {W : Edges V}
    (A : C.PrimeRule S T W e f r) (hne : f ≠ e) : Client C S :=
  ⟨e,f,T,W,true,A.single,A.long,A.short,A.primary,A.short_length h hne,
    fun _ => ⟨_,A⟩,fun hf => by contradiction⟩

def collectiveClient (h : IsOptimal (triangles G) F)
    (A : C.ThirdGrowth S e f g r) (P : C.Primary f k r)
    (hem : C.fullTriangles g = ∅) (hs : (C.baseTriangles f).card ≤ 1)
    (hm : ¬∃ b d t, C.SideBase S e f b d t ∧ t ∉ extended G F) : Client C S := by
  refine ⟨e,f,{f,k,r},∅,false,A.single,A.first,A.second,P.basic,
    card_le_one.mpr (fun _ ht _ hu => (A.short_basic P ht).trans (A.short_basic P hu).symm),
    fun hf => by contradiction,fun _ => ⟨hs,fun b d t H => H.red.resolve_left
      (fun hh => hm ⟨b,d,t,H,hh⟩),?_⟩⟩
  intro T p q I
  rcases A.location h I.2.2.1 with he|he|he
  · exact .inl he
  · subst p
    by_cases ht : T ∈ C.basicTriangles f
    · exact .inr (.inl (A.short_basic P ht))
    exact .inr (.inr (A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)))
  subst p
  exact (notMem_empty T (hem ▸ I.full)).elim

structure Batch (C : ColorPlan G F) (J : Type*) where
  single : J → Edges V
  unique : Function.Injective single
  row : ∀ j, Client C (single j)

namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}

def request (j : J) := (B.row j).request
def contact (j : J) := (B.row j).contact
def short (j : J) := (B.row j).short
def long (j : J) := (B.row j).long
def exposed := univ.filter fun j => (B.row j).outer = true
def pairs := (univ.image B.request).filter
  fun T => ∃ i j, i ≠ j ∧ B.request i = T ∧ B.request j = T
def singlesLeft := univ.filter fun i => B.request i ∉ B.pairs

omit [Fintype J] in
theorem contains (j : J) : B.short j ∈ B.request j := by
  obtain ⟨_,_,_,_,_,ht⟩ := C.mem_basicTriangles.mp (B.row j).basic
  simp [short,request,ht]

include h
omit [Fintype J] in
theorem short_inj : Function.Injective B.short := by
  intro i j he
  apply B.unique
  exact singleton_injective (h.feasible.owner (B.row i).single (B.row j).single
    (show B.short i ∈ support {B.single i} by simpa [short] using (B.row i).second)
    (by rw [he]; simpa [short] using (B.row j).second))

omit [Fintype J] in
theorem other (hn : i ≠ j) (he : B.request j = B.request i)
    {p q : Sym2 V} (ho : q ∉ extended G F) (ht : B.request i = {B.short i,p,q}) :
    B.short j = p := by
  have hm := B.contains j
  rw [he,ht,mem_insert,mem_insert,mem_singleton] at hm
  exact (hm.resolve_left (fun hh => hn (B.short_inj h hh).symm)).resolve_right
    (fun hh => ho (mem_union_left _ (IsFeasible.single_sub (B.row j).single
      (hh ▸ (show B.short j ∈ B.single j from (B.row j).second)))))

omit [Fintype J] in
theorem two (hn : i ≠ j) (he : B.request j = B.request i)
    (hk : B.request k = B.request i) : k = i ∨ k = j := by
  by_cases hh : k = i
  · exact .inl hh
  obtain ⟨_,_,_,_,ho,ht⟩ := C.mem_basicTriangles.mp (B.row i).basic
  exact .inr (B.short_inj h ((B.other h (Ne.symm hh) hk ho ht).trans
    (B.other h hn he ho ht).symm))

omit [Fintype J] in
theorem face {x y : V} (he : s(x,y) ∈ B.single i) : ∃ z, B.single i = tri x y z := by
  obtain ⟨a,b,c,_,_,_,ht⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ (B.row i).single).subset (mem_singleton_self _))
  rw [ht] at he ⊢
  exact page_form he

structure Ends (B : Batch C J) (T : B.pairs) where
  left : J
  right : J
  ne : left ≠ right
  fst : B.request left = T.val
  snd : B.request right = T.val
  order : right ∈ B.exposed → left ∈ B.exposed
  r : V
  u : V
  w : V
  v : V
  z : V
  pair : C.RequestPair r u w v z
  basic : tri r u w = T.val
  first : B.single left = tri r u v
  second : B.single right = tri r w z
  lshort : B.short left = s(r,u)
  rshort : B.short right = s(r,w)

theorem orient (T : B.pairs) : Nonempty (B.Ends T) := by
  have ordered : ∃ i j, i ≠ j ∧ B.request i = T.val ∧ B.request j = T.val ∧
      (j ∈ B.exposed → i ∈ B.exposed) := by
    obtain ⟨i,j,hn,hi,hj⟩ := (mem_filter.mp T.property).2
    by_cases he : i ∈ B.exposed
    · exact ⟨i,j,hn,hi,hj,fun _ => he⟩
    exact ⟨j,i,hn.symm,hj,hi,fun h => (he h).elim⟩
  obtain ⟨i,j,hn,hi,hj,he⟩ := ordered
  obtain ⟨ht,p,_,q,hq,hf⟩ := C.mem_basicTriangles.mp (B.row i).basic
  have heq : B.request i = {B.short i,p,q} := hf
  obtain rfl := B.other h hn (hj.trans hi.symm) hq heq
  obtain ⟨x,u,w,h₁,h₂,rfl,ht'⟩ := named_contact ht heq
  obtain ⟨v,hv⟩ := B.face h (i := i) (h₁ ▸ (show B.short i ∈ B.single i from (B.row i).second))
  obtain ⟨z,hz⟩ := B.face h (i := j) (h₂ ▸ (show B.short j ∈ B.single j from (B.row j).second))
  have hadj : G.Adj u w := triangle_subset_edges G ht (by rw [hf]; simp : s(u,w) ∈ _)
  have R : C.RequestPair x u w v z := ⟨hv ▸ (B.row i).single,hz ▸ (B.row j).single,
    fun hh => hn (B.unique (hv.trans (hh.trans hz.symm))),hadj,hq⟩
  exact ⟨⟨i,j,hn,hi,hj,he,x,u,w,v,z,R,ht'.symm.trans hi,hv,hz,h₁,h₂⟩⟩

def ends (T : B.pairs) := Classical.choice (B.orient h T)

theorem either_end (T : B.pairs) (he : B.request i = T.val) :
    i = (B.ends h T).left ∨ i = (B.ends h T).right :=
  B.two h (B.ends h T).ne ((B.ends h T).snd.trans (B.ends h T).fst.symm)
    (he.trans (B.ends h T).fst.symm)

end Batch
end
end Tuza.ColorPlan.Draft19
