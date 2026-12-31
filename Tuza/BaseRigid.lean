import Tuza.TwoBook
import Tuza.RigidGeometry
import Tuza.RigidBlocked

/-! # Rigidity of the books of an ordinary choice (Lemma 4.2) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {x y z r d α β p q m n : V}
    {b i j : PageGroup (Sym2 V)} {e : Sym2 V}
variable (C : ColorPlan G F) {P U : Finset (Sym2 V)} {w t l l' : Sym2 V}

/-- An ordinary choice on xy with tip d, with the two spoke books recorded. -/
structure OrdinaryChoice (C : ColorPlan G F) (x y d : V) (i j : PageGroup (Sym2 V)) : Prop where
  triangle : tri x y d ∈ triangles G
  left : i ∈ books (F \ C.B)
  right : j ∈ books (F \ C.B)
  diff : i ≠ j
  first : s(x,d) ∈ support i
  second : s(y,d) ∈ support j
  first_spoke : s(x,d) ∉ core (F \ C.B)
  second_spoke : s(y,d) ∉ core (F \ C.B)

/-- The choice determines the source book, its base, the location of
the source tip d and the target, including the target base endpoint. -/
theorem base_rigid (h : IsOptimal (triangles G) F) (hs : {tri x y z} ∈ F)
    (R : C.OrdinaryChoice x y d i j)
    (hx : s(β,α) = s(x,z)) (ht : tri β α r ∈ triangles G)
    (hb : b ∈ C.release) (hf : s(β,r) ∈ fixedEdges b) (he : e ∈ closings G b)
    (hr : C.Red s(α,r)) (htr : C.Tag s(α,r) l)
    (hp : {P} ∈ F) (hpne : P ≠ tri x y z)
    (hu : U ∈ triangles G) (hU : U = {s(y,z),w,t}) (hw : w ∈ P)
    (htt : C.Tag t l') (hl : l ≠ l') :
    b = i ∧ β = x ∧ d ∈ e ∧ e ∈ support j ∧ ∃ l, s(d,l) ∈ fixedEdges j := by
  have hT : tri β α r = {s(x,z),s(β,r),s(α,r)} := by rw [book_sides,hx]
  have hcall : C.Calls s(β,r) e := ⟨b,hb,hf,he⟩
  have hxi := support_subset_occupied (mem_filter.mp R.left).1 R.first
  have hyj := support_subset_occupied (mem_filter.mp R.right).1 R.second
  have ht₀ : {s(x,z),s(β,r),s(α,r)} ∈ triangles G := hT ▸ ht
  have hsep (b) (hb : b ∈ C.B) (u) (hu' : u ∈ ({e} : Finset _))
      (huz : u ∈ C.zone b) : s(α,r) ∉ C.zone b ∧ t ∉ C.zone b := by
    obtain rfl := mem_singleton.mp hu'
    exact ⟨hcall.block_misses h hs (tip_edge _ _ _) hr ht₀ hb huz ht₀ (tip_edge _ _ _) (by simp) (by simp),
      hcall.block_misses h hs (tip_edge _ _ _) hr ht₀ hb huz hu (show s(y,z) ∈ tri x y z by simp [tri]) (by simp [hU]) (by simp [hU])⟩
  obtain ⟨H,ho,hsub,hr',ht',hc,_⟩ := C.expose_two_classes h
    (C.red_out h.feasible hr) (C.tag_out h.feasible htt) htr htt hl
    (X := {e}) (by simp) (by simpa using C.calls_free h.feasible hcall) hsep
  have hen := hc e (by simp)
  have hxn : s(x,d) ∉ core H := by
    intro hm
    obtain ⟨k,hk,hf⟩ := mem_biUnion.mp hm
    have hi := (mem_filter.mp R.left).1
    obtain rfl := ho.feasible.owner (hsub hi) hk R.first (fixed_subset _ hf)
    exact R.first_spoke (mem_biUnion.mpr ⟨_,hi,hf⟩)
  have hLift {k} (hk : k ∈ books (F \ C.B)) : k ∈ books H :=
    mem_filter.mpr ⟨hsub (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  have hyn : s(y,d) ∉ core H := by
    intro hm
    obtain ⟨k,hk,hf⟩ := mem_biUnion.mp hm
    have hj := (mem_filter.mp R.right).1
    obtain rfl := ho.feasible.owner (hsub hj) hk R.second (fixed_subset _ hf)
    exact R.second_spoke (mem_biUnion.mpr ⟨_,hj,hf⟩)
  have hs' := hsub (C.single_ordinary hs)
  have hp' := hsub (C.single_ordinary hp)
  have hb' := hLift (C.ordinary hb)
  have hrz := (C.tag_separation h.feasible htr htt hl).1
  obtain ⟨htu,htr',hur,heT,heU,heR⟩ :=
    ho.rigid_setup hs' hp' hpne R.triangle hxn hyn (occupied_mono hsub hxi)
      (occupied_mono hsub hyj) ht hu hT hU hw hr' ht' hrz hb' hf he
  have hav := ho.rigid_blocked hs' hp' hpne.symm hb' hf he ht hu R.triangle htu htr' hur
    hT hU (book_sides _ _ _) (tip_edge _ _ _) (by simp [tri]) (by simp [tri])
    hw hr' ht' heT heU heR (hLift R.left) (hLift R.right) R.diff R.first R.second
  exact ho.rigid_geometry hs' hx ht hr' hb' hf he R.triangle hen hxn hyn
    (hLift R.left) (hLift R.right) R.diff R.first R.second hav

end Tuza.ColorPlan
