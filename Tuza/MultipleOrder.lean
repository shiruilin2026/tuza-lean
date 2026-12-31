import Tuza.MultipleContract

/-! # Ordering protection at all basic regular neighbors for the actual enabled cost -/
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
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


def regularHeads (i : Fin (singleCount F)) (f : Sym2 V) (b : Bool) (T : Edges V) :=
  b = true ∧ T ∈ C.basicTriangles f ∧ X.ToRegular i T

def regularBasic (S : Edges V) (f : Sym2 V) : Finset X.sites :=
  univ.filter fun z => ∃ e r, C.CommonContact S (X.single z) f e r ∧ r ∉ extended G F

def regularPrice (S : Edges V) (f : Sym2 V) : ℝ :=
  4 * ∑ z ∈ X.regularBasic S f, P.p z

theorem regular_price_le (S : Edges V) (f : Sym2 V) :
    X.regularPrice P S f ≤ 4 * (X.enabledBasic P S f).card := by
  unfold regularPrice
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hs : X.enabledBasic P S f ⊆ X.regularBasic S f :=
    fun _ ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.2⟩
  have he : ∑ z ∈ X.enabledBasic P S f, P.p z = ∑ z ∈ X.regularBasic S f, P.p z := by
    refine sum_subset hs ?_
    intro z hz hn
    have hl : ¬0 < P.p z := fun hp => hn (mem_filter.mpr ⟨mem_univ _,hp,(mem_filter.mp hz).2⟩)
    exact le_antisymm (le_of_not_gt hl) (P.p_bounds z).1
  rw [←he]
  simpa using (sum_le_sum (s := X.enabledBasic P S f) (fun z _ => (P.p_bounds z).2))

include h in
theorem regular_target_basic (hf : f ∈ X.entry i) (ht : T ∈ C.basicTriangles f)
    {z : X.sites} (B : X.Target i T z e g r) :
    g = f ∧ z ∈ X.regularBasic (X.entry i) f := by
  obtain ⟨_,p,_,t,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  have ht' : t ∈ ({e,g,r} : Edges V) := by rw [←B.2]; simp
  rw [mem_insert,mem_insert,mem_singleton] at ht'
  have htr : t = r := (ht'.resolve_left (ne_of_mem_of_not_mem
      (mem_union_left _ (IsFeasible.single_sub B.1.first B.1.left)) ho).symm).resolve_left
      (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub B.1.second B.1.right)) ho).symm
  subst t
  have hv := (X.join_right h (B.1.join ho) hf (by rw [←B.2]; simp)).symm
  exact ⟨hv,mem_filter.mpr ⟨mem_univ _,_,_,hv ▸ B.1.swap,ho⟩⟩

include h hinj in
theorem regular_set (hf : f ∈ X.entry i) :
    X.PartialBill K P D L i (X.regularHeads i f) (X.regularPrice P (X.entry i) f) := by
  let E := X.regularBasic (X.entry i) f
  let Q := X.headOrders (X.entry i) f E h.feasible
  have he (z) (hz : z ∈ E) : ∃ g r, C.CommonContact (X.entry i) (X.single z) f g r := by
    obtain ⟨g,r,B,_⟩ := (mem_filter.mp hz).2
    exact ⟨_,_,B⟩
  refine ⟨Q,fun _ _ _ _ => ∅,?_,?_⟩
  · have hh : X.totalOrders P Q = X.regularPrice P (X.entry i) f :=
      X.headOrders_total h hinj P (X.entry i) f E h.feasible he
    simp [hh,Tuza.Requests.bill,Tuza.Requests.price]
  rintro w b σ c s T e k I hd hu ha ⟨rfl,ht,hr⟩
  refine ⟨?_,fun hn => (hn hr).elim⟩
  intro z g a r B w
  obtain ⟨rfl,hz⟩ := X.regular_target_basic h hf ht B
  have hv : z ∈ E ∧ ∃ t, C.CommonContact (X.entry i) (X.single z) a g t :=
    ⟨hz,r,B.1.swap⟩
  unfold Q headOrders
  rw [dite_eq_left hv]
  exact mem_union_right _ (mem_singleton_self _)

end RegularIndex
end
end Tuza.ColorPlan
