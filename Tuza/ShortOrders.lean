import Tuza.ShortPages
import Tuza.RegularAverage

/-! # Head requests for actual regular neighbors (§§15–17)

The order at a regular site names the partner edge of the requesting
single. Each receiving site has at most one common contact with it.
The enabling probabilities in the price are the actual marginals. -/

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


namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans)
    (S : Finset (Sym2 V)) (f : Sym2 V) (D : Finset X.sites)
    (hf : IsFeasible (triangles G) F)

def headOrders : X.Orders := fun _ z e =>
  if H : z ∈ D ∧ ∃ r, C.CommonContact S (X.single z) f e r then
    ⟨∅,{f},⟨by simp [Tests],by simp⟩,
      by
        obtain ⟨r,W⟩ := H.2
        exact Requests.of_contacts (S := X.single z) hf fun a ha =>
          (mem_singleton.mp ha).symm ▸ (show ∃ T r, C.CommonContact (X.single z) T e f r from
            ⟨_,_,W.swap⟩)⟩
  else Requests.none C e

include h hinj
theorem request_hit (K : C.BlockKit) {z : X.sites}
    (W : C.CommonContact S (X.single z) f e r) (Q : X.Orders)
    (hq : ∀ w, f ∈ (Q w z e).heads)
    (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) :
    ¬ Disjoint {f,e,r} (X.protectedEdges K Q w true π c σ) := by
  obtain ⟨_,L⟩ := (X.site z).exists_regular h hinj
  have hd : e ∈ X.demands z := mem_erase.mpr ⟨W.swap.demand h.feasible L,W.right⟩
  intro hn
  have hq' := X.not_paid K Q w true π c σ h.feasible hd (disjoint_left.mp hn (by simp))
  have hx : f ∈ (Q w z e).active true := mem_union_right _ (hq w)
  have hc := hq'.2.1.2 f (mem_union_right _ hx)
  exact disjoint_left.mp hn (by simp : f ∈ _) (mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨Cut.mem_prune.mpr ⟨C.single_edge_blue h.feasible W.first W.left,
      triangle_subset_edges G W.triad (by simp)⟩,hc⟩)))

theorem headOrders_hit (K : C.BlockKit) {z : X.sites} (hz : z ∈ D)
    (W : C.CommonContact S (X.single z) f e r)
    (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) :
    ¬ Disjoint {f,e,r} (X.protectedEdges K (X.headOrders S f D hf) w true π c σ) := by
  refine X.request_hit h hinj S f K W _ ?_ w π c σ
  intro _
  rw [headOrders,dite_eq_left ⟨hz,r,W⟩]
  exact mem_singleton_self _

theorem headOrders_fee (z : X.sites) (w : X.sites → Bool)
    (hd : ∀ z ∈ D, ∃ e r, C.CommonContact S (X.single z) f e r) :
    X.fees (X.headOrders S f D hf) z w =
      if z ∈ D then 4 * (if w z then 1 else 0) else 0 := by
  cases hw : w z
  · simp [fees,hw]
  rw [fees,ite_eq_left hw]
  by_cases hz : z ∈ D
  case neg => simp [headOrders,hz,Requests.none,Requests.fee]
  obtain ⟨e,r,W⟩ := hd _ hz
  obtain ⟨_,L⟩ := (X.site z).exists_regular h hinj
  have he : e ∈ X.demands z := mem_erase.mpr ⟨W.swap.demand h.feasible L,W.right⟩
  rw [sum_eq_single_of_mem e he]
  · rw [headOrders,dite_eq_left ⟨hz,r,W⟩]
    norm_num [Requests.fee,hz]
  intro b _ hne
  have hn : ¬ ∃ t, C.CommonContact S (X.single z) f b t := by
    rintro ⟨_,B⟩
    exact hne (B.swap.unique h L W.swap).1
  simp [headOrders,hn,Requests.none,Requests.fee]

def totalOrders (Q : X.Orders) := ∑ z, X.avgIn P Q z

theorem headOrders_total (hd : ∀ z ∈ D, ∃ e r, C.CommonContact S (X.single z) f e r) :
    X.totalOrders P (X.headOrders S f D hf) = 4 * ∑ z ∈ D, P.p z := by
  have hi (z : X.sites) : X.avgIn P (X.headOrders S f D hf) z =
      if z ∈ D then 4 * P.p z else 0 := by
    simp only [avgIn, X.headOrders_fee h hinj S f D hf _ _ hd]
    by_cases hz : z ∈ D
    · simp only [hz,↓reduceIte,Rat.cast_mul,Rat.cast_ofNat,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
      simp_rw [mul_left_comm (P.law _) (4 : ℝ)]
      rw [← mul_sum,P.marginal]
    simp [hz]
  simp_rw [totalOrders,hi]
  rw [← sum_filter,← mul_sum,show univ.filter (fun z : X.sites => z ∈ D) = D by ext z; simp]

end RegularIndex
end
end Tuza.ColorPlan
