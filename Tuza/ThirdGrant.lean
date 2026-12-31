import Tuza.ThirdOrders
import Tuza.ThirdSplit
import Tuza.ThirdLists

/-! # Permission at the unique exceptional long contact (Lemma 17.1)

The geometry excludes the higher prices. The two priced recipients
are paid by the regular order or the K payment. A fair allocation and
all independent portions of at least half of heads are available with
explicit complementary actions. The spoke case has a zero surcharge.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t) (W : C.CommonContact S T f n t)
    (ht : t ∉ extended G F) (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)

structure PermissionAt (C : ColorPlan G F) (S T : Finset (Sym2 V)) (f n t d g r : Sym2 V) : Prop where
  geometry : C.SharedRules S T f n t d
  price : cap C g r ≤ 5
  free : spokeCase C g r → cap C g r = 0 ∧ ¬ C.NeedsPaid T n f t
  regular : ∀ (X : C.RegularIndex) (P : X.Plans) (z : X.sites), X.single z = T →
    ∃ Q : X.Orders, X.totalOrders P Q ≤ cap C g r ∧ ∀ w, f ∈ (Q w z n).active true
  book : ∀ (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit) e k p q j,
    C.KMember T n e k p q j →
    ∃ (Y : PageDraw V → C.MarkBuy) (Q : PageDraw V → X.Orders),
      (𝔼 π, ((markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π))) ≤ 86 + cap C g r ∧
      ∀ π σ c k', C.Incidence T {f,n,t} n k' → ¬K.secured true σ c {f,n,t} →
        ¬ Disjoint {f,n,t} (Y π true σ c)
  priority : (𝔼 π, bit (before S T π)) = 1/2 ∧ (𝔼 π, bit (before T S π)) = 1/2 ∧
    ∀ π, before S T π ↔ ¬before T S π
  portions : ∀ v : ℕ, 36 ≤ v → ∀ hv' : v ≤ 72,
    (1/2 ≤ 𝔼 u, bit (part f n t v hv' u)) ∧
    ∃ B : Purchase (Finset (Sym2 V)) V, Tuza.Requests.bill B = (v : ℚ)/4 ∧
      ∀ u c, part f n t v hv' u → act f n c → n ∈ B true u c

include h hi A H J

theorem shared_R (W : C.CommonContact S T f n t) (ht : t ∉ extended G F) :
    PermissionAt C S T f n t d g r where
  geometry := (A.permissions h hi H J W ht).1
  price := cap_bound
  free hs := ⟨by simp [cap,hs], A.free_spoke h hi H J W ht hs⟩
  regular X P z := A.regular_order h hi H J W ht X P z
  book X P K _ _ _ _ _ := A.short_order h hi H J W ht X P K
  priority := paired W
  portions := portions W

theorem retained_grant (hu : R ∈ C.basicTriangles f) (hd : ¬C.Dispensable S R) :
    ∃ T n, R = {f,n,t} ∧ PermissionAt C S T f n t d g r := by
  obtain ⟨T,n,q,D,hq,rfl⟩ := A.common_long h H hu
  obtain rfl := (A.shared_basic h hi H J D hq).1.resolve_right hd
  exact ⟨T,n,rfl,A.shared_R h hi H J D hq⟩

end ThirdGrowth
end
end Tuza.ColorPlan
