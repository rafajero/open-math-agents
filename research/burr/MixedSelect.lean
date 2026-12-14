import MixedPaint
/- Select a mixed centre, with one side of large degree and an expandable
   set of parents on the other side. -/
namespace BurrP1.Twin.Thirteen
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {r s d m R S : ℕ}

def Weak (X : Finset V) (R : ℕ) := X.filter fun x => (inc A X x).card < R

def Thin (d s : ℕ) (G : Finset V) (x : V) := (inc A univ x \ G).card ≤ d ∧ (inc A univ x).card < d+s

def Expand (d s : ℕ) (G : Finset V) :=
  ∀ U ⊆ G, U.Nonempty → U.card ≤ s → ∃ x ∈ U, d < (inc A univ x \ U).card

include ori in
theorem pool (d s : ℕ) (H : Finset V) :
    ∃ F, Expand A d s F ∧ Disjoint F H ∧ ∀ x ∉ H, x ∉ F → Thin A d s F x := by
  let pools := univ.filter (fun F => Expand A d s F ∧ Disjoint F H)
  have em : (∅ : Finset V) ∈ pools := by
    refine mem_filter.mpr ⟨mem_univ _,?_,by simp⟩
    rintro S sub ⟨i,hi⟩ _
    exact (notMem_empty _ (sub hi)).elim
  obtain ⟨F,hF,best⟩ := pools.exists_max_image Finset.card ⟨_,em⟩
  obtain ⟨rich,dis⟩ := (mem_filter.mp hF).2
  refine ⟨F,rich,dis,?_⟩
  intro x xh hx
  have ins : Disjoint (insert x F) H := by
    apply Finset.disjoint_left.mpr
    intro v hv y
    rcases mem_insert.mp hv with rfl|h
    · exact xh y
    exact disjoint_left.mp dis h y
  have fail : ¬Expand A d s (insert x F) := fun yes =>
    (card_lt_card (ssubset_insert hx)).not_ge (best _ (mem_filter.mpr ⟨mem_univ _,yes,ins⟩))
  unfold Expand at fail
  push Not at fail
  obtain ⟨S,sub,ne,sz,low⟩ := fail
  have xs : x ∈ S := by
    by_contra no
    obtain ⟨y,hy,e⟩ := rich S (fun z hz => (mem_insert.mp (sub hz)).resolve_left
      (fun eq => no (eq ▸ hz))) ne sz
    exact e.not_ge (low y hy)
  have ex (y) (hy : y ∈ inc A univ x) : y ≠ x := by
    rintro rfl
    exact ori _ _ (mem_filter.mp hy).2 (mem_filter.mp hy).2
  have lim := low x xs
  constructor
  · apply le_trans _ lim
    apply card_le_card
    intro y hy
    obtain ⟨yy,yf⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨yy,fun ys => yf ((mem_insert.mp (sub ys)).resolve_left (ex y yy))⟩
  have inside : inc A univ x ∩ S ⊆ S.erase x := fun y hy =>
    mem_erase.mpr ⟨ex _ (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩
  have := card_le_card inside
  have := card_erase_add_one xs
  have := card_sdiff_add_card_inter (inc A univ x) S
  omega


def Near (G : Finset V) (x : V) := inc A G x ∪ out A G x
def Local (G : Finset V) (x : V) := inc A univ x \ G

omit [Fintype V] in
theorem close {G : Finset V} {x y : V} (hy : y ∈ G) (e : (fromRel A).Adj x y) : y ∈ Near A G x := by
  rcases ((fromRel_adj _ _ _).mp e).2 with g|g
  · exact mem_union_right _ (mem_filter.mpr ⟨hy,g⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hy,g⟩)

theorem account {H G : Finset V} {x : V} (t : Thin A d s G x)
    (room : d+s+R ≤ m+1)
    (low : (out A G x).card < s)
    (f : V → Fin (2*m+1)) (small : (H.image f).card ≤ dim R) (hr : 0 < R) :
    2*(Local A G x).card + (Near A G x).card + (H.image f).card ≤ 2*m := by
  obtain ⟨p,q⟩ := t
  have e : inc A G x = inc A univ x ∩ G := by ext v;simp [inc,and_comm]
  have c := card_union_le (inc A G x) (out A G x)
  have b := card_sdiff_add_card_inter (inc A univ x) G
  unfold Near Local
  rw [e] at c ⊢
  unfold dim at small
  omega

omit [Fintype V] in
theorem inner {M N : Finset V} (dis : Disjoint M N)
    (lowM : ∀ x ∈ M, (inc A M x).card < r)
    (lowN : ∀ x ∈ N, (out A N x).card < s) :
    ∃ g : V → Fin (dim (r+s+1)), Proper A (M ∪ N) g := by
  by_cases hr : 0 < r+s
  case neg =>
    refine ⟨fun _ => ⟨0,by unfold dim;omega⟩,?_⟩
    intro x h
    rcases mem_union.mp h with t|t
    · have := lowM x t;omega
    have := lowN x t;omega
  obtain ⟨f,hf⟩ := cheap A M lowM
  obtain ⟨g,hg⟩ := cheap (flip A) N (r:=s) lowN
  have hp : Proper A ∅ (fun _ => (⟨0,by unfold dim;omega⟩ : Fin (dim 0))) := by
    intro x hx;exact (notMem_empty _ hx).elim
  obtain ⟨w,hw,_⟩ := combine A (a:=r) (b:=s) (c:=0) (m:=r+s)
    (by unfold dim;omega) hf (reverseProper A hg) hp dis
  rw [union_empty] at hw
  unfold dim
  rw [Nat.add_sub_cancel]
  exact ⟨w,hw⟩

#print axioms pool
#print axioms close
#print axioms account
#print axioms inner
end BurrP1.Twin.Thirteen
