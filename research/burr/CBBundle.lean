import CABundle
/- Burr • P02.1.4 L13.5 • CB • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CBParents
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b : ℕ}
set_option maxHeartbeats 2600000

/- Every vertex of S off Q avoids the given spine. This transfers
both the internal parents and their available successors. -/
include ori in
theorem twoInternal (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (big : ∀ i, c+b+2 ≤ (inc A univ (p i)).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (S Q : Finset V)
    (off : ∀ z∈S, z∉Q → z∉univ.image p)
    (y z : V) (hy : y∈Free A S Q b (p (a u))) (hz : z∈Free A S Q b (p (a v)))
    (diff : y≠z) : Placed A a w := by
  let g (j : Fin 2) := if j=u then y else z
  have either (j : Fin 2) : j=u ∨ j=v := by omega
  have gu : g u=y := if_pos rfl
  have gv : g v=z := if_neg (Ne.symm ne)
  have gi : Function.Injective g := by
    intro i j h
    rcases either i with rfl|rfl <;> rcases either j with rfl|rfl
    · rfl
    · rw [gu,gv] at h;exact (diff h).elim
    · rw [gu,gv] at h;exact (diff h.symm).elim
    rfl
  have free (j) : g j ∈ Free A S Q b (p (a j)) := by
    rcases either j with rfl|rfl
    · rw [gu];exact hy
    rw [gv];exact hz
  apply buildMixed A ori p pi path big a w onto g gi
  · intro j
    obtain ⟨mem,fresh⟩ := mem_sdiff.mp (mem_filter.mp (free j)).1
    obtain ⟨inS,edge⟩ := mem_filter.mp mem
    exact ⟨edge,off _ inS fresh⟩
  intro j
  apply (mem_filter.mp (free j)).2.trans
  apply card_le_card
  intro t ht
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp ht
  obtain ⟨inS,edge⟩ := mem_filter.mp mem
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,off t inS fresh⟩
#print axioms twoInternal

/- A first parent outside S leaves all internal successors available.
The shorter list may lose one successor in the last position, so this
branch requires two distinct candidates. -/
include ori in
theorem withExternal (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (big : ∀ i, c+b+2 ≤ (inc A univ (p i)).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v)
    (S : Finset V) (g : V → V) (x : V) (l : ℕ)
    (off : ∀ z∈S, z∉Segment g l x → z∉univ.image p)
    (f : V) (fs : f∉S) (fp : f∉univ.image p)
    (fa : A f (p (a u))) (hf : b≤(out A univ f \ univ.image p).card)
    (ok : (Free A S (Segment g l x) b (p (a v))).Nonempty ∨
      2 ≤ (Eligible A S (Segment g l x) (Segment g (l-1) x) b (p (a v))).card) :
    Placed A a w := by
  have sep (z) (zs : z∈S) : f≠z := by rintro rfl;exact fs zs
  have give (y) (z) (hz : z∈out A S y \ Segment g l x) :
      z∈out A univ y \ insert f (univ.image p) := by
    obtain ⟨mem,fresh⟩ := mem_sdiff.mp hz
    obtain ⟨inS,edge⟩ := mem_filter.mp mem
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,
      fun h => off z inS fresh ((mem_insert.mp h).resolve_left (sep z inS).symm)⟩
  rcases ok with ⟨y,hy⟩|two
  · obtain ⟨mem,cap⟩ := mem_filter.mp hy
    obtain ⟨inside,fresh⟩ := mem_sdiff.mp mem
    obtain ⟨ys,edge⟩ := mem_filter.mp inside
    apply twoInternal A ori p pi path big a w onto u v ne univ (univ.image p)
      (fun _ _ h => h) f y _ _ (sep y ys)
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fa⟩,fp⟩,hf⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,off y ys fresh⟩,?_⟩
    apply cap.trans
    apply card_le_card
    intro z hz
    obtain ⟨e,no⟩ := mem_sdiff.mp (give y z hz)
    exact mem_sdiff.mpr ⟨e,fun h => no (mem_insert_of_mem h)⟩
  apply mixedEnd A ori p pi path big a w onto u v ne f _ two fa fp _ hf
  · intro y hy
    apply (oneLoss A S g x y (l:=l) (d:=l-1) (by omega) (mem_filter.mp hy).2).trans
    exact card_le_card (fun z hz => give y z hz)
  intro y hy
  obtain ⟨mem,fresh⟩ := mem_sdiff.mp (mem_filter.mp hy).1
  obtain ⟨ys,edge⟩ := mem_filter.mp mem
  exact ⟨edge,off y ys fresh,sep y ys⟩
#print axioms withExternal
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CBChain
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
def Prefix (Z F U : Finset V) (x : V) (p : Fin n → V) :=
  Function.Injective p ∧ (∀ i,p i∈Z \ F ∧ p i∉U) ∧
    (∀ i j,i.val+1=j.val → A (p i) (p j)) ∧ ∀ i,i.val+1=n → A (p i) x

def Offer (U : Finset V) (x : V) (p : Fin n → V) (i b c : ℕ) :=
  i≤n ∧ ∃ y, y∉U ∧ y∉univ.image p ∧
    A y (if h : i<n then p ⟨i,h⟩ else x) ∧ b+(c-n) ≤ (out A univ y \ univ.image p).card

theorem chain (Z F U S : Finset V) (us : S ⊆ Z \ F) (su : S⊆U)
    (x : V) (xs : x∈S) (p : Fin n → V) (entry : Prefix A Z F U x p)
    (hc : n<c) (space : c-n≤m)
    (g : V → V) (move : ∀ v∈S,g v∈S ∧ A v (g v))
    (simple : ∀ v∈S, ∀ i j : ℕ,i<m → j<m → g^[i] v=g^[j] v → i=j)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card) :
    ∃ f : Fin c → V, Function.Injective f ∧
      (∀ i j,i.val+1=j.val → A (f i) (f j)) ∧
      (∀ i, c+b+2 ≤ (inc A univ (f i)).card) ∧
      (∀ z∈S,z∉Segment g (c-n) x → z∉univ.image f) ∧
      (∀ i : Fin c,n ≤ i.val → f i=g^[i.val-n] x) ∧
      ∀ i : Fin c,Offer A U x p i.val b c →
        ∃ y,y∉S ∧ y∉univ.image f ∧ A y (f i) ∧ b≤(out A univ y \ univ.image f).card := by
  obtain ⟨pi,ps,pe,link⟩ := entry
  let q (i : Fin (c-n)) := g^[i.val] x
  have qi : Function.Injective q := fun i j h =>
    Fin.ext (simple x xs i.val j.val (by omega) (by omega) h)
  have qs (i) : q i∈S := iterateIn S g (fun u hu => (move u hu).1) x xs _
  have qe (i j : Fin (c-n)) (e : i.val+1=j.val) : A (q i) (q j) := by
    unfold q
    rw [← e,Function.iterate_succ_apply']
    exact (move _ (qs i)).2
  have beg : q ⟨0,by omega⟩ = x := rfl
  let f (i : Fin c) := if h : i.val < n then p ⟨i.val,h⟩ else q ⟨i.val-n,by omega⟩
  have left (i : Fin c) (h : i.val < n) : f i = p ⟨i.val,h⟩ := dif_pos h
  have right (i : Fin c) (h : ¬i.val < n) : f i = q ⟨i.val-n,by omega⟩ := dif_neg h
  have part (i : Fin c) : f i ∈ S ↔ n ≤ i.val := by
    by_cases h : i.val < n
    · rw [left i h];exact iff_of_false (fun h => (ps _).2 (su h)) (by omega)
    rw [right i h];exact iff_of_true (qs _) (by omega)
  have mem (i) : f i ∈ Z \ F := by
    by_cases h : i.val < n
    · rw [left i h];exact (ps _).1
    exact us ((part i).mpr (by omega))
  have fi : Function.Injective f := by
    intro i j e
    have same : n ≤ i.val ↔ n ≤ j.val := by rw [← part,← part,e]
    by_cases h : i.val < n
    · rw [left i h,left j (by omega)] at e
      exact Fin.ext (congrArg (@Fin.val n) (pi e))
    rw [right i h,right j (by omega)] at e
    have eq : i.val-n=j.val-n := congrArg Fin.val (qi e)
    exact Fin.ext (by omega)
  have atx (i : Fin c) (h : i.val=n) : f i=x := by
    rw [right _ (by omega),← beg];congr 1;exact Fin.ext (by dsimp;omega)
  have path (i j : Fin c) (e : i.val+1=j.val) : A (f i) (f j) := by
    by_cases h : j.val<n
    · rw [left i (by omega),left j h];exact pe _ _ e
    by_cases eq : j.val=n
    · rw [left i (by omega),atx j eq];apply link;dsimp;omega
    rw [right i (by omega),right j h];apply qe;dsimp;omega

  let Q := Segment g (c-n) x
  have offS (v : V) (vs : v∈S) (fresh : v∉Q) : v∉univ.image f := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have := (part i).mp (e.symm ▸ vs)
    rw [right i (by omega)] at e
    exact fresh (mem_image.mpr ⟨i.val-n,mem_range.mpr (by omega),e⟩)
  refine ⟨f,fi,path,fun i => high _ (mem i),offS,fun i h => right i (by omega),?_⟩
  intro i offer
  obtain ⟨le,y,yu,yp,ya,room⟩ := offer
  have ys : y∉S := fun h => yu (su h)
  refine ⟨y,ys,?_,?_,?_⟩
  · intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    by_cases hj : j.val<n
    · rw [left j hj] at eq
      exact yp (mem_image.mpr ⟨_,mem_univ _,eq⟩)
    exact ys (eq ▸ (part j).mpr (by omega))
  · by_cases hi : i.val<n
    · rw [left i hi];rwa [dif_pos hi] at ya
    rw [atx i (by omega)];rwa [dif_neg hi] at ya
  have sub : out A univ y \ univ.image p ⊆ (out A univ y \ univ.image f) ∪ Q := by
    intro z hz
    obtain ⟨a,off⟩ := mem_sdiff.mp hz
    by_cases hf : z∈univ.image f
    swap
    · exact mem_union_left _ (mem_sdiff.mpr ⟨a,hf⟩)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    by_cases hj : j.val<n
    · rw [left j hj] at off
      exact (off (mem_image_of_mem p (mem_univ _))).elim
    rw [right j hj]
    exact mem_union_right _ (mem_image.mpr ⟨j.val-n,mem_range.mpr (by omega),rfl⟩)
  have := room.trans ((card_le_card sub).trans (card_union_le _ _))
  have qsize : Q.card ≤ c-n := card_image_le.trans (by simp)
  omega
#print axioms chain
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CBBridge
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem bridge (Z F U S : Finset V) (us : S ⊆ Z \ F) (su : S⊆U)
    (x : V) (xs : x∈S) (p : Fin n → V) (entry : Prefix A Z F U x p)
    (hc : n<c) (space : c-n≤m)
    (g : V → V) (move : ∀ v∈S,g v∈S ∧ A v (g v))
    (simple : ∀ v∈S, ∀ i j : ℕ,i<m → j<m → g^[i] v=g^[j] v → i=j)
    (high : ∀ v ∈ Z \ F, c+b+2 ≤ (inc A univ v).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (hv : n ≤ (a v).val)
    (ok : (n ≤ (a u).val ∧
        ∃ y∈Free A S (Segment g (c-n) x) b (g^[(a u).val-n] x),
        ∃ z∈Free A S (Segment g (c-n) x) b (g^[(a v).val-n] x),y≠z) ∨
      (Offer A U x p (a u).val b c ∧
        ((Free A S (Segment g (c-n) x) b (g^[(a v).val-n] x)).Nonempty ∨
        2 ≤ (Eligible A S (Segment g (c-n) x) (Segment g (c-n-1) x) b (g^[(a v).val-n] x)).card))) :
    Placed A a w := by
  obtain ⟨f,fi,path,big,off,right,offer⟩ := chain A Z F U S us su x xs p entry hc space g move simple high
  rcases ok with ⟨hu,y,hy,z,hz,diff⟩|⟨ho,ready⟩
  · rw [← right _ hu] at hy
    rw [← right _ hv] at hz
    exact twoInternal A ori f fi path big a w onto u v ne S _ off y z hy hz diff
  obtain ⟨y,ys,yp,ya,hf⟩ := offer _ ho
  rw [← right _ hv] at ready
  exact withExternal A ori f fi path big a w onto u v ne S g x _ off y ys yp ya hf ready
#print axioms bridge
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
