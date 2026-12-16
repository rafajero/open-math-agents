import CCBundle
/- Burr • P02.1.4 L13.5 • CD • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CDBase
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} (A : V → V → Prop) [DecidableRel A]

/-- All incoming neighbours from H together contribute at most one
credit, since the auxiliary reserve will have just one colour. -/
def credit (F H : Finset V) (x : V) :=
  (inc A F x).card + if (inc A H x).Nonempty then 1 else 0

/-- The vertices available for the paths into the auxiliary reserve. -/
def Rich [DecidableEq V] (Z F H : Finset V) :=
  (Z \ F).filter fun x => 2 ≤ credit A F H x

end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CDCollective
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {D s i n : ℕ}
set_option maxHeartbeats 2400000

/-- The incoming witness does not include its endpoint x. -/
def RichPath (Z F H : Finset V) (s : ℕ) (x : V) :=
  ∃ p : Fin (s+5) → V, Function.Injective p ∧
    (∀ j, p j ∈ Rich A Z F H) ∧
    (∀ i j, i.val+1=j.val → A (p i) (p j)) ∧
    ∀ j, j.val+1=s+5 → A (p j) x

/-- The auxiliary colour class is used at just one first pivot index.
Maximality rules out any isolated additional candidate. -/
structure Collective (Z F H : Finset V) (D s i : ℕ) : Prop where
  sub : H ⊆ Z \ F
  indep : ∀ x∈H, ∀ y∈H, ¬ A x y
  apart : ∀ x∈H, ∀ y∈F, ¬ A x y ∧ ¬ A y x
  degree : ∀ x∈H, (out A univ x).card = D
  path : ∀ x∈H, RichPath A Z F H s x
  inactive : i≠s+6 → H=∅
  maximal : i=s+6 → ∀ x∈Z \ F, x∉H → (out A univ x).card = D →
    RichPath A Z F H s x → ∃ y∈F ∪ H, A x y ∨ A y x

omit [Fintype V] [DecidableEq V] in
theorem creditMono (F H K : Finset V) (sub : H ⊆ K) (x : V) :
    credit A F H x ≤ credit A F K x := by
  have more : (inc A H x).Nonempty → (inc A K x).Nonempty :=
    fun h => h.mono (filter_subset_filter _ sub)
  unfold credit
  split_ifs <;> first | omega | contradiction | exact (‹¬(inc A K x).Nonempty› (more ‹_›)).elim
#print axioms creditMono

omit [Fintype V] in
theorem richMono (Z F H K : Finset V) (sub : H ⊆ K) :
    Rich A Z F H ⊆ Rich A Z F K := by
  intro x hx
  obtain ⟨mem,ge⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,ge.trans (creditMono A F H K sub x)⟩
#print axioms richMono

omit [Fintype V] in
theorem richPathMono (Z F H K : Finset V) (sub : H ⊆ K) (x : V)
    (entry : RichPath A Z F H s x) : RichPath A Z F K s x := by
  obtain ⟨p,pi,ps,walk,link⟩ := entry
  exact ⟨p,pi,fun j => richMono A Z F H K sub (ps j),walk,link⟩
#print axioms richPathMono

include ori in
theorem chooseCollective (Z F : Finset V) (D s i : ℕ) :
    ∃ H, Collective A Z F H D s i := by
  let ok (H : Finset V) :=
    H ⊆ Z \ F ∧
    (∀ x∈H, ∀ y∈H, ¬ A x y) ∧
    (∀ x∈H, ∀ y∈F, ¬ A x y ∧ ¬ A y x) ∧
    (∀ x∈H, (out A univ x).card = D) ∧
    (∀ x∈H, RichPath A Z F H s x) ∧
    (i≠s+6 → H=∅)
  let C := univ.filter ok
  obtain ⟨H,mem,top⟩ := C.exists_max_image Finset.card ⟨∅,by simp [C,ok]⟩
  obtain ⟨sub,indep,apart,degree,path,inactive⟩ := (mem_filter.mp mem).2
  refine ⟨H,sub,indep,apart,degree,path,inactive,?_⟩
  intro active x hx fresh deg entry
  by_contra! none
  have bigger : insert x H ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,insert_subset hx sub,?_,?_,?_,?_,fun h => (h active).elim⟩
    · intro y hy z hz
      rcases mem_insert.mp hy with rfl|ym
      · rcases mem_insert.mp hz with rfl|zm
        · exact fun e => ori _ _ e e
        exact (none z (mem_union_right _ zm)).1
      rcases mem_insert.mp hz with rfl|zm
      · exact (none y (mem_union_right _ ym)).2
      exact indep y ym z zm
    · intro y hy z hz
      rcases mem_insert.mp hy with rfl|ym
      · exact none z (mem_union_left _ hz)
      exact apart y ym z hz
    · intro y hy
      rcases mem_insert.mp hy with rfl|ym
      · exact deg
      exact degree y ym
    intro y hy
    apply richPathMono A Z F H _ (subset_insert _ _)
    rcases mem_insert.mp hy with rfl|ym
    · exact entry
    exact path y ym
  exact (card_lt_card (ssubset_insert fresh)).not_ge (top _ bigger)
#print axioms chooseCollective
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CDPalette
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  {D s i n : ℕ}
set_option maxHeartbeats 2000000

theorem zeroCredit (Z F H : Finset V) (h : Collective A Z F H D s i)
    (x : V) (hx : x∈H) : credit A F H x = 0 := by
  have f : inc A F x = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨y,hy⟩
    obtain ⟨mem,e⟩ := mem_filter.mp hy
    exact (h.apart x hx y mem).2 e
  have no : ¬ (inc A H x).Nonempty := by
    rintro ⟨y,hy⟩
    obtain ⟨mem,e⟩ := mem_filter.mp hy
    exact h.indep y mem x hx e
  simp [credit,f,no]
#print axioms zeroCredit

theorem richPoint (Z F H : Finset V) (h : Collective A Z F H D s i)
    (x : V) (hx : x∈Rich A Z F H) :
    x ∈ Z \ (F ∪ H) ∧ (inc A F x).Nonempty := by
  obtain ⟨mem,ge⟩ := mem_filter.mp hx
  obtain ⟨z,f⟩ := mem_sdiff.mp mem
  have fresh : x∉H := by
    intro xh
    rw [zeroCredit A Z F H h x xh] at ge
    omega
  refine ⟨mem_sdiff.mpr ⟨z,fun m => fresh ((mem_union.mp m).resolve_left f)⟩,card_pos.mp ?_⟩
  unfold credit at ge
  split at ge <;> omega
#print axioms richPoint

/-- Reserve the first colour for H without restricting its use on F. -/
theorem collectivePaint (Z F H : Finset V) (h : Collective A Z F H D s i)
    (hn : 0<n) (pal : Density.colours A F n) :
    ∃ p : V → Fin n, (∀ x∈F ∪ H, ∀ y∈F ∪ H, A x y → p x ≠ p y) ∧
      ∀ x∈H, p x = ⟨0,hn⟩ := by
  obtain ⟨f,proper⟩ := pal
  let p (x) := if x∈H then (⟨0,hn⟩ : Fin n) else f x
  have old (x) (hx : x∈F) : p x=f x := if_neg (fun a => (mem_sdiff.mp (h.sub a)).2 hx)
  refine ⟨p,?_,fun _ hx => if_pos hx⟩
  intro x hx y hy e
  rcases mem_union.mp hx with xf|xh <;> rcases mem_union.mp hy with yf|yh
  · rw [old x xf,old y yf]
    exact proper x xf y yf e
  · exact ((h.apart y yh x xf).2 e).elim
  · exact ((h.apart x xh y yf).1 e).elim
  exact (h.indep x xh y yh e).elim
#print axioms collectivePaint

/- The credit pays for every colour received from the two reserves.
The palette may be relabelled after combining it with rank colours. -/
omit [Fintype V] in
theorem creditBound {α : Type} [DecidableEq α] (F H : Finset V) (p : V → α)
    (same : ∀ x∈H, ∀ y∈H, p x=p y) (z : V) :
    ((inc A (F ∪ H) z).image p).card ≤ credit A F H z := by
  have eq : inc A (F ∪ H) z = inc A F z ∪ inc A H z := filter_union _ _ _
  have small : ((inc A H z).image p).card ≤ if (inc A H z).Nonempty then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact same x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    rename_i empty
    simp [not_nonempty_iff_eq_empty.mp empty]
  rw [eq,image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le small)
#print axioms creditBound
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CDPair
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem quietPair (p : Fin c → V) (pi : Function.Injective p)
    (path : ∀ i j,i.val+1=j.val → A (p i) (p j))
    (big : ∀ i, c+b+2 ≤ (inc A univ (p i)).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (f : V) (y : V)
    (fa : A f (p (a u))) (fp : f∉univ.image p)
    (ya : A y (p (a v))) (yp : y∉univ.image p) (sep : f≠y)
    (hf : b≤(out A univ f \ univ.image p).card)
    (hy : b-1≤(out A univ y \ univ.image p).card)
    (avoid : ¬A f y ∧ ¬A y f) : Placed A a w := by
  have cf : b≤(out A univ f \ insert y (insert f (univ.image p))).card := by
    apply hf.trans;apply card_le_card
    intro z hz
    obtain ⟨o,off⟩ := mem_sdiff.mp hz
    have e := (mem_filter.mp o).2
    refine mem_sdiff.mpr ⟨o,?_⟩
    simp only [mem_insert]
    rintro (rfl|rfl|a)
    · exact avoid.1 e
    · exact ori _ _ e e
    exact off a
  have cy : b-1≤(out A univ y \ insert y (insert f (univ.image p))).card := by
    apply hy.trans;apply card_le_card
    intro z hz
    obtain ⟨o,off⟩ := mem_sdiff.mp hz
    have e := (mem_filter.mp o).2
    refine mem_sdiff.mpr ⟨o,?_⟩
    simp only [mem_insert]
    rintro (rfl|rfl|a)
    · exact ori _ _ e e
    · exact avoid.2 e
    exact off a
  let g (z : Fin 2) := if z=u then f else y
  let L (z : Fin 2) := out A univ (g z) \ insert y (insert f (univ.image p))
  have either (z : Fin 2) : z=u ∨ z=v := by omega
  have gu : g u = f := by simp [g]
  have gv : g v = y := by simp [g,Ne.symm ne]
  have gi : Function.Injective g := by
    intro i j h
    rcases either i with rfl|rfl <;> rcases either j with rfl|rfl
    · rfl
    · rw [gu,gv] at h;exact (sep h).elim
    · rw [gu,gv] at h;exact (sep h.symm).elim
    rfl
  have att (z) : A (g z) (p (a z)) ∧ g z ∉ univ.image p := by
    rcases either z with rfl|rfl
    · rw [gu];exact ⟨fa,fp⟩
    rw [gv];exact ⟨ya,yp⟩
  apply seatFinish A ori p pi path big a w g gi att
  apply mixedHall A _ g w onto L
  · intro z l hl
    obtain ⟨a0,h0⟩ := mem_sdiff.mp hl
    refine mem_sdiff.mpr ⟨a0,fun h => h0 ?_⟩
    rcases mem_union.mp h with h|h
    · exact mem_insert_of_mem (mem_insert_of_mem h)
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rcases either i with rfl|rfl <;> simp [gu,gv]
  · intro z
    unfold L
    rcases either z with rfl|rfl
    · rw [gu];omega
    rw [gv];exact cy
  apply cf.trans
  apply card_le_card
  intro z h
  exact mem_biUnion.mpr ⟨u,mem_univ _,by unfold L;rw [gu];exact h⟩
#print axioms quietPair
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CDPath
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
def coins (F H : Finset V) (s : ℕ) (x : V) :=
  if 2≤credit A F H x then s+9 else credit A F H x

theorem inReserve (F : Finset V) (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (x : V) (hx : x∈F) : b+c ≤ (out A univ x).card := by
  obtain ⟨u,hu,num⟩ := exp {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _) (by simp)
  rw [mem_singleton.mp hu] at num
  have full : b+c-1 < (out A univ x).card := num.trans_le (card_le_card sdiff_subset)
  omega
#print axioms inReserve

include ori in
theorem fullPath (Z F H : Finset V)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (safe : ∀ y∈H, y∉F ∧ b+c-1 ≤ (out A univ y).card ∧ ∀ f∈F, ¬A f y ∧ ¬A y f)
    (high : ∀ z∈Z \ F,c+b+2≤(inc A univ z).card)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (onto : Function.Surjective w)
    (u v : Fin 2) (ne : u≠v) (lt : (a u).val < (a v).val) (last : (a v).val=s+8)
    (run : SpinePath A (Z \ (F ∪ H)) (coins A F H s) (s+9) c) :
    Placed A a w := by
  obtain ⟨p,pi,ok,path⟩ := run
  let P := univ.image p
  have big (i) : c+b+2 ≤ (inc A univ (p i)).card := by
    obtain ⟨z,h⟩ := mem_sdiff.mp (ok i).1
    exact high _ (mem_sdiff.mpr ⟨z,fun k => h (mem_union_left _ k)⟩)
  have off (z) (h : z∈F ∪ H) : z∉P := by
    intro mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact (mem_sdiff.mp (ok i).1).2 h
  have room (z) : (out A univ z).card ≤ (out A univ z \ P).card+c := by
    have e : P.card ≤ c := card_image_le.trans (by simp)
    have := card_sdiff_add_card_inter (out A univ z) P
    have := card_le_card (inter_subset_right (s₁:=out A univ z) (s₂:=P))
    omega
  have ff (z) (hz : z∈F) : b ≤ (out A univ z \ P).card := by
    have := inReserve A F exp z hz;have := room z;omega
  have mix (i j : Fin 2) (diff : i≠j) (f) (hf : f∈inc A F (p (a i)))
      (y) (hy : y∈inc A H (p (a j))) : Placed A a w := by
    obtain ⟨fF,fa⟩ := mem_filter.mp hf
    obtain ⟨yH,ya⟩ := mem_filter.mp hy
    obtain ⟨nf,outY,apart⟩ := safe y yH
    apply quietPair A ori p pi path big a w onto i j diff f y fa (off _ (mem_union_left _ fF))
      ya (off _ (mem_union_right _ yH)) (fun h => nf (h ▸ fF)) (ff f fF) _ (apart _ fF)
    have := room y;unfold P at this;omega
  have useF (i) (z) (h : z∈inc A F (p (a i))) : z∈Free A univ P b (p (a i)) := by
    obtain ⟨m,hz⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,
      off _ (mem_union_left _ m)⟩,ff z m⟩
  have first : 2 ≤ credit A F H (p (a u)) := by
    have := (ok (a u)).2;unfold coins at this;split at this <;> omega
  have final : 1 ≤ credit A F H (p (a v)) := by
    have := (ok (a v)).2;unfold coins at this;split at this <;> omega
  unfold credit at first final
  by_cases h : (inc A H (p (a v))).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨f,hf⟩ := card_pos.mp (show 0<(inc A F (p (a u))).card by split at first <;> omega)
    exact mix u v ne f hf y hy
  rw [if_neg h] at final
  obtain ⟨f,hf⟩ := card_pos.mp (show 0<(inc A F (p (a v))).card by omega)
  by_cases z : (inc A H (p (a u))).Nonempty
  · obtain ⟨y,hy⟩ := z
    exact mix v u ne.symm f hf y hy
  rw [if_neg z] at first
  obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({f} : Finset V).card < (inc A F (p (a u))).card by rw [card_singleton];omega)
  exact twoInternal A ori p pi path big a w onto u v ne univ P (fun _ _ h0 => h0)
    y f (useF u y hy) (useF v f hf) (fun eq => no (mem_singleton.mpr eq))
#print axioms fullPath
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
