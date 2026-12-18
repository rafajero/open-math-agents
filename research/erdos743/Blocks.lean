import Rigidity

/-!
Erdős 743 · AB01 · Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Auxiliary results for a fixed marked base. No unconditional packing theorem.
Imports the P5--P8 auxiliary modules of research/erdos743.
-/
namespace E743.Blocks
open Finset Function E743.Finish E743.Slide E743.Rigid
variable {V I E : Type}

/-- Edges of the retained core, with both orientations. -/
def core {n : ℕ} {T : ∀ k, SimpleGraph (Fin k)} (b : Base T n V)
    (f : ∀ k, Fin k → V) (k : ℕ) (x y : V) :=
  ∃ u v, ¬ b.leaf k u ∧ ¬ b.leaf k v ∧ (T k).Adj u v ∧ f k u = x ∧ f k v = y

variable {n : ℕ} {T : ∀ k, SimpleGraph (Fin k)} (b : Base T n V)
  (s : ℕ → Equiv.Perm V)

theorem core_iff (k : ℕ) (x y : V) :
    core b (fun i => s i ∘ b.old i) k (s k x) (s k y) ↔ core b b.old k x y := by
  simp only [core, comp_apply, Equiv.apply_eq_iff_eq]

/-- The auxiliary edge can have its own index outside the marked interval.
A row permutation of marks need not agree with any one site permutation. -/
def reassemble (p : Equiv.Perm ℕ) (stay : ∀ k ∈ Icc 4 n, p k ∈ Icc 4 n)
    (root : ∀ k ∈ Icc 4 n, s k (b.mark k) = b.mark (p k))
    (owner : V → V → ℕ)
    (own : ∀ i ∈ Icc 4 n, ∀ x y, core b b.old i x y → owner (s i x) (s i y) = i) :
    Base T n V where
  old i := s i ∘ b.old i
  leaf := b.leaf
  mark i := b.mark (p i)
  single := b.single
  pendant := b.pendant
  parent i hi u v e t := (congrArg (s i) (b.parent i hi u v e t)).trans (root i hi)
  faithful i hi u v r t h := b.faithful i hi u v r t ((s i).injective h)
  distinct := fun i hi j hj h => p.injective (b.distinct (stay i hi) (stay j hj) h)
  packed := by
    intro i hi j hj lt u v w z r t a c e f ex ey
    change s i (b.old i u) = s j (b.old j w) at ex
    change s i (b.old i v) = s j (b.old j z) at ey
    have h := own i hi _ _ ⟨u,v,r,t,e,rfl,rfl⟩
    rw [ex,ey] at h
    exact lt.ne (h.symm.trans (own j hj _ _ ⟨w,z,a,c,f,rfl,rfl⟩))

theorem sameFamily (p : Equiv.Perm ℕ) (stay : ∀ k ∈ Icc 4 n, p k ∈ Icc 4 n)
    (root : ∀ k ∈ Icc 4 n, s k (b.mark k) = b.mark (p k))
    (owner : V → V → ℕ)
    (own : ∀ i ∈ Icc 4 n, ∀ x y, core b b.old i x y → owner (s i x) (s i y) = i) :
    Pack T 4 n (reassemble b s p stay root owner own).put :=
  (reassemble b s p stay root owner own).large

section Boundary
open scoped Classical
variable [DecidableEq I] [Fintype I] (N : I → V → Finset V) (P : I → V → Prop)
def Tip (i : I) (v : V) := ∃ w ∈ N i v, (N i w).card = 1
def Free (v : V) := ∀ i, ¬ P i v
def Exit (q : ℕ) :=
  (∃ i v, Tip N i v ∧ Free P v) ∨
  ∃ i v, Don N P i v ∧ (Pay N P v i 1 ∨ Pay N P v i q)
def Touch (B : I → Prop) :=
  (∃ i v, B i ∧ Tip N i v ∧ Free P v) ∨
  (∃ i v, B i ∧ Don N P i v ∧ Test N P 2 i v) ∨
   ∃ i j v, (B i ∨ B j) ∧ i ≠ j ∧ Don N P i v ∧ Test N P 1 j v

omit [Fintype I] in
theorem touchExit (B : I → Prop) (q : ℕ) (h : Touch N P B) : Exit N P q := by
  rcases h with ⟨i,v,_,a,c⟩ | ⟨i,v,_,d,s'⟩ | ⟨i,j,v,_,ne,d,u⟩
  · exact .inl ⟨i,v,a,c⟩
  · exact .inr ⟨i,v,d,.inl ((payOne (by have := s'.1; omega)).mpr (.inl s'))⟩
  have pos : 0 < (N i v).card := by
    obtain ⟨w,hw⟩ := d
    exact card_pos.mpr ⟨w,(mem_filter.mp hw).1⟩
  exact .inr ⟨i,v,d,.inl ((payOne pos).mpr (.inr ⟨j,ne.symm,u⟩))⟩

/-- Exact after a blocked state, with unchanged exterior and set of marked sites. -/
theorem boundary {q : ℕ} (B : I → Prop)
    (N₀ : I → V → Finset V) (P₀ : I → V → Prop) (old : ¬ Exit N₀ P₀ q)
    (ext : ∀ i, ¬ B i → N i = N₀ i ∧ P i = P₀ i)
    (sites : ∀ v, Free P v ↔ Free P₀ v)
    (tot : ∀ v, ∑ i, (N i v).card = q+1)
    (inc : ∀ i v, P i v → 0 < (N i v).card)
    (prot : ∀ i v, Don N P i v → P i v → 1 < (N i v).card) :
    Exit N P q ↔ Touch N P B := by
  refine ⟨?_,touchExit N P B q⟩
  have tip : ∀ i v, Tip N i v → Free P v → Touch N P B := by
    intro i v t f
    by_cases hi : B i
    · exact .inl ⟨i,v,hi,t,f⟩
    unfold Tip at t
    rw [(ext i hi).1] at t
    exact (old (.inl ⟨i,v,t,(sites v).mp f⟩)).elim
  rintro (⟨i,v,t,f⟩ | ⟨i,v,d,h⟩)
  · exact tip i v t f
  obtain ⟨w,hw⟩ := d
  have wd := mem_filter.mp hw
  have pos : 0 < (N i v).card := card_pos.mpr ⟨w,wd.1⟩
  have don : Don N P i v := ⟨w,hw⟩
  rw [payOne pos,payFull (tot v) (fun j => inc j v) pos (prot i v don)] at h
  rcases h with (s'|⟨j,ne,u⟩)|f
  · by_cases hi : B i
    · exact .inr (.inl ⟨i,v,hi,don,s'⟩)
    obtain ⟨e,g⟩ := ext i hi
    unfold Don mobile at don
    rw [e,g] at don s'
    rw [e] at pos
    exact (old (.inr ⟨i,v,don,.inl ((payOne pos).mpr (.inl s'))⟩)).elim
  · by_cases hh : B i ∨ B j
    · exact .inr (.inr ⟨i,j,v,hh,ne.symm,don,u⟩)
    obtain ⟨e,g⟩ := ext i (fun h => hh (.inl h))
    obtain ⟨e',g'⟩ := ext j (fun h => hh (.inr h))
    unfold Don mobile at don
    rw [e,g] at don
    rw [e',g'] at u
    rw [e] at pos
    exact (old (.inr ⟨i,v,don,.inl ((payOne pos).mpr (.inr ⟨j,ne,u⟩))⟩)).elim
  · exact tip i v ⟨w,wd.1,wd.2.1⟩ f
end Boundary

section Tickets
variable (F R : I → E → Prop)
def Join (p : Equiv.Perm I) (i : I) (e : E) := F i e ∨ R (p i) e
def Separate (C : I → E → Prop) := ∀ i j e, C i e → C j e → i = j

/-- The packets need not be singletons. The old row is the union of
its fixed part and its packet. Exterior rows may have empty packets. -/
theorem packets (p : Equiv.Perm I) (old : Separate (Join F R 1))
    (split : ∀ i e, F i e → ¬ R i e) :
    Separate (Join F R p) ∧
    (∀ e, (∃ i, Join F R p i e) ↔ ∃ i, Join F R 1 i e) ∧
    ∀ i, p i = i → Join F R p i = Join F R 1 i := by
  have no : ∀ i j e, F i e → ¬ R j e := by
    intro i j e a b
    have h := old i j e (.inl a) (.inr b)
    exact split i e a (h.symm ▸ b)
  refine ⟨?_,?_,?_⟩
  · intro i j e hi hj
    rcases hi with u|u <;> rcases hj with v|v
    · exact old i j e (.inl u) (.inl v)
    · exact (no _ _ e u v).elim
    · exact (no _ _ e v u).elim
    · exact p.injective (old _ _ e (.inr u) (.inr v))
  · intro e
    constructor
    · rintro ⟨i,h|h⟩
      · exact ⟨i,.inl h⟩
      · exact ⟨p i,.inr h⟩
    · rintro ⟨i,h|h⟩
      · exact ⟨i,.inl h⟩
      · exact ⟨p.symm i,.inr (by simpa using h)⟩
  · intro i hi
    funext e; simp only [Join,hi,Equiv.Perm.one_apply]

variable [Fintype I] [DecidableEq I] (L : I → Finset I)
def Returns (w t : I) :=
  ∀ X : Finset I, w ∈ X → (∀ i ∈ X, L i ⊆ X) → t ∈ X

/-- With the favourable row t pinned to w, all but w and t retain
the identity option. An arbitrary length return path suffices, and
a closed set missing t is a complete obstruction. -/
theorem pinned (w t : I) (pin : L t = {w})
    (stay : ∀ i, i ≠ w → i ≠ t → i ∈ L i) :
    (∃ p : Equiv.Perm I, ∀ i, p i ∈ L i) ↔ Returns L w t := by
  have hall := all_card_le_biUnion_card_iff_existsInjective' L
  constructor
  · rintro ⟨p,hp⟩ X hw cl
    by_contra bad
    have h := hall.mpr ⟨p,p.injective,hp⟩ (insert t X)
    have s : (insert t X).biUnion L ⊆ X := by
      intro z hz
      obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
      rcases mem_insert.mp hi with rfl|hi
      · rw [pin,mem_singleton] at hzi
        exact hzi.symm ▸ hw
      exact cl i hi hzi
    rw [card_insert_of_notMem bad] at h
    exact Nat.not_succ_le_self _ (h.trans (card_le_card s))
  · intro ret
    suffices H : ∀ A : Finset I, A.card ≤ (A.biUnion L).card by
      obtain ⟨f,hf,h⟩ := hall.mp H
      exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,h⟩
    intro A
    by_contra! bad
    let Y := A.biUnion L
    have put : ∀ i ∈ A, L i ⊆ Y := fun i hi _ h => mem_biUnion.mpr ⟨i,hi,h⟩
    have tw : t ∈ A → w ∈ Y := fun h => put t h (by simp [pin])
    have both : w ∈ A ∨ t ∈ A := by
      by_contra! miss
      have s : A ⊆ Y := fun i hi =>
        put i hi (stay i (fun e => miss.1 (e ▸ hi)) (fun e => miss.2 (e ▸ hi)))
      exact bad.not_ge (card_le_card s)
    let a := if t ∈ A then t else w
    have ha : a ∈ A := by unfold a; split <;> grind
    have s : A.erase a ⊆ Y := by
      intro i hi
      obtain ⟨ne,bi⟩ := mem_erase.mp hi
      by_cases e : i = w
      · subst i
        unfold a at ne
        split at ne
        · exact tw (by assumption)
        · contradiction
      exact put i bi (stay i e (fun h => ne (by simp [a,← h,bi])))
    have eq : A.erase a = Y := eq_of_subset_of_card_le s (by
      rw [card_erase_of_mem ha]
      unfold Y
      omega)
    have cl : ∀ i ∈ Y, L i ⊆ Y := by
      intro i hi
      rw [← eq] at hi
      exact put i (mem_of_mem_erase hi)
    by_cases ht : t ∈ A
    · have h := ret Y (tw ht) cl
      rw [← eq] at h
      simp [a,ht] at h
    · have hw : w ∈ A := both.resolve_right ht
      have y := ret A hw (by
        intro i hi z hz
        have h := put i hi hz
        rw [← eq] at h
        exact mem_of_mem_erase h)
      exact ht y
end Tickets

section Hinges
open scoped Classical
variable [DecidableEq I] {C : V → V → I} {a b : I} {p x y z : V}

/-- Owners are only used on pairs of distinct sites. -/
def Row (C : V → V → I) (a : I) (u v : V) := u ≠ v ∧ C u v = a
def CutRow (C : V → V → I) (a : I) (p y u v : V) :=
  Row C a u v ∧ ¬ Ends p y u v

/-- Test on the old colour after removing the hinge. -/
structure Reflects (C : V → V → I) (a : I) (p y x : V) (f : Equiv.Perm V) : Prop where
  atP : f p = p
  tip : f y = x
  mark : f x = y
  iso : ∀ u v, CutRow C a p y u v ↔ CutRow C a p y (f u) (f v)

noncomputable def exchange (C : V → V → I) (a b : I) (p y x u v : V) :=
  if Ends p y u v ∨ Ends p x u v then Equiv.swap a b (C u v) else C u v

theorem reflectRow (sym : ∀ u v, C u v = C v u) (ab : a ≠ b)
    (hy : C p y = a) (hx : C p x = b) {f : Equiv.Perm V}
    (h : Reflects C a p y x f) (u v : V) :
    Row C a u v ↔ Row (exchange C a b p y x) a (f u) (f v) := by
  have before : Row C a u v ↔ CutRow C a p y u v ∨ (u ≠ v ∧ Ends p y u v) := by
    unfold CutRow Row Ends
    have h' := (sym y p).trans hy
    grind
  have after : ∀ r t, Row (exchange C a b p y x) a r t ↔
      CutRow C a p y r t ∨ (r ≠ t ∧ Ends p x r t) := by
    intro r t
    unfold Row CutRow exchange Row Ends
    rw [Equiv.swap_apply_def]
    have g := (sym y p).trans hy
    have k := (sym x p).trans hx
    grind
  have ends : Ends p x (f u) (f v) ↔ Ends p y u v := by
    unfold Ends
    rw [← h.atP,← h.tip]
    simp; rw [h.atP]
  rw [before,after,h.iso,ends]
  simp

/-- Two independently reversible branches at a common pivot. The hypotheses
refer only to the original base. The new leaf y has free parent z.
The permutation of the marks and that of the two edge owners are explicit. -/
theorem hinges (sym : ∀ u v, C u v = C v u) (ab : a ≠ b)
    (hy : C p y = a) (hx : C p x = b) {f g : Equiv.Perm V}
    (ha : Reflects C a p y x f) (hb : Reflects C b p x y g)
    (q : I → Option V) (qa : q a = some x) (qb : q b = some y)
    (free : ∀ i, q i ≠ some z)
    (tip : ∀ u, CutRow C a p y y u ↔ u = z) :
    ∃ (D : V → V → I) (F : I → Equiv.Perm V),
      (∀ u v, D u v = D v u) ∧
      (∀ i u v, Row C i u v ↔ Row D i (F i u) (F i v)) ∧
      (∀ i, (q i).map (F i) = q (Equiv.swap a b i)) ∧
      (∀ i, i ≠ a → i ≠ b → F i = 1) ∧
      (∀ u v, D u v ≠ C u v ↔ Ends p y u v ∨ Ends p x u v) ∧
      (∀ i, q (Equiv.swap a b i) ≠ some z) ∧
      (∀ u, Row D a y u ↔ u = z) := by
  let D := exchange C a b p y x
  let F : I → Equiv.Perm V := fun i => if i = a then f else if i = b then g else 1
  have rev : D = exchange C b a p x y := by
    funext u v
    simp only [D,exchange,or_comm,Equiv.swap_comm a b]
  have ya := (sym y p).trans hy
  have xb := (sym x p).trans hx
  have xy : x ≠ y := fun e => ab (hy.symm.trans (e ▸ hx))
  refine ⟨D,F,?_,?_,?_,?_,?_,fun i => free _,?_⟩
  · intro u v
    simp only [D,exchange,Ends,sym u v]
    grind
  · intro i u v
    by_cases h : i = a
    · subst i
      simpa only [F,if_true] using reflectRow sym ab hy hx ha u v
    by_cases k : i = b
    · subst i
      rw [rev]
      simpa only [F,if_neg h,if_true] using reflectRow sym ab.symm hx hy hb u v
    simp only [F,if_neg h,if_neg k,Equiv.Perm.one_apply,D,Row,exchange,Equiv.swap_apply_def]
    grind
  · intro i
    by_cases h : i = a
    · subst i
      simp [F,qa,qb,ha.mark]
    by_cases k : i = b
    · subst i
      simp [F,qa,qb,h,hb.mark]
    simp [F,h,k,Equiv.swap_apply_def]
  · intro i h k
    simp [F,h,k]
  · intro u v
    simp only [D,exchange,Ends,Equiv.swap_apply_def]
    grind
  · intro u
    rw [← tip]
    have yp : y ≠ p := by
      intro e
      have h := ha.tip
      rw [e,ha.atP] at h
      exact xy (h.symm.trans e.symm)
    simp only [D,exchange,CutRow,Row,Ends,Equiv.swap_apply_def]
    grind
end Hinges

section OneHinge
open scoped Classical
variable [DecidableEq I] [DecidableEq V] {C : V → V → I} {a b h : I} {p x y z : V}

/-- Only one reflected row. Every other row uses either the identity or
the same site swap. The holder h need not be the second owner b. -/
theorem oneHinge (sym : ∀ u v, C u v = C v u) (ab : a ≠ b)
    (py : p ≠ y) (px : p ≠ x) (hy : C p y = a) (hx : C p x = b)
    {f : Equiv.Perm V} (ha : Reflects C a p y x f)
    (q : I → Option V) (qa : q a = some x) (qh : q h = some y)
    (other : ∀ i, i ≠ a → i ≠ h → q i ≠ some x ∧ q i ≠ some y)
    (free : ∀ i, q i ≠ some z)
    (tip : ∀ u, CutRow C a p y y u ↔ u = z)
    (S : I → Prop) (outA : ¬ S a) (inB : S b) (inH : S h)
    (closed : ∀ r, r ≠ p → r ≠ x → r ≠ y → (S (C r x) ↔ S (C r y))) :
    ∃ (D : V → V → I) (F : I → Equiv.Perm V),
      (∀ u v, D u v = D v u) ∧
      (∀ i u v, Row C i u v ↔ Row D i (F i u) (F i v)) ∧
      (∀ i, (q i).map (F i) = q (Equiv.swap a h i)) ∧
      (∀ i, i ≠ a → ¬ S i → F i = 1) ∧
      (∀ i, q (Equiv.swap a h i) ≠ some z) ∧
      (∀ u, Row D a y u ↔ u = z) := by
  let t := Equiv.swap x y
  let F : I → Equiv.Perm V := fun i => if i = a then f else if S i then t else 1
  let D : V → V → I := fun u v =>
    if S (C (t u) (t v)) ∨ S (C u v) then C (t u) (t v) else C u v
  have xy : x ≠ y := fun e => ab (hy.symm.trans (e ▸ hx))
  have tx : t x = y := Equiv.swap_apply_left x y
  have ty : t y = x := Equiv.swap_apply_right x y
  have sy : ∀ u v, D u v = D v u := by
    intro u v
    simp only [D,sym u v,sym (t u) (t v)]
  have key : ∀ i, ¬ S i → ∀ u v,
      Row D i u v ↔ Row (exchange C a b p y x) i u v := by
    have aux : ∀ i, ¬ S i → ∀ r, r ≠ x → r ≠ y →
        (D r x = i ↔ exchange C a b p y x r x = i) ∧
        (D r y = i ↔ exchange C a b p y x r y = i) := by
      intro i no r rx ry
      have tr : t r = r := Equiv.swap_apply_of_ne_of_ne rx ry
      by_cases e : r = p
      · subst r
        simp only [D,tr,tx,ty,hy,hx,
          exchange,Ends,Equiv.swap_apply_def]
        grind
      have c := closed r e rx ry
      simp only [D,tr,tx,ty,exchange,Ends,
        Equiv.swap_apply_def]
      grind
    intro i no u v
    by_cases eq : u = v
    · simp [Row,eq]
    have cs : C v u = C u v := sym _ _
    have ds : D v u = D u v := sy _ _
    have es : exchange C a b p y x v u = exchange C a b p y x u v := by
      unfold exchange Ends
      rw [cs]
      grind
    by_cases ux : u = x ∨ u = y
    · by_cases vx : v = x ∨ v = y
      · rcases ux with e|e <;> rcases vx with k|k <;>
          rw [e,k] <;> simp only [Row,D,tx,ty,exchange,Ends,sym y x] <;> grind
      have g := aux i no v (not_or.mp vx).1 (not_or.mp vx).2
      unfold Row
      rw [← ds,← es]
      apply and_congr_right
      intro _
      rcases ux with e|e
      · rw [e]; exact g.1
      · rw [e]; exact g.2
    by_cases vx : v = x ∨ v = y
    · have g := aux i no u (not_or.mp ux).1 (not_or.mp ux).2
      unfold Row
      apply and_congr_right
      intro _
      rcases vx with e|e
      · rw [e]; exact g.1
      · rw [e]; exact g.2
    have tu : t u = u := Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)
    have tv : t v = v := Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)
    simp only [Row,D,tu,tv,ite_self,exchange,Ends]
    simp [((not_or.mp ux).1),((not_or.mp ux).2),((not_or.mp vx).1),((not_or.mp vx).2)]
  refine ⟨D,F,sy,?_,?_,?_,fun _ => free _,?_⟩
  · intro i u v
    by_cases e : i = a
    · subst i
      rw [key a outA]
      simpa only [F,if_true] using reflectRow sym ab hy hx ha u v
    by_cases c : S i
    · have ne : t u ≠ t v ↔ u ≠ v := t.injective.ne_iff
      have tt : ∀ w, t (t w) = w := Equiv.swap_apply_self x y
      simp only [F,if_neg e,if_pos c,Row,D,tt,ne]
      grind
    have ib : i ≠ b := fun l => c (l.symm ▸ inB)
    rw [key i c]
    simp only [F,if_neg e,if_neg c,Equiv.Perm.one_apply,Row,exchange,Equiv.swap_apply_def]
    grind
  · intro i
    by_cases e : i = a
    · subst i
      simp [qa,qh,F,ha.mark]
    by_cases k : i = h
    · subst i
      simp [qa,qh,F,e,inH,t]
    rw [Equiv.swap_apply_of_ne_of_ne e k]
    have r := other i e k
    cases v : q i with
    | none => rfl
    | some w =>
      have tw : t w = w := Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)
      simp only [Option.map_some,F,if_neg e]
      split <;> simp [tw]
  · intro i e c
    simp [F,e,c]
  · intro u
    rw [key a outA,← tip]
    have ya := (sym y p).trans hy
    simp only [exchange,CutRow,Row,Ends,Equiv.swap_apply_def]
    grind
end OneHinge

section Converse
variable [DecidableEq V] {C : V → V → I} {a : I} {p x y : V}

/-- Conversely the intact columns must be monochromatic for the switch bit.
The exceptional row changes only the hinge, owned at p. -/
theorem necessary (D : V → V → I) (S : I → Prop)
    (anchor : ∀ r, r ≠ p → ∀ u, r ≠ u → C r u = a → D r u = a)
    (stay : ∀ r u, r ≠ u → C r u ≠ a → ¬ S (C r u) → D r u = C r u)
    (move : ∀ r u, r ≠ u → S (C r u) →
      D (Equiv.swap x y r) (Equiv.swap x y u) = C r u)
    (r : V) (rp : r ≠ p) (rx : r ≠ x) (ry : r ≠ y) :
    S (C r x) ↔ S (C r y) := by
  have keep (u : V) (ru : r ≠ u) (n : ¬ S (C r u)) : D r u = C r u := by
    by_cases e : C r u = a
    · exact (anchor r rp u ru e).trans e.symm
    exact stay r u ru e n
  have tr := Equiv.swap_apply_of_ne_of_ne rx ry
  constructor
  · intro m
    by_contra n
    have e := move r x rx m
    rw [tr,Equiv.swap_apply_left,keep y ry n] at e
    exact n (e.symm ▸ m)
  · intro m
    by_contra n
    have e := move r y ry m
    rw [tr,Equiv.swap_apply_right,keep x rx n] at e
    exact n (e.symm ▸ m)

/-- Off the hinge, isolating the anchor costs at most two column labels,
even when the graph has parallel edges. -/
theorem atMostTwo (l z : V)
    (leaf : ∀ r, r ≠ x → C r x = a → r = l)
    (second : ∀ r, r ≠ y → r ≠ p → C r y = a → r = z) :
    ∃ bad : Finset V, bad.card ≤ 2 ∧ ∀ r, r ≠ x → r ≠ y → r ≠ p →
      r ∉ bad → (C r x ≠ a ↔ C r y ≠ a) := by
  refine ⟨{l,z},?_,?_⟩
  · exact (card_insert_le _ _).trans (by simp)
  intro r rx ry rp h
  simp only [mem_insert,mem_singleton] at h
  have g := leaf r rx
  have k := second r ry rp
  grind
end Converse

theorem reserveTip [DecidableEq I] {N : I → V → Finset V} {P : I → V → Prop}
    {a : I} {y z : V} {n : ℕ} (adj : ∀ i x t, x ∈ N i t ↔ t ∈ N i x)
    (tip : ∀ u, u ∈ N a y ↔ u = z) (free : Free P z) : Exit N P n := by
  classical
  have eq : N a y = {z} := by ext u; simp [tip]
  exact .inl ⟨a,z,⟨y,(adj a y z).mpr ((tip z).mpr rfl),by simp [eq]⟩,free⟩

end E743.Blocks

namespace E743.Blocks
variable {E I : Type} (F L R : I → E → Prop)

/-- A reversible chain of rows acts on the two sets of column edges by
opposite rotations. Independently permuting the two sets also works when
each resulting row admits the required rooted realization. -/
theorem twoPackets (p q : Equiv.Perm I)
    (old : Separate (Join (Join F L 1) R 1))
    (d : ∀ i e, F i e → ¬ L i e)
    (e : ∀ i t, Join F L 1 i t → ¬ R i t) :
    Separate (Join (Join F L p) R q) ∧
    (∀ t, (∃ i, Join (Join F L p) R q i t) ↔ ∃ i, Join (Join F L 1) R 1 i t) ∧
    (∀ i, p i = i → q i = i → Join (Join F L p) R q i = Join (Join F L 1) R 1 i) := by
  have step := packets (Join F L 1) R q old e
  have mid : Separate (Join (Join F R q) L 1) := by
    intro i j t a b
    apply step.1 i j t
    · unfold Join at a ⊢
      tauto
    · unfold Join at b ⊢
      tauto
  have dis : ∀ i t, Join F R q i t → ¬ L i t := by
    rintro i t (h|h) l
    · exact d i t h l
    have k := old i (q i) t (.inl (.inr l)) (.inr h)
    exact e i t (.inr l) (k.symm ▸ h)
  have other := packets (Join F R q) L p mid dis
  have flip (r : Equiv.Perm I) (i : I) (t : E) :
      Join (Join F L r) R q i t ↔ Join (Join F R q) L r i t := by
    unfold Join
    tauto
  refine ⟨?_,?_,?_⟩
  · intro i j t a b
    exact other.1 i j t ((flip p i t).mp a) ((flip p j t).mp b)
  · intro t
    simp_rw [flip p]
    rw [other.2.1 t,← step.2.1 t]
    exact exists_congr (fun i => (flip 1 i t).symm)
  · intro i h k
    funext t
    simp only [Join,h,k,Equiv.Perm.one_apply]
end E743.Blocks
