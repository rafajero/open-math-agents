import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

/- Rafael Jerônimo de Lima e Silva with Codex. Auxiliary results for Erdős 628.
Two-colour list feasibility in a bipartite graph by paths between opposite pins.
For four colours the exact criterion ranges over all allocations to two pairs.
The preferred split by shore provides only a sufficient test for feasibility.
This file does not assert that any such allocation works in an arbitrary graph. -/
namespace E628.PairTest
open Finset Relation
variable {V : Type} {G : SimpleGraph V} {A B I J D S K : Finset V} {L : V → ℕ → Prop}
  {c d i j : ℕ} {x y u v : V}
def Stable (G : SimpleGraph V) (S : Finset V) := ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → False
def Fits (G : SimpleGraph V) (L : V → ℕ → Prop) (S : Finset V) (g : V → ℕ) :=
  (∀ v ∈ S, L v (g v)) ∧ ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → g v ≠ g w
def Can (G : SimpleGraph V) (L : V → ℕ → Prop) (S : Finset V) :=
  ∃ g, Fits G L S g
theorem shrink (c : Can G L S) (s : K ⊆ S) : Can G L K := by
  obtain ⟨h,u,v⟩ := c
  exact ⟨h,fun _ k => u _ (s k),fun _ k _ l => v _ (s k) _ (s l)⟩


/-- An edge with a common neighbour in the other part forces equal colours. -/
def Link (G : SimpleGraph V) (A B : Finset V) (x y : V) :=
  x ∈ A ∧ y ∈ A ∧ ∃ w ∈ B, G.Adj x w ∧ G.Adj y w

def Reject (G : SimpleGraph V) (B : Finset V) (L : V → ℕ → Prop) (c d : ℕ) (x : V) :=
  ¬ L x c ∨ ∃ w ∈ B, G.Adj x w ∧ ¬ L w d

def JamPair (G : SimpleGraph V) (A B : Finset V) (L : V → ℕ → Prop) (c d : ℕ) :=
  ∃ x ∈ A, ∃ y ∈ A, Reject G B L c d x ∧ Reject G B L d c y ∧
    ReflTransGen (Link G A B) x y

def UsePair (L : V → ℕ → Prop) (c d : ℕ) (x : V) (i : ℕ) :=
  L x i ∧ (i = c ∨ i = d)

variable [DecidableEq V]
theorem prevents (jam : JamPair G A B L c d) :
    ¬ Can G (UsePair L c d) (A ∪ B) := by
  obtain ⟨x,a,y,b,h,k,r⟩ := jam
  rintro ⟨f,p,q⟩
  have same (v w) (s : Link G A B v w) : f v = f w := by
    obtain ⟨l,m,t,n,e,g⟩ := s
    have a' := mem_union_left B l
    have b' := mem_union_left B m
    have c' := mem_union_right A n
    have d' := q _ a' _ c' e
    have e' := q _ b' _ c' g
    rcases (p _ a').2 with a1|a1 <;> rcases (p _ b').2 with b1|b1 <;>
      rcases (p _ c').2 with c1|c1 <;> grind
  have eq : f x = f y := by
    clear k b
    induction r with
    | refl => rfl
    | tail _ e ih => exact ih.trans (same _ _ e)
  have bad (u) (m : u ∈ A) (s t : ℕ) (r : Reject G B L s t u)
      (all : ∀ v ∈ A ∪ B, f v = s ∨ f v = t) : f u ≠ s := by
    intro e
    rcases r with z|⟨w,n,g,h'⟩
    · exact z (e ▸ (p _ (mem_union_left _ m)).1)
    have o := mem_union_right A n
    have l := (all _ o).resolve_right (fun k' => h' (k' ▸ (p _ o).1))
    exact q _ (mem_union_left _ m) _ o g (e.trans l.symm)
  have w := bad x a c d h (fun _ m => (p _ m).2)
  have s := bad y b d c k (fun _ m => (p _ m).2.symm)
  exact s (eq.symm.trans (((p _ (mem_union_left _ a)).2).resolve_left w))

theorem pairIff (same : c ≠ d) (sa : Stable G A) (sb : Stable G B) (sep : Disjoint A B)
    (valid : ∀ v ∈ A ∪ B, L v c ∨ L v d) :
    Can G (UsePair L c d) (A ∪ B) ↔ ¬ JamPair G A B L c d := by
  classical
  refine ⟨fun h bad => prevents bad h,fun bad => ?_⟩
  let R (v : V) := ∃ x ∈ A, Reject G B L c d x ∧ ReflTransGen (Link G A B) x v
  have init (u) (a : u ∈ A) (h : Reject G B L c d u) : R u := ⟨u,a,h,.refl⟩
  have stop (u) (a : u ∈ A) (r : R u) : ¬ Reject G B L d c u := by
    obtain ⟨x,h,k,l⟩ := r
    exact fun n => bad ⟨x,h,u,a,k,n,l⟩
  let C (w : V) := ¬ L w d ∨ ∃ u ∈ A, G.Adj u w ∧ R u
  have agree (u) (a : u ∈ A) (w) (b : w ∈ B) (e : G.Adj u w) : R u ↔ C w := by
    refine ⟨fun h => .inr ⟨u,a,e,h⟩,?_⟩
    rintro (h|⟨v,i,k,x,l,m,n⟩)
    · exact init u a (.inr ⟨w,b,e,h⟩)
    exact ⟨x,l,m,n.tail ⟨i,a,w,b,k,e⟩⟩
  let f (u : V) := if u ∈ A then (if R u then d else c) else if C u then c else d
  have la (u) (a : u ∈ A) : f u = if R u then d else c := by simp [f,a]
  have lb (w) (b : w ∈ B) : f w = if C w then c else d := by
    simp [f,Finset.disjoint_right.mp sep b]
  have cross (u) (a : u ∈ A) (w) (b : w ∈ B) (e : G.Adj u w) : f u ≠ f w := by
    rw [la u a,lb w b]
    have := agree u a w b e
    by_cases h : R u
    · rw [if_pos h,if_pos (this.mp h)];exact same.symm
    rw [if_neg h,if_neg (this.not.mp h)];exact same
  refine ⟨f,?_,?_⟩
  · intro u h
    rcases mem_union.mp h with i|j
    · rw [la u i]
      split
      · exact ⟨Classical.byContradiction fun n => stop u i ‹_› (.inl n),.inr rfl⟩
      · exact ⟨Classical.byContradiction fun n => ‹¬ R u› (init u i (.inl n)),.inl rfl⟩
    rw [lb u j]
    split
    · refine ⟨?_,.inl rfl⟩
      rcases ‹C u› with n|⟨v,a,e,l⟩
      · exact (valid u h).resolve_right n
      exact Classical.byContradiction fun n => stop v a l (.inr ⟨u,j,e,n⟩)
    exact ⟨Classical.byContradiction fun n => ‹¬ C u› (.inl n),.inr rfl⟩
  intro u h w k e
  rcases mem_union.mp h with a|b <;> rcases mem_union.mp k with l|m
  · exact (sa _ a _ l e).elim
  · exact cross u a w m e
  · exact (cross w l u b e.symm).symm
  exact (sb _ b _ m e).elim

def Ready (G : SimpleGraph V) (I J S : Finset V) (L : V → ℕ → Prop) (c d : ℕ) :=
  (∀ v ∈ S, L v c ∨ L v d) ∧ ¬ JamPair G (I ∩ S) (J ∩ S) L c d

theorem readyIff (si : Stable G I) (sj : Stable G J) (dj : Disjoint I J)
    (sub : A ⊆ I ∪ J) (dif : c ≠ d) :
    Ready G I J A L c d ↔ Can G (UsePair L c d) A := by
  have eq : I ∩ A ∪ J ∩ A = A := by rw [← union_inter_distrib_right,inter_eq_right.mpr sub]
  constructor
  · rintro ⟨l,k⟩
    have w := (pairIff (G := G) (A := I ∩ A) (B := J ∩ A) (L := L) dif
      (fun _ h _ s => si _ (mem_inter.mp h).1 _ (mem_inter.mp s).1)
      (fun _ h _ s => sj _ (mem_inter.mp h).1 _ (mem_inter.mp s).1)
      (dj.mono inter_subset_left inter_subset_left) (by rw [eq];exact l)).mpr k
    rwa [eq] at w
  rintro ⟨f,h,k⟩
  refine ⟨fun v e => ?_,fun t => prevents t (by rw [eq];exact ⟨f,h,k⟩)⟩
  obtain ⟨w,u⟩ := h v e
  rcases u with e|e
  · exact .inl (e ▸ w)
  exact .inr (e ▸ w)

theorem combine (ha : Can G (UsePair L c d) A) (hb : Can G (UsePair L i j) B)
    (sep : ∀ k : ℕ, k = c ∨ k = d → ¬ (k = i ∨ k = j)) :
    Can G L (A ∪ B) := by
  obtain ⟨f,p,q⟩ := ha
  obtain ⟨g,r,s⟩ := hb
  have outside (v) (h : v ∈ A ∪ B) (k : v ∉ A) := (mem_union.mp h).resolve_left k
  refine ⟨fun v => if v ∈ A then f v else g v,?_,?_⟩
  · intro v h
    dsimp only
    split
    · exact (p _ ‹_›).1
    · exact (r _ (outside v h ‹_›)).1
  have cross (u) (h : u ∈ A) (v) (k : v ∈ B) : f u ≠ g v :=
    fun a => sep _ (p u h).2 (a.symm ▸ (r v k).2)
  intro u h v k e
  dsimp only
  split_ifs with a b b
  · exact q _ a _ b e
  · exact cross u a v (outside _ k b)
  · exact (cross v b u (outside _ h a)).symm
  exact s _ (outside _ h a) _ (outside _ k b) e

theorem fourIff (si : Stable G I) (sj : Stable G J) (dj : Disjoint I J)
    (cd : c ≠ d) (ij : i ≠ j)
    (sep : ∀ k : ℕ, k = c ∨ k = d → ¬ (k = i ∨ k = j))
    (palette : ∀ v ∈ I ∪ J, ∀ k, L v k → (k = c ∨ k = d) ∨ (k = i ∨ k = j)) :
    Can G L (I ∪ J) ↔ ∃ S ⊆ I ∪ J,
      Ready G I J S L c d ∧ Ready G I J ((I ∪ J) \ S) L i j := by
  constructor
  · rintro ⟨f,p,q⟩
    let S := (I ∪ J).filter fun v => f v = c ∨ f v = d
    have sub : S ⊆ I ∪ J := filter_subset _ _
    refine ⟨S,sub,(readyIff si sj dj sub cd).mpr ⟨f,?_,?_⟩,
      (readyIff si sj dj sdiff_subset ij).mpr ⟨f,?_,?_⟩⟩
    · exact fun _ h => ⟨p _ (sub h),(mem_filter.mp h).2⟩
    · exact fun _ h _ k => q _ (sub h) _ (sub k)
    · intro v h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      exact ⟨p v a,(palette _ a _ (p v a)).resolve_left fun u => b (mem_filter.mpr ⟨a,u⟩)⟩
    exact fun _ h _ k => q _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1
  rintro ⟨S,k,u,v⟩
  have h := combine ((readyIff si sj dj k cd).mp u) ((readyIff si sj dj sdiff_subset ij).mp v) sep
  rwa [union_sdiff_of_subset k] at h

noncomputable def good (I : Finset V) (L : V → ℕ → Prop) (c d : ℕ) := by
  classical
  exact I.filter fun v => L v c ∨ L v d

omit [DecidableEq V] in
theorem goodIff : x ∈ good I L c d ↔ x ∈ I ∧ (L x c ∨ L x d) := by
  classical
  simp [good]

def Trapped (G : SimpleGraph V) (I J : Finset V) (L : V → ℕ → Prop) (i j c d : ℕ) :=
  JamPair G (I \ good I L i j) (good J L c d) L c d

theorem splitTrap (si : Stable G I) (sj : Stable G J) (dj : Disjoint I J)
    (cd : c ≠ d) (ij : i ≠ j)
    (sep : ∀ k : ℕ, k = c ∨ k = d → ¬ (k = i ∨ k = j))
    (valid : ∀ v ∈ I ∪ J, (L v c ∨ L v d) ∨ (L v i ∨ L v j))
    (bad : ¬ Can G L (I ∪ J)) :
    Trapped G I J L i j c d ∨ Trapped G J I L c d i j := by
  by_contra! n
  have go {A B : Finset V} {r s t u : ℕ} (a : Stable G A) (b : Stable G B)
      (h : Disjoint A B) (ne : r ≠ s)
      (l : ∀ v ∈ A, (L v r ∨ L v s) ∨ (L v t ∨ L v u))
      (free : ¬ Trapped G A B L t u r s) :
      Can G (UsePair L r s) ((A \ good A L t u) ∪ good B L r s) := by
    have g : good B L r s ⊆ B := fun _ k => (goodIff.mp k).1
    refine (pairIff ne (fun _ k _ m => a _ (mem_sdiff.mp k).1 _ (mem_sdiff.mp m).1)
      (fun _ k _ m => b _ (g k) _ (g m)) (h.mono sdiff_subset g) ?_).mpr free
    intro v e
    rcases mem_union.mp e with q|q
    · obtain ⟨w,z⟩ := mem_sdiff.mp q
      exact (l _ w).resolve_right (fun y => z (goodIff.mpr ⟨w,y⟩))
    exact (goodIff.mp q).2
  have a := go si sj dj cd (fun v e => valid v (mem_union_left _ e)) n.1
  have b := go sj si dj.symm ij (fun v e => (valid v (mem_union_right _ e)).symm) n.2
  apply bad
  apply shrink (combine a b sep)
  intro v m
  simp only [mem_union,mem_sdiff,goodIff]
  rcases mem_union.mp m with l|l <;> tauto

theorem trappedChain (trap : Trapped G I J L i j c d)
    (wide : ∀ v ∈ I, ¬ (L v i ∨ L v j) → L v c ∧ L v d) :
    ∃ x ∈ I \ good I L i j, ∃ y ∈ I \ good I L i j,
      ReflTransGen (Link G (I \ good I L i j) (good J L c d)) x y ∧
      ∃ u ∈ J, ∃ v ∈ J, u ≠ v ∧ G.Adj x u ∧ G.Adj y v ∧
        L u c ∧ ¬ L u d ∧ L v d ∧ ¬ L v c := by
  obtain ⟨x,a,y,b,f,g,r⟩ := trap
  have h (v) (l : v ∈ I \ good I L i j) : L v c ∧ L v d := by
    obtain ⟨k,m⟩ := mem_sdiff.mp l
    exact wide v k fun n => m (goodIff.mpr ⟨k,n⟩)
  obtain ⟨u,ui,e,s⟩ := f.resolve_left (fun n => n (h x a).1)
  obtain ⟨v,vi,k,t⟩ := g.resolve_left (fun n => n (h y b).2)
  obtain ⟨p,l⟩ := goodIff.mp ui
  obtain ⟨q,m⟩ := goodIff.mp vi
  have ln := l.resolve_right s
  exact ⟨x,a,y,b,r,u,p,v,q,fun w => t (w ▸ ln),e,k,ln,s,m.resolve_left t,t⟩

end E628.PairTest
