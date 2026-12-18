import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Group transport and splitting, Erdős 743.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Independent auxiliary lemmas. A legal choice of donor rows is an input.
No claim of a proof of the tree packing conjecture.
-/


/-!
A grouped transport certificate for packing trees.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
All selections are physical choices of whole incidence sets.
No existence hypothesis for the choices is discharged here.
-/
namespace E743.Transport
open SimpleGraph Function
variable {V I : Type} [DecidableEq V]

def move (p : Option V) (v : V) : Option V := if p = some v then none else some v

theorem inj (p : Option V) : Injective (move p) := by
  intro x y h
  unfold move at h
  split at h <;> split at h <;> grind

def Arc (G : I → SimpleGraph V) (P : I → Option V) (x v : V) :=
  ∃ i, P i = some x ∧ (G i).Adj x v

structure Legal (G : I → SimpleGraph V) (P : I → Option V) (y : V) : Prop where
  skip : ∀ i x, P i = some x → x ≠ y ∧ ¬ (G i).Adj x y
  distinct : ∀ i j x z v, P i = some x → P j = some z →
    (G i).Adj x v → (G j).Adj z v → i = j

def spare (G : I → SimpleGraph V) (P : I → Option V) (y : V) :
    Option V → Option V → Prop
  | none, none => False
  | none, some v | some v, none => v ≠ y ∧ ¬ ∃ x, Arc G P x v
  | some x, some v => Arc G P x v ∨ Arc G P v x

def topEdge (H : SimpleGraph V) (y : V) : Option V → Option V → Prop
  | none, none => False
  | none, some v | some v, none => v = y
  | some x, some v => H.Adj x v

variable {G : I → SimpleGraph V} {P : I → Option V} {y : V} {H : SimpleGraph V}

structure Old (G : I → SimpleGraph V) (H : SimpleGraph V) : Prop where
  only : ∀ i j x v, (G i).Adj x v → (G j).Adj x v → i = j
  avoid : ∀ i x v, (G i).Adj x v → ¬ H.Adj x v

theorem stays (g : SimpleGraph V) (p : Option V) (x v : V) :
    (g.map (move p)).Adj (some x) (some v) ↔
    g.Adj x v ∧ p ≠ some x ∧ p ≠ some v := by
  rw [map_adj']
  constructor
  · rintro ⟨_,a,b,e,h,k⟩
    unfold move at h k
    split at h <;> split at k <;> grind
  rintro ⟨a,h,k⟩
  exact ⟨by simpa using a.ne,_,_,a,if_neg h,if_neg k⟩

theorem sent (g : SimpleGraph V) (p : Option V) (v : V) :
    (g.map (move p)).Adj none (some v) ↔ ∃ x, p = some x ∧ g.Adj x v := by
  rw [map_adj']
  constructor
  · rintro ⟨_,a,b,e,h,k⟩
    unfold move at h k
    split at h <;> split at k <;> grind
  rintro ⟨x,rfl,e⟩
  exact ⟨by simp,_,_,e,if_pos rfl,if_neg (by simpa using e.ne)⟩

theorem disjointRows (old : Old G H) (l : Legal G P y) (i j : I) (a b : Option V)
    (e : ((G i).map (move (P i))).Adj a b) (f : ((G j).map (move (P j))).Adj a b) :
    i = j := by
  cases a <;> cases b
  · exact (e.ne rfl).elim
  · obtain ⟨x,h,u⟩ := (sent ..).mp e
    obtain ⟨z,k,v⟩ := (sent ..).mp f
    exact l.distinct i j x z _ h k u v
  · obtain ⟨x,h,u⟩ := (sent ..).mp e.symm
    obtain ⟨z,k,v⟩ := (sent ..).mp f.symm
    exact l.distinct i j x z _ h k u v
  exact old.only i j _ _ ((stays ..).mp e).1 ((stays ..).mp f).1

theorem noTop (old : Old G H) (l : Legal G P y) (i : I) (a b : Option V)
    (e : ((G i).map (move (P i))).Adj a b) : ¬ topEdge H y a b := by
  cases a <;> cases b
  · exact (e.ne rfl).elim
  · obtain ⟨x,h,u⟩ := (sent ..).mp e
    intro r
    exact (l.skip i x h).2 (r ▸ u)
  · obtain ⟨x,h,u⟩ := (sent ..).mp e.symm
    intro r
    exact (l.skip i x h).2 (r ▸ u)
  exact old.avoid i _ _ ((stays ..).mp e).1

theorem noNew (old : Old G H) (i : I) (a b : Option V)
    (e : ((G i).map (move (P i))).Adj a b) : ¬ spare G P y a b := by
  cases a <;> cases b
  · exact (e.ne rfl).elim
  · obtain ⟨x,h,u⟩ := (sent ..).mp e
    exact fun r => r.2 ⟨x,i,h,u⟩
  · obtain ⟨x,h,u⟩ := (sent ..).mp e.symm
    exact fun r => r.2 ⟨x,i,h,u⟩
  obtain ⟨g,h,k⟩ := (stays ..).mp e
  rintro (⟨j,p,q⟩ | ⟨j,p,q⟩)
  · exact h ((old.only i j _ _ g q).symm ▸ p)
  exact k ((old.only i j _ _ g q.symm).symm ▸ p)

omit [DecidableEq V] in
theorem newTop (old : Old G H) (a b : Option V)
    (e : spare G P y a b) : ¬ topEdge H y a b := by
  cases a <;> cases b
  · exact e.elim
  · exact e.1
  · exact e.1
  rcases e with ⟨i,_,g⟩ | ⟨i,_,g⟩
  · exact old.avoid i _ _ g
  exact old.avoid i _ _ g.symm

theorem exactRest (old : Old G H) (cover : ∀ x v, x ≠ v → H.Adj x v ∨ ∃ i, (G i).Adj x v)
    (a b : Option V) (ne : a ≠ b) :
    spare G P y a b ↔ ¬ topEdge H y a b ∧ ∀ i, ¬ ((G i).map (move (P i))).Adj a b := by
  constructor
  · exact fun e => ⟨newTop old a b e,fun i f => noNew old i a b f e⟩
  rintro ⟨n,m⟩
  cases a <;> cases b
  · contradiction
  · exact ⟨n,fun ⟨x,i,p,q⟩ => m i ((sent ..).mpr ⟨x,p,q⟩)⟩
  · exact ⟨n,fun ⟨x,i,p,q⟩ => m i ((sent ..).mpr ⟨x,p,q⟩).symm⟩
  case some.some x v =>
    obtain ⟨i,e⟩ := (cover x v (by simpa using ne)).resolve_left n
    by_cases a : P i = some x
    · exact Or.inl ⟨i,a,e⟩
    by_cases b : P i = some v
    · exact Or.inr ⟨i,b,e.symm⟩
    exact (m i ((stays ..).mpr ⟨e,a,b⟩)).elim

def keep (P : I → Option V) (A : V → Prop) [DecidablePred A] (i : I) :=
  match P i with
  | none => none
  | some u => if A u then some u else none

omit [DecidableEq V] in
theorem kept (A : V → Prop) [DecidablePred A] (i : I) (x : V) :
    keep P A i = some x ↔ P i = some x ∧ A x := by
  unfold keep
  cases P i <;> simp
  grind

omit [DecidableEq V] in
theorem restrict (l : Legal G P y) (A : V → Prop) [DecidablePred A] :
    Legal G (keep P A) y := by
  constructor
  · intro i x e
    exact l.skip i x ((kept ..).mp e).1
  intro i j x z v e f
  exact l.distinct i j x z v ((kept ..).mp e).1 ((kept ..).mp f).1

omit [DecidableEq V] in
theorem restrictArcs (A : V → Prop) [DecidablePred A] (x v : V) :
    Arc G (keep P A) x v ↔ Arc G P x v ∧ A x := by
  simp only [Arc,kept]
  grind

/- Removing the outgoing arcs of selected vertices lifts any forest
which was completed using only sources with no original child. -/
omit [DecidableEq V] in
theorem detach (l : Legal G P y) (F : V → V → Prop)
    (sub : ∀ x v, F x v → Arc G P x v)
    (clean : ∀ x v, Arc G P x v → ¬ F x v → ∀ z, ¬ F x z) :
    ∃ Q, Legal G Q y ∧ ∀ x v, Arc G Q x v ↔ F x v := by
  classical
  let A := fun x => ∃ z, F x z
  refine ⟨keep P A,restrict l A,fun x v => ?_⟩
  rw [restrictArcs]
  exact ⟨fun ⟨e,z,h⟩ => Classical.byContradiction fun no => clean x v e no z h,
    fun e => ⟨sub x v e,v,e⟩⟩
end E743.Transport


/- Rooted forest completion by edges from old sinks.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace E743.TransForest
open Finset Relation E743.Transport
variable {W V I : Type}

def Forest (F : W → W → Prop) : Prop :=
  (∀ x y z, F x z → F y z → x = y) ∧
  ∃ d : W → ℕ, ∀ x y, F x y → d x < d y

def Root (F : W → W → Prop) (r : W) := ∀ x, ¬ F x r

def Extension (F A : W → W → Prop) : Prop :=
  (∀ x y, F x y → A x y) ∧
  (∀ x y, A x y → ¬ F x y → ∀ z, ¬ F x z)

noncomputable def area [Fintype W] (A : W → W → Prop) (r : W) : Finset W := by
  classical
  exact univ.filter (ReflTransGen A r)

variable [Fintype W]

theorem inside (A : W → W → Prop) (r x : W) :
    x ∈ area A r ↔ ReflTransGen A r x := by
  classical
  simp [area]

theorem grow {F A : W → W → Prop} {r : W} (f : Forest A) (a : Root A r)
    (sub : Extension F A) (short : (area A r).card < Fintype.card W) :
    ∃ B, Forest B ∧ Root B r ∧ Extension F B ∧ (area A r).card < (area B r).card := by
  classical
  obtain ⟨unique,d,asc⟩ := f
  let U := area A r
  have rU : r ∈ U := (inside ..).mpr .refl
  have closed (x y) (e : A x y) (h : x ∈ U) : y ∈ U :=
    (inside ..).mpr (((inside ..).mp h).tail e)
  obtain ⟨p,hp,maximal⟩ := exists_max_image U d ⟨r,rU⟩
  have sink (v : W) : ¬ A p v := fun e => (asc _ _ e).not_ge (maximal v (closed _ _ e hp))
  have left : (univ \ U).Nonempty := by
    obtain ⟨v,h,k⟩ := exists_mem_notMem_of_card_lt_card
      (show U.card < (univ : Finset W).card by simpa [U])
    exact ⟨v,mem_sdiff.mpr ⟨h,k⟩⟩
  obtain ⟨q,hq,minimal⟩ := exists_min_image (univ \ U) d left
  have out := (mem_sdiff.mp hq).2
  have root (v) : ¬ A v q := by
    intro e
    have ne : v ∉ U := fun h => out (closed v q e h)
    exact (asc _ _ e).not_ge (minimal v (mem_sdiff.mpr ⟨mem_univ _,ne⟩))
  let B := fun x y => A x y ∨ (x = p ∧ y = q)
  have incl : A ≤ B := fun _ _ e => Or.inl e
  have more : U ⊆ area B r := fun x h => (inside ..).mpr
    (ReflTransGen.mono incl _ _ ((inside ..).mp h))
  refine ⟨B,⟨?_,?_⟩,?_,⟨fun x y e => Or.inl (sub.1 x y e),?_⟩,?_⟩
  · intro x y z e k
    rcases e with e | ⟨rfl,rfl⟩ <;> rcases k with k | ⟨h,t⟩
    · exact unique x y z e k
    · exact (root x (t ▸ e)).elim
    · exact (root y k).elim
    · exact h.symm
  · refine ⟨fun x => if x ∈ U then d x else d p+1+d x,?_⟩
    intro x y e
    rcases e with e | ⟨rfl,rfl⟩
    · have := asc x y e
      by_cases h : x ∈ U
      · simpa [h,closed x y e h]
      have k : y ∉ U := by
        intro hy
        obtain ⟨v,t,b⟩ := ((inside ..).mp hy).cases_tail.resolve_left
          (fun eq => a x (eq ▸ e))
        exact h ((unique x v y e b).symm ▸ (inside ..).mpr t)
      simp only [if_neg h,if_neg k]; omega
    simp only [if_pos hp,if_neg out]; omega
  · intro x e
    rcases e with e | ⟨_,k⟩
    · exact a x e
    exact out (k ▸ rU)
  · intro x y e k z h
    rcases e with e | ⟨rfl,_⟩
    · exact sub.2 x y e k z h
    exact sink z (sub.1 _ _ h)
  · have b : B p q := Or.inr ⟨rfl,rfl⟩
    have mem : q ∈ area B r := (inside ..).mpr (((inside ..).mp (more hp)).tail b)
    exact card_lt_card ⟨more,fun small => out (small mem)⟩

theorem connect {F : W → W → Prop} {r : W} (f : Forest F) (a : Root F r) :
    ∃ B, Forest B ∧ Root B r ∧ Extension F B ∧ ∀ x, ReflTransGen B r x := by
  classical
  have step (n : ℕ) (A : W → W → Prop) (g : Forest A) (b : Root A r)
      (e : Extension F A) (lo : Fintype.card W ≤ n + (area A r).card) :
      ∃ B, Forest B ∧ Root B r ∧ Extension F B ∧ ∀ x, ReflTransGen B r x := by
    induction n generalizing A with
    | zero =>
      have full := eq_of_subset_of_card_le (subset_univ (area A r)) (by simpa using lo)
      exact ⟨A,g,b,e,fun x => (inside ..).mp (by rw [full];simp)⟩
    | succ n ih =>
      by_cases small : (area A r).card < Fintype.card W
      · obtain ⟨B,h,k,s,l⟩ := grow g b e small
        exact ih B h k s (by omega)
      exact ih A g b e (by omega)
  exact step (Fintype.card W) F f a ⟨fun _ _ e => e,fun _ _ e t => (t e).elim⟩ (by omega)

def Image (f : W → V) (A : W → W → Prop) (x y : V) :=
  ∃ u v, f u = x ∧ f v = y ∧ A u v

theorem forestReduction (C : (I → SimpleGraph V) → V → (W → V) → Prop) (r : W)
    (available : ∀ B, Forest B → Root B r → (∀ x, ReflTransGen B r x) →
      ∃ G y P, ∃ f : W → V, C G y f ∧ Legal G P y ∧ Function.Injective f ∧
        ∀ x v, Arc G P x v ↔ Image f B x v)
    (F : W → W → Prop) (h : Forest F) (a : Root F r) :
    ∃ G y Q, ∃ f : W → V, C G y f ∧ Legal G Q y ∧ Function.Injective f ∧
      ∀ x v, Arc G Q x v ↔ Image f F x v := by
  obtain ⟨B,b,k,e,all⟩ := connect h a
  obtain ⟨G,y,P,f,c,l,inj,ar⟩ := available B b k all
  have sub : ∀ x v, Image f F x v → Arc G P x v := by
    rintro x v ⟨u,w,rfl,rfl,t⟩
    exact (ar ..).mpr ⟨u,w,rfl,rfl,e.1 _ _ t⟩
  have clean : ∀ x v, Arc G P x v → ¬ Image f F x v → ∀ z, ¬ Image f F x z := by
    intro x v t no z h
    obtain ⟨u,w,rfl,rfl,g⟩ := (ar _ _).mp t
    obtain ⟨i,j,a,_,q⟩ := h
    subst_vars
    have eq := inj a
    subst i
    exact e.2 u w g (fun d => no ⟨u,w,rfl,rfl,d⟩) j q
  obtain ⟨Q,lq,s⟩ := detach l (Image f F) sub clean
  exact ⟨G,y,Q,f,c,lq,inj,s⟩
end E743.TransForest

/- Geometry of a marked split. Rafael Jerônimo de Lima e Silva with Codex.
   The owner of the saved incidence must follow the spanning colour.
   Each side has a Boolean label. The fresh site is none. -/
namespace E743.Split
open SimpleGraph Function E743.Transport
variable {V I : Type} [DecidableEq V]

def site (p : V) (b : Bool) : Option V := if b then none else some p
def seat (p : V) (b : Bool) := move (if b then some p else none)
theorem embed (p : V) (b : Bool) : Injective (seat p b) := inj _
theorem centre (p : V) (b : Bool) : seat p b p = site p b := by
  cases b <;> simp [seat,move,site]
theorem off {p v : V} (h : v ≠ p) (b : Bool) : seat p b v = some v := by
  cases b <;> simp [seat,move,h.symm]
theorem opposite (p : V) (b : Bool) (v : V) : seat p b v ≠ site p (!b) := by
  cases b <;> simp [seat,move,site]
  grind
theorem fixed (G : SimpleGraph V) (p : V) (b : Bool) {v w : V} (a : v ≠ p) (d : w ≠ p) :
    (G.map (seat p b)).Adj (some v) (some w) ↔ G.Adj v w := by
  unfold seat
  rw [stays]
  cases b <;> simp [a.symm,d.symm]
theorem beam (G : SimpleGraph V) (p : V) (b t : Bool) {v : V} (a : v ≠ p) :
    (G.map (seat p b)).Adj (site p t) (some v) ↔ b = t ∧ G.Adj p v := by
  cases b <;> cases t <;> simp [seat,site,stays,sent,a.symm]
theorem bar (G : SimpleGraph V) (p : V) (b : Bool) :
    ¬ (G.map (seat p b)).Adj none (some p) := by
  unfold seat
  rw [sent]
  cases b <;> simp

structure Own (G : I → SimpleGraph V) (c : V → V → I) : Prop where
  colour : ∀ i x v, x ≠ v → ((G i).Adj x v ↔ i = c x v)
variable {G : I → SimpleGraph V} {c : V → V → I} (a : Own G c) (p : V) (b : I → Bool)

include a in
theorem disjoint (i j : I) (x y : Option V)
    (k : ((G i).map (seat p (b i))).Adj x y)
    (l : ((G j).map (seat p (b j))).Adj x y) : i = j := by
  let f : Option V → V := fun w => w.getD p
  have r (t : Bool) (u : V) : f (seat p t u) = u := by
    by_cases eq : u = p
    · subst u
      cases t <;> simp [centre,f,site]
    simp [off eq,f]
  have q (i : I) (h : ((G i).map (seat p (b i))).Adj x y) : i = c (f x) (f y) := by
    obtain ⟨_,u,v,e,rfl,rfl⟩ := (map_adj' ..).mp h
    rw [r,r]
    exact (a.colour i u v e.ne).mp e
  exact (q i k).trans (q j l).symm

include a in
theorem used (t : Bool) {v : V} (n : v ≠ p) :
    (∃ i, ((G i).map (seat p (b i))).Adj (site p t) (some v)) ↔ b (c p v) = t := by
  simp only [beam _ _ _ _ n, a.colour _ _ _ n.symm]
  grind

include a in
theorem restore {u : V} (ne : u ≠ p) (top : I) (follow : b (c p u) = b top) :
    (∀ i, ¬ ((G i).map (seat p (b i))).Adj (site p (!(b top))) (some u)) ∧
    Injective (fun x : Option V => x.elim (site p (!(b top))) (seat p (b top))) := by
  constructor
  · intro i e
    have z := (used a p b _ ne).mp ⟨i,e⟩
    rw [follow] at z
    cases t : b top <;> simp [t] at z
  intro x y e
  cases x <;> cases y
  · rfl
  · exact (opposite _ _ _ e.symm).elim
  · exact (opposite _ _ _ e).elim
  exact congrArg some (embed p (b top) e)

include a in
theorem freeBeam {u v : V} (n : v ≠ p) (t : Bool) :
    ((¬ ∃ i, ((G i).map (seat p (b i))).Adj (site p t) (some v)) ∧
      ¬ (v = u ∧ t = !(b (c p u)))) ↔ v ≠ u ∧ t = !(b (c p v)) := by
  rw [used a p b t n]
  by_cases e : v = u
  · subst v; cases t <;> cases b (c p u) <;> simp
  cases t <;> cases b (c p v) <;> simp [e]

theorem marks (r : I → V) (uniq : Injective r) (p : V) (b : I → Bool)
    (side : Bool) (protectedMark : ∀ i, r i = p → b i = side) :
    Injective (fun i : Option I => i.elim (site p (!side)) (fun k => seat p (b k) (r k))) := by
  have avoid (i : I) : seat p (b i) (r i) ≠ site p (!side) := by
    by_cases t : r i = p
    · rw [protectedMark i t]; exact opposite p side (r i) 
    rw [off t]; cases side <;> simp [site,t]
  intro i j e
  cases i <;> cases j
  · rfl
  · exact (avoid _ e.symm).elim
  · exact (avoid _ e).elim
  case some.some i j =>
    have readback (k : I) : (seat p (b k) (r k)).getD p = r k := by
      by_cases t : r k = p
      · rw [t,centre];cases b k <;> rfl
      rw [off t]; rfl
    exact congrArg some (uniq ((readback i).symm.trans
      ((congrArg (fun a : Option V => a.getD p) e).trans (readback j))))

end E743.Split
