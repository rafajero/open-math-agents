/- Rafael Jerônimo de Lima e Silva and Codex. Initial placements for R2
   (@minimumnz after @davmy). Simultaneous splitting into one new vertex.
   The old injections may overlap. Doubles records opposite leaf copies
   with at most one repeated edge per row. Separation alone does not
   guarantee any upper leaf lists. The last section proves an independent
   list lemma for the disjoint common-root case. -/
namespace Lift743
variable {I X : Type}
def Inj {A C : Type} (f : A → C) := ∀ ⦃a b⦄, f a = f b → a = b

structure Old (I X : Type) where
  used : I → X → Prop
  root : I → X
  edge : I → X → X → Prop
  present : ∀ i, used i (root i)
  symm : ∀ {i x y}, edge i x y → edge i y x
  loop : ∀ {i x y}, edge i x y → x ≠ y
variable (B : Old I X)
def Separate (f : I → X → Option X) : Prop :=
  ∀ i j a b c d, B.edge i a b → B.edge j c d →
    f i a = f j c → f i b = f j d → i = j

def Placed (f : I → X → Option X) (z : I → Option X) : Prop :=
  (∀ i, Inj (f i)) ∧
  (∀ i x, B.used i x → f i x ≠ z i) ∧
  Separate B f ∧
  (∀ i j a b, B.edge j a b → f i (B.root i) = f j a → z i ≠ f j b) ∧
  Inj (fun i => (f i (B.root i), z i))

structure Shift (I X : Type) where
  f : I → X → Option X
  inj : ∀ i, Inj (f i)
  stay : ∀ i x, f i x ≠ none → f i x = some x

variable (s : Shift I X)
def Cover : Prop :=
  ∀ i j a b, i ≠ j → B.edge i a b → B.edge j a b →
  s.f i a = none ∨ s.f i b = none ∨ s.f j a = none ∨ s.f j b = none

def Rays : Prop :=
  ∀ i j a b y, B.edge i a y → B.edge j b y →
    s.f i a = none → s.f j b = none → i = j

theorem stationary {i : I} {a y : X} (e : B.edge i a y) (m : s.f i a = none) :
    s.f i y = some y :=
  s.stay i y (fun h => B.loop e (s.inj i (m.trans h.symm)))

theorem separate_iff : Separate B s.f ↔ Cover B s ∧ Rays B s := by
  constructor
  · intro h
    constructor
    · intro i j a b ne u v
      apply Classical.byContradiction
      intro t
      exact ne (h i j a b a b u v
        ((s.stay i a (fun q => t (.inl q))).trans
          (s.stay j a (fun q => t (.inr (.inr (.inl q))))).symm)
        ((s.stay i b (fun q => t (.inr (.inl q)))).trans
          (s.stay j b (fun q => t (.inr (.inr (.inr q))))).symm))
    · intro i j a b y u v m n
      exact h i j a y b y u v (m.trans n.symm)
        ((stationary B s u m).trans (stationary B s v n).symm)
  · rintro ⟨cov,ray⟩ i j a b c d u v ac bd
    by_cases ma : s.f i a = none
    · have mc := ac.symm.trans ma
      have ed := Option.some.inj ((stationary B s u ma).symm.trans
        (bd.trans (stationary B s v mc)))
      subst d
      exact ray i j a c b u v ma mc
    have mc : s.f j c ≠ none := fun q => ma (ac.trans q)
    have ea := Option.some.inj ((s.stay i a ma).symm.trans (ac.trans (s.stay j c mc)))
    subst c
    by_cases mb : s.f i b = none
    · exact ray i j b d a (B.symm u) (B.symm v) mb (bd.symm.trans mb)
    have md : s.f j d ≠ none := fun q => mb (bd.trans q)
    have ed := Option.some.inj ((s.stay i b mb).symm.trans (bd.trans (s.stay j d md)))
    subst d
    apply Classical.byContradiction
    intro ne
    rcases cov i j a b ne u v with h | h | h | h
    · exact ma h
    · exact mb h
    · exact mc h
    · exact md h

variable {D : Type}
structure Doubles (D : Type) where
  ends : D → X → X → Prop
  symm : ∀ {d x y}, ends d x y → ends d y x
  existsEdge : ∀ d, ∃ x y, ends d x y
  copies : ∀ {d x y}, ends d x y → ∃ i j, i ≠ j ∧ B.edge i x y ∧ B.edge j x y
  marked : ∀ {d x y}, ends d x y → ∃ i, B.edge i x y ∧ ∀ z, B.edge i y z → z = x
  label : ∀ {d e i x y u v}, ends d x y → ends e u v → B.edge i x y → B.edge i u v → d = e
  pair : ∀ {i j x y}, i ≠ j → B.edge i x y → B.edge j x y → ∃ d, ends d x y ∧
    ∀ u v, ends d u v → (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  two : ∀ {i j k x y}, i ≠ j → B.edge i x y → B.edge j x y → B.edge k x y → k = i ∨ k = j

variable (A : Doubles B D)
def Select : Prop := ∃ p : D → X, Inj p ∧ ∀ d, ∃ y, A.ends d (p d) y

theorem necessary (h : Separate B s.f) : Select B A := by
  obtain ⟨cov,ray⟩ := (separate_iff B s).mp h
  have witness (d : D) : ∃ x y i, A.ends d x y ∧ B.edge i y x ∧ s.f i y = none := by
    obtain ⟨x,y,t⟩ := A.existsEdge d
    obtain ⟨i,j,ne,u,v⟩ := A.copies t
    rcases cov i j x y ne u v with m | m | m | m
    · exact ⟨y,x,i,A.symm t,u,m⟩
    · exact ⟨x,y,i,t,B.symm u,m⟩
    · exact ⟨y,x,j,A.symm t,v,m⟩
    · exact ⟨x,y,j,t,B.symm v,m⟩
  let p d := Classical.choose (witness d)
  have hp (d) := Classical.choose_spec (witness d)
  let q d := Classical.choose (hp d)
  have hq (d) := Classical.choose_spec (hp d)
  let r d := Classical.choose (hq d)
  have hr (d) : A.ends d (p d) (q d) ∧ B.edge (r d) (q d) (p d) ∧
      s.f (r d) (q d) = none := Classical.choose_spec (hq d)
  have t (d) := (hr d).1
  have u (d) := (hr d).2.1
  have m (d) := (hr d).2.2
  refine ⟨p,?_,fun d => ⟨q d,t d⟩⟩
  intro d e eq
  have re : r d = r e := ray _ _ _ _ _ (u d) (eq.symm ▸ u e) (m d) (m e)
  exact A.label (t d) (t e) (B.symm (u d)) (re.symm ▸ B.symm (u e))

theorem sufficient (h : Select B A) : ∃ t : Shift I X, Separate B t.f := by
  classical
  obtain ⟨p,inj,hp⟩ := h
  let q d := Classical.choose (hp d)
  have hq (d) : A.ends d (p d) (q d) := Classical.choose_spec (hp d)
  let r d := Classical.choose (A.marked (hq d))
  have hr (d) : B.edge (r d) (p d) (q d) ∧ ∀ z, B.edge (r d) (q d) z → z = p d :=
    Classical.choose_spec (A.marked (hq d))
  have t (d) := (hr d).1
  have leaf (d) := (hr d).2
  let M (i : I) (x : X) := ∃ d, r d = i ∧ q d = x
  let f (i : I) (x : X) := if M i x then (none : Option X) else some x
  have mr : Inj r := by
    intro d e he
    exact A.label (hq d) (hq e) (t d) (he.symm ▸ t e)
  have single {i x y} (a : M i x) (b : M i y) : x = y := by
    obtain ⟨d,rd,rfl⟩ := a
    obtain ⟨e,re,rfl⟩ := b
    exact congrArg q (mr (rd.trans re.symm))
  have fi (i) : Inj (f i) := by
    intro x y hxy
    by_cases hx : M i x
    · by_cases hy : M i y
      · exact single hx hy
      simp [f,hx,hy] at hxy
    by_cases hy : M i y
    · simp [f,hx,hy] at hxy
    simpa [f,hx,hy] using hxy
  have fs (i x) (hn : f i x ≠ none) : f i x = some x := by
    have hm : ¬ M i x := fun m => hn (if_pos m)
    exact if_neg hm
  let g : Shift I X := ⟨f,fi,fs⟩
  refine ⟨g,(separate_iff B g).mpr ⟨?_,?_⟩⟩
  · intro i j x y ne u v
    obtain ⟨d,_,hh⟩ := A.pair ne u v
    have moved : g.f (r d) (q d) = none := if_pos (show M (r d) (q d) from ⟨d,rfl,rfl⟩)
    rcases hh _ _ (hq d) with ⟨ex,ey⟩ | ⟨ex,ey⟩
    · have w : B.edge (r d) x y := by rw [← ex,← ey]; exact t d
      rw [ey] at moved
      rcases A.two ne u v w with ri | rj
      · exact .inr (.inl (ri ▸ moved))
      · exact .inr (.inr (.inr (rj ▸ moved)))
    · have w : B.edge (r d) x y := by rw [← ex,← ey]; exact B.symm (t d)
      rw [ey] at moved
      rcases A.two ne u v w with ri | rj
      · exact .inl (ri ▸ moved)
      · exact .inr (.inr (.inl (rj ▸ moved)))
  · intro i j a b y u v mi mj
    have mi' : M i a := by simpa [g,f] using mi
    have mj' : M j b := by simpa [g,f] using mj
    obtain ⟨d,rfl,rfl⟩ := mi'
    obtain ⟨e,rfl,rfl⟩ := mj'
    exact congrArg r (inj ((leaf d y u).symm.trans (leaf e y v)))

theorem separation (A' : Doubles B D) :
    (∃ t : Shift I X, Separate B t.f) ↔ Select B A' :=
  ⟨fun ⟨t,h⟩ => necessary B t A' h, sufficient B A'⟩

end Lift743

/- Rafael Jerônimo de Lima e Silva (@rafajero) and Codex.
   Erdős 743 R2.H1 (reduction by @minimumnz after @davmy).
   Alternating assignment for a common parent. No hypothesis on degrees
   other than the listed lengths and absence of each row from its own list. -/
namespace Alternate743
variable {I : Type} (L : I → List I)

inductive Order : List I → Prop
| nil : Order []
| cons {i : I} {P : List I} : Order P → i ∉ P → i ∉ L i →
    (L i).Nodup → P.length < (L i).length → Order (i :: P)

structure State (P : List I) (f : I → I) (t : I → Bool → Bool) : Prop where
  inj : ∀ {a b}, f a = f b → a = b
  sur : ∀ x, ∃ a, f a = x
  outside : ∀ x, x ∉ P → f x = x ∨ f x ∈ P
  colors : ∀ d : I → Bool, ∃ c : I → Bool,
    (∀ x, x ∉ P → c x = d x ∧ c (f x) = t x (d x)) ∧
    (∀ x, x ∈ P → f x ∈ L x ∧ c x ≠ c (f x))

variable {L} {P : List I} {f : I → I} {t : I → Bool → Bool}

theorem nextHead (h : State L P f t) {i : I} (ni : i ∉ P)
    (no : i ∉ L i) (nd : (L i).Nodup) (lt : P.length < (L i).length) :
    ∃ j, j ∉ P ∧ j ≠ i ∧ f j ∈ L i := by
  classical
  apply Classical.byContradiction
  intro bad
  have sub : i :: L i ⊆ (i :: P).map f := by
    intro x hx
    obtain ⟨a,rfl⟩ := h.sur x
    apply List.mem_map.mpr
    refine ⟨a,?_,rfl⟩
    apply List.mem_cons.mpr
    by_cases q : a ∈ P
    · exact .inr q
    left
    rcases List.mem_cons.mp hx with hi | hl
    · rcases h.outside a q with e | e
      · exact e.symm.trans hi
      · exact (ni (hi ▸ e)).elim
    exact Classical.byContradiction fun ne => bad ⟨a,q,ne,hl⟩
  have k := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset sub
  simp only [List.length_map,List.length_cons] at k
  exact Nat.not_le_of_gt (Nat.succ_lt_succ lt) k

theorem attach (h : State L P f t) {i j : I} (ni : i ∉ P)
    (nj : j ∉ P) (ne : j ≠ i) (hit : f j ∈ L i) :
    ∃ g u, State L (i :: P) g u := by
  classical
  let a (x : I) := if x = i then j else if x = j then i else x
  have inv (x) : a (a x) = x := by
    by_cases e : x = i
    · simp [a,e,ne]
    by_cases b : x = j
    · simp [a,b,ne]
    simp [a,e,b]
  let u (x : I) (b : Bool) := if x = j then t i (!(t j b)) else t x b
  refine ⟨fun x => f (a x),u,?_,?_,?_,?_⟩
  · intro x y eq
    exact (inv x).symm.trans ((congrArg a (h.inj eq)).trans (inv y))
  · intro x
    obtain ⟨b,hb⟩ := h.sur x
    exact ⟨a b,by rw [inv,hb]⟩
  · intro x hx
    obtain ⟨xi,xp⟩ := List.ne_and_not_mem_of_not_mem_cons hx
    by_cases e : x = j
    · right
      have w : a x = i := by simp [a,e,ne]
      rw [w]
      exact List.mem_cons.mpr (h.outside i ni)
    have w : a x = x := by simp [a,xi,e]
    rw [w]
    exact (h.outside x xp).imp_right fun z => List.mem_cons_of_mem i z
  · intro d
    let b (x : I) := if x = i then !(t j (d j)) else d x
    obtain ⟨c,free,paid⟩ := h.colors b
    refine ⟨c,?_,?_⟩
    · intro x hx
      obtain ⟨xi,xp⟩ := List.ne_and_not_mem_of_not_mem_cons hx
      refine ⟨(free x xp).1.trans (if_neg xi),?_⟩
      by_cases e : x = j
      · subst x
        simpa [a,u,b,ne] using (free i ni).2
      simpa [a,u,b,xi,e] using (free x xp).2
    · intro x hx
      rcases List.mem_cons.mp hx with e | xp
      · subst x
        have diff : c i ≠ c (f j) := by
          rw [(free i ni).1,(free j nj).2]
          simp [b,ne]
        simpa [a] using And.intro hit diff
      have xi : x ≠ i := fun q => ni (q ▸ xp)
      have xj : x ≠ j := fun q => nj (q ▸ xp)
      simpa [a,xi,xj] using paid x xp

theorem build (ord : Order L P) : ∃ g u, State L P g u := by
  induction ord with
  | nil =>
    refine ⟨id,fun _ => id,fun e => e,fun x => ⟨x,rfl⟩,fun _ _ => .inl rfl,?_⟩
    exact fun d => ⟨d,fun _ _ => ⟨rfl,rfl⟩,fun _ h => (List.not_mem_nil h).elim⟩
  | cons _ ni no nd lt ih =>
    obtain ⟨_,_,h⟩ := ih
    obtain ⟨j,nj,ne,hit⟩ := nextHead h ni no nd lt
    exact attach h ni nj ne hit

theorem alternating (ord : Order L P) :
    ∃ (g : I → I) (c : I → Bool), (∀ ⦃i j⦄, g i = g j → i = j) ∧
      (∀ i, i ∉ P → c i = false) ∧
      ∀ i, i ∈ P → g i ∈ L i ∧ c i ≠ c (g i) := by
  obtain ⟨g,_,h⟩ := build ord
  obtain ⟨c,free,paid⟩ := h.colors (fun _ => false)
  exact ⟨g,c,fun _ _ e => h.inj e,fun i a => (free i a).1,paid⟩
end Alternate743
