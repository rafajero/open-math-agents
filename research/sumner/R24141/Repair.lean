import Seven
namespace Sumner.Seven.Repair
variable {V : Type} (R : V → V → Prop)

/-- The three distinct vertices form a cyclic module of the whole tournament. -/
def Bad (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  ((R a b ∧ R b c ∧ R c a) ∨ (R b a ∧ R c b ∧ R a c)) ∧
  ∀ z, z ≠ a → z ≠ b → z ≠ c → ((R z a ↔ R z b) ∧ (R z a ↔ R z c))

/-- Once two minority images are fixed, at most one third image is forbidden. -/
theorem uniqueThird (asym : ∀ x y, R x y → ¬ R y x) {a b c e : V}
    (old : Bad R a b c) (new : Bad R a b e) : c = e := by
  apply Classical.byContradiction
  intro ne
  have hz := (old.2.2.2.2 e new.2.1.symm new.2.2.1.symm (Ne.symm ne)).1
  rcases new.2.2.2.1 with ⟨_,be,ea⟩|⟨_,eb,ae⟩
  · exact asym _ _ be (hz.mp ea)
  · exact asym _ _ ae (hz.mpr eb)

private theorem twoSafe (asym : ∀ x y, R x y → ¬ R y x) {a b x y z : V}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ∃ u v, u≠v ∧ (u=x ∨ u=y ∨ u=z) ∧ (v=x ∨ v=y ∨ v=z) ∧
      ¬ Bad R a b u ∧ ¬ Bad R a b v := by
  classical
  by_cases hx : Bad R a b x
  · exact ⟨y,z,yz,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),
      fun hy => xy (uniqueThird R asym hx hy),fun hz => xz (uniqueThird R asym hx hz)⟩
  by_cases hy : Bad R a b y
  · exact ⟨x,z,xz,Or.inl rfl,Or.inr (Or.inr rfl),hx,fun hz => yz (uniqueThird R asym hy hz)⟩
  exact ⟨x,y,xy,Or.inl rfl,Or.inr (Or.inl rfl),hx,hy⟩

def Step (b : Bool) (x y : V) : Prop := if b then R x y else R y x

private theorem orderPair (t : ∀ x y, x≠y → R x y ∨ R y x)
    (b : Bool) (x y : V) (ne : x≠y) :
    ∃ a c, ((a=x ∧ c=y) ∨ (a=y ∧ c=x)) ∧ Step R b a c := by
  rcases t x y ne with arc|arc <;> cases b <;>
    first | exact ⟨x,y,Or.inl ⟨rfl,rfl⟩,arc⟩ | exact ⟨y,x,Or.inr ⟨rfl,rfl⟩,arc⟩

/-- Two disjoint neighbors on the left and three on the right of a pivot
suffice to realize any outer edge directions and avoid a cyclic module
on the three internal vertices. The four endpoints lie in the supplied pools. -/
theorem safePath (asym : ∀ x y, R x y → ¬ R y x) (tour : ∀ x y, x≠y → R x y ∨ R y x)
    (l r : V → Prop) (dis : ∀ x, l x → ¬ r x) (c : V) (cl : ¬ l c) (cr : ¬ r c)
    (b₀ b₁ b₂ b₃ : Bool) (lc : ∀ x, l x → Step R b₁ x c)
    (rc : ∀ x, r x → Step R b₂ c x)
    (lp : ∃ x y, x≠y ∧ l x ∧ l y)
    (rp : ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ r x ∧ r y ∧ r z) :
    ∃ a b d e, [a,b,c,d,e].Nodup ∧ l a ∧ l b ∧ r d ∧ r e ∧
      Step R b₀ a b ∧ Step R b₁ b c ∧ Step R b₂ c d ∧ Step R b₃ d e ∧ ¬ Bad R b c d := by
  obtain ⟨x,y,xy,lx,ly⟩ := lp
  obtain ⟨a,b,order,ab⟩ := orderPair R tour b₀ x y xy
  have left : a≠b ∧ l a ∧ l b := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨xy,lx,ly⟩
    · exact ⟨xy.symm,ly,lx⟩
  obtain ⟨x,y,z,xy,xz,yz,rx,ry,rz⟩ := rp
  obtain ⟨u,v,uv,hu,hv,su,sv⟩ := twoSafe R asym (a:=b) (b:=c) xy xz yz
  have inR (w) (h : w=x ∨ w=y ∨ w=z) : r w := by
    rcases h with h|h|h <;> subst w <;> assumption
  obtain ⟨d,e,order,de⟩ := orderPair R tour b₃ u v uv
  have right : d≠e ∧ r d ∧ r e ∧ ¬ Bad R b c d := by
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨uv,inR _ hu,inR _ hv,su⟩
    · exact ⟨uv.symm,inR _ hv,inR _ hu,sv⟩
  refine ⟨a,b,d,e,?_,left.2.1,left.2.2,right.2.1,right.2.2.1,ab,lc _ left.2.2,
    rc _ right.2.1,de,right.2.2.2⟩
  have diff {w z} (hl : l w) (hr : r z) : w≠z := fun h => dis w hl (h ▸ hr)
  have nc {w} (hl : l w) : w≠c := fun h => cl (h ▸ hl)
  have cn {w} (hr : r w) : c≠w := fun h => cr (h ▸ hr)
  simp [left.1,right.1,nc left.2.1,nc left.2.2,cn right.2.1,cn right.2.2.1,
    diff left.2.1 right.2.1,diff left.2.1 right.2.2.1,diff left.2.2 right.2.1,diff left.2.2 right.2.2.1]

/-- Vertices of an oriented core tree are ordered with a connected seed first.
The edge predicate at t includes the required orientation to its earlier parent.
A supply of two distinct unused neighbors allows extension avoiding the unique
forbidden third image. All previously embedded seed vertices stay fixed. -/
theorem grow (asym : ∀ x y, R x y → ¬ R y x)
    (N i j k : Nat) (ij : i<j) (jk : j<k) (kn : k<N)
    (parent : Nat → Nat) (prior : ∀ t, 0<t → t<N → parent t<t)
    (edge : Nat → V → V → Prop)
    (s : Nat) (bound : s≤N) (seed : Nat → V)
    (injective : ∀ a<s, ∀ b<s, seed a=seed b → a=b)
    (seedEdge : ∀ t, 0<t → t<s → edge t (seed (parent t)) (seed t))
    (safe : k<s → ¬ Bad R (seed i) (seed j) (seed k))
    (room : ∀ t, s≤t → t<N → ∀ f : Nat → V,
      ∃ x y, x≠y ∧ edge t (f (parent t)) x ∧ edge t (f (parent t)) y ∧
        (∀ a<t, f a ≠ x) ∧ (∀ a<t, f a ≠ y)) :
    ∃ f : Nat → V, (∀ a<s, f a=seed a) ∧
      (∀ a<N, ∀ b<N, f a=f b → a=b) ∧
      (∀ t, 0<t → t<N → edge t (f (parent t)) (f t)) ∧ ¬ Bad R (f i) (f j) (f k) := by
  classical
  let Good (t : Nat) (f : Nat → V) := (∀ a<s, f a=seed a) ∧
      (∀ a<t, ∀ b<t, f a=f b → a=b) ∧
      (∀ a, 0<a → a<t → edge a (f (parent a)) (f a)) ∧ (k<t → ¬ Bad R (f i) (f j) (f k))
  have extend (t : Nat) (st : s≤t) (tn : t<N) (f : Nat → V) (good : Good t f) :
      ∃ g, Good (t+1) g := by
    obtain ⟨agree,inj,edges,ok⟩ := good
    obtain ⟨x,y,xy,ex,ey,fx,fy⟩ := room t st tn f
    have choose : ∃ z, edge t (f (parent t)) z ∧ (∀ a<t, f a ≠ z) ∧
        (k=t → ¬ Bad R (f i) (f j) z) := by
      by_cases h : Bad R (f i) (f j) x
      · exact ⟨y,ey,fy,fun _ bad => xy (uniqueThird R asym h bad)⟩
      · exact ⟨x,ex,fx,fun _ => h⟩
    obtain ⟨z,ez,fz,allowed⟩ := choose
    let g (a : Nat) := if a=t then z else f a
    have old (a) (h : a<t) : g a=f a := if_neg (by omega)
    have last : g t=z := if_pos rfl
    refine ⟨g,(fun a ha => (old a (by omega)).trans (agree a ha)),?_,?_,?_⟩
    · intro a ha b hb eq
      by_cases at' : a=t <;> by_cases bt : b=t
      · omega
      · subst a; rw [last,old b (by omega)] at eq; exact False.elim (fz b (by omega) eq.symm)
      · subst b; rw [last,old a (by omega)] at eq; exact False.elim (fz a (by omega) eq)
      · rw [old a (by omega),old b (by omega)] at eq; exact inj a (by omega) b (by omega) eq
    · intro a pos lim
      have small := prior a pos (by omega)
      rw [old (parent a) (by omega)]
      by_cases eq : a=t
      · subst a; rwa [last]
      · rw [old a (by omega)]; exact edges a pos (by omega)
    · intro kt
      rw [old i (by omega),old j (by omega)]
      by_cases eq : k=t
      · rw [eq,last]; exact allowed eq
      · rw [old k (by omega)]; exact ok (by omega)
  have loop (q : Nat) (lim : s+q≤N) : ∃ f, Good (s+q) f := by
    induction q with
    | zero => exact ⟨seed,fun _ _ => rfl,injective,seedEdge,safe⟩
    | succ q ih =>
      obtain ⟨f,hf⟩ := ih (by omega)
      exact extend (s+q) (by omega) (by omega) f hf
  obtain ⟨f,h⟩ := loop (N-s) (by omega)
  rw [show s+(N-s)=N by omega] at h
  exact ⟨f,h.1,h.2.1,h.2.2.1,h.2.2.2 kn⟩

/-- A genuine degree lower bound supplies the two fresh neighbors required by grow. -/
theorem roomFromDegree {t : Nat} (f : Nat → V) (ok : V → Prop)
    (pool : List V) (nd : pool.Nodup) (large : t+2 ≤ pool.length)
    (valid : ∀ v ∈ pool, ok v) :
    ∃ x y, x≠y ∧ ok x ∧ ok y ∧ (∀ a<t, f a≠x) ∧ (∀ a<t, f a≠y) := by
  classical
  have pick (used : List V) (short : used.length < pool.length) :
      ∃ x ∈ pool, x ∉ used := by
    apply Classical.byContradiction
    intro no
    have sub : pool ⊆ used := by
      intro x hx
      by_cases h : x ∈ used
      · exact h
      · exact False.elim (no ⟨x,hx,h⟩)
    have := nd.length_le_of_subset sub
    omega
  let used := (List.range t).map f
  have len : used.length=t := by simp [used]
  obtain ⟨x,hx,free⟩ := pick used (by omega)
  obtain ⟨y,hy,away⟩ := pick (x::used) (by simp [len]; omega)
  have seen (a : Nat) (ha : a<t) : f a ∈ used :=
    List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩
  exact ⟨x,y,fun e => away (by simp [e]),valid _ hx,valid _ hy,
    fun a ha e => free (e ▸ seen a ha),fun a ha e => away (List.mem_cons_of_mem _ (e ▸ seen a ha))⟩

#print axioms roomFromDegree
#print axioms uniqueThird
#print axioms safePath
#print axioms grow
end Sumner.Seven.Repair
