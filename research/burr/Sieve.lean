import BridgeReduction
namespace BurrP1.Twin.Spine.Sieve
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x) {m s c d r b : ℕ}

include ori in
theorem cutoff (f : V → ℕ) (p : Fin c → V) (w : V)
    (pi : Function.Injective (f ∘ p))
    (bound : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+r-1) (fw : 0 < f w) (wh : f w < 2*r)
    (B : Finset V) (eq : B = insert w (univ.image p))
    (x : V) (hx : x ∈ B) (t : ℕ) (lt : t < f x) (top : t < c+r)
    (need : 2*c ≤ 2*(inc A (pool f t) x ∩ B).card + t + 1) :
    t+2 ≤ 2*r := by
  let I := inc A (pool f t) x ∩ B
  by_contra! h
  have xs : x ∈ B ∩ pool f t := mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,.inr lt⟩⟩
  have sub : insert x I ⊆ B ∩ pool f t := by
    intro z hz
    rcases mem_insert.mp hz with e|u
    · exact e.symm ▸ xs
    obtain ⟨v,l⟩ := mem_inter.mp u
    exact mem_inter.mpr ⟨l,(mem_filter.mp v).1⟩
  have no : x ∉ I := by
    intro u
    have a := (mem_filter.mp (mem_inter.mp u).1).2
    exact ori _ _ a a
  have size := card_le_card sub
  rw [card_insert_of_notMem no] at size
  have nw : w ∉ pool f t := by
    intro e;have := (mem_filter.mp e).2;omega
  have cap : B ∩ pool f t ⊆ (univ.image p) ∩ pool f t := by
    intro z hz
    rw [eq] at hz
    obtain ⟨l,v⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_insert.mp l).resolve_left (by rintro rfl;contradiction),v⟩
  have cap' : (univ.image p ∩ pool f t).card + t ≤ c+r-1 := by
    let T := univ.image p ∩ pool f t
    have incl : T.image f ⊆ Ioo t (c+r) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨a,q⟩ := mem_inter.mp hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      have := bound i
      have := (mem_filter.mp q).2
      exact mem_Ioo.mpr ⟨by omega,by omega⟩
    have inj : Set.InjOn f T := by
      intro x a y b e
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp a).1
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp b).1
      exact congrArg p (pi e)
    have u := card_le_card incl
    rw [card_image_of_injOn inj,Nat.card_Ioo] at u
    change T.card+t ≤ _
    omega
  have := card_le_card cap
  change 2*c ≤ 2*I.card+t+1 at need
  omega
#print axioms cutoff

set_option maxHeartbeats 2200000 in
include ori in
theorem count (f : V → ℕ) (safe : Reserve A m s f) (p : Fin c → V) (w : V)
    (pi : Function.Injective (f ∘ p))
    (bound : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+r-1) (fw : 0 < f w) (wh : f w < 2*r)
    (rc : r < c) (B S U P : Finset V) (eq : B = insert w (univ.image p))
    (sub : S ⊆ B) (ne : S.Nonempty) (ps : P ⊆ B)
    (low : ∀ x ∈ P, f x < r+P.card)
    (free : ∀ x ∈ S, inc A univ x \ B ⊆ U)
    (size : c+U.card+1 ≤ m+2) :
    (S \ P).card + 2*(m+1-c-U.card) ≤ max (r+P.card-1+(r+P.card)%2) (2*r-2*P.card-1) := by
  let Q := if (S \ P).Nonempty then P else (∅ : Finset V)
  let T := S \ Q
  have qs : Q ⊆ B := by unfold Q;split;exact ps;exact empty_subset _
  have ql : ∀ x ∈ Q, f x < r+Q.card := by
    unfold Q;split;exact low;simp
  have tn : T.Nonempty := by
    unfold T Q;split
    · assumption
    simpa using ne
  have ts : (S \ P).card ≤ T.card := by
    apply card_le_card
    exact sdiff_subset_sdiff Subset.rfl (by unfold Q;split;exact Subset.rfl;exact empty_subset _)
  have same : (S \ P).card=T.card ∨ (S \ P).card=0 := by
    by_cases a : (S \ P).Nonempty
    · left;simp [T,Q,a]
    right;rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  have budget := internalBudget A ori T
  have some : ∃ x ∈ T, 2*(inc A T x).card+1 ≤ T.card := by
    by_contra! no
    have h := sum_lt_sum_of_nonempty tn no
    rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] at h
    omega
  obtain ⟨x,hx,l⟩ := some
  have sx := (mem_sdiff.mp hx).1
  have tx : T ⊆ B := sdiff_subset.trans sub
  have hi : 0 < f x ∧ f x < c+r := by
    have u := sub sx
    rw [eq] at u
    rcases mem_insert.mp u with e|a
    · subst x;omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    have := bound i;omega
  obtain ⟨t,_,lt,cnt⟩ := safe x hi.1
  let I := inc A (pool f t) x
  have split := card_sdiff_add_card_inter I B
  have u := card_le_card (show I \ B ⊆ U from
    (sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl).trans (free _ sx))
  change 2*m+1 ≤ 2*I.card+t at cnt
  have up := cutoff A ori f p w pi bound fw wh B eq x (sub sx) t lt (by omega) (by
    change 2*c ≤ 2*(I ∩ B).card+t+1;omega)
  have bs : B.card ≤ c+1 := by
    rw [eq];exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) _)
  have thin : I ∩ B ⊆ (B \ T) ∪ inc A T x := by
    intro y e
    obtain ⟨p,q⟩ := mem_inter.mp e
    by_cases a : y ∈ T
    · exact mem_union_right _ (mem_filter.mpr ⟨a,(mem_filter.mp p).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨q,a⟩)
  have upper := (card_le_card thin).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card tx

  have tpos := card_pos.mpr tn
  by_cases small : t+1 < r+Q.card
  · have qle : Q.card ≤ P.card := by unfold Q;split;exact le_rfl;simp
    have hx : Q.card=P.card ∨ Q.card=0 := by unfold Q;split;exact .inl rfl;exact .inr card_empty
    omega
  have dis : Disjoint (I ∩ B) Q := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    have := (mem_filter.mp (mem_filter.mp (mem_inter.mp hy).1).1).2
    have pos : 0 < f y := by
      have a := qs h
      rw [eq] at a
      rcases mem_insert.mp a with e|e
      · rw [e];exact fw
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact (bound i).1
    have := ql y h;omega
  have incl : (I ∩ B) ∪ Q ⊆ (B \ T) ∪ inc A T x := by
    refine union_subset thin (fun y hy => mem_union_left _ (mem_sdiff.mpr ⟨qs hy,?_⟩))
    exact fun e => (mem_sdiff.mp e).2 hy
  have h := (card_le_card incl).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis] at h
  by_cases a : (S \ P).Nonempty
  · have nQ : Q.card=P.card := by simp [Q,a]
    omega
  rw [not_nonempty_iff_eq_empty.mp a,card_empty]
  have lim := Jump.reserve A ori f safe B (l:=c) (r:=r) bs
    (by rw [eq];exact Wide.capPool f p w pi bound) (by
      intro y hy
      rw [eq] at hy
      rcases mem_insert.mp hy with e|e
      · subst y;omega
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      have := bound i;omega) x (sub sx) (a:=0) (d:=m+2-c) (by omega)
  have := card_le_card (free x sx)
  omega
#print axioms count

def keep (b : ℕ) : Wide.Base c → Prop
  | .inl i => b ≤ i.val
  | .inr _ => True

def Spread (r h : ℕ) (u : Fin d → Wide.Base c) : Prop :=
  ∃ b ≤ c, max (r+b-1+(r+b)%2) (2*r-2*b-1) < ((univ.image u).filter (keep b)).card + 2*h

theorem simple (pos : 0 < r) (u : Fin d → Wide.Base c) (rc : r < c) (h : ℕ)
    (many : 2*r-r/3 ≤ (univ.image u).card+2*h) : Spread r h u := by
  let b := r/3
  refine ⟨b,by unfold b;omega,?_⟩
  let j (i : Fin b) : Wide.Base c := .inl ⟨i.val,by unfold b at i;omega⟩
  have sub : univ.image u ⊆ (univ.image u).filter (keep b) ∪ univ.image j := by
    intro x hx
    by_cases k : keep b x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,k⟩)
    cases x with
    | inr t => exact (k trivial).elim
    | inl i =>
      simp only [keep] at k
      exact mem_union_right _ (mem_image.mpr ⟨⟨i.val,by omega⟩,mem_univ _,rfl⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have sz : (univ.image j).card ≤ b := card_image_le.trans (by simp)
  have bb : b=r/3 := rfl
  omega
#print axioms simple
set_option maxHeartbeats 1200000 in
include ori in
theorem fill {h : ℕ} (f : V → ℕ) (safe : Reserve A m s f) (p : Fin c → V) (w : V)
    (pi : Function.Injective (f ∘ p)) (sep : ∀ i, p i ≠ w)
    (bound : ∀ i, 0 < f (p i) ∧ f (p i) ≤ c+r-1) (fw : 0 < f w) (rw1 : f w < 2*r) (rc : r < c)
    (rank : ∀ i, f (p i) ≤ r+i.val)
    (u : Fin d → Wide.Base c) (size : c+d+h ≤ m+2)
    (spread : Spread r h u) :
    ∃ l : Fin d → V, Function.Injective l ∧
      ∀ z, l z ∈ inc A univ (Sum.elim p (fun _ : Unit => w) (u z)) \ insert w (univ.image p) := by
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj (Function.Injective.of_comp pi) (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  let B := insert w (univ.image p)
  have bs : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  obtain ⟨b,bc,many⟩ := spread
  let j (i : Fin b) : Fin c := ⟨i.val,by omega⟩
  let P := univ.image (p ∘ j)
  have ji : Function.Injective j := fun _ _ e => Fin.ext (congrArg (@Fin.val c) e)
  have num : P.card=b := by
    unfold P
    rw [card_image_of_injective _ ((Function.Injective.of_comp pi).comp ji)]
    simp
  have ps : P ⊆ B := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_insert_of_mem (mem_image_of_mem p (mem_univ _))
  have low (x) (hx : x ∈ P) : f x < r+P.card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [num]
    exact (rank (j i)).trans_lt (Nat.add_lt_add_left i.isLt _)
  let L := fun z => inc A univ (g (u z)) \ B
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro J
  by_cases n : J.Nonempty
  · let S := (J.image u).image g
    have sub : S ⊆ B := by
      intro x a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      rcases i with i|i
      · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
      exact mem_insert_self _ _
    have free (x) (a : x ∈ S) : inc A univ x \ B ⊆ J.biUnion L := by
      obtain ⟨i,b,rfl⟩ := mem_image.mp a
      obtain ⟨z,hz,rfl⟩ := mem_image.mp b
      exact fun _ e => mem_biUnion.mpr ⟨z,hz,e⟩
    by_contra! bad
    have lim : J.card ≤ d := by simpa using card_le_univ J
    have cnt := count A ori f safe p w pi bound fw rw1 rc B S (J.biUnion L) P rfl sub
      ((n.image u).image g) ps low free (by omega)
    rw [num] at cnt
    let X := (J.image u).filter (keep b)
    have incl : X.image g ⊆ S \ P := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨a,v⟩ := mem_filter.mp hi
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ a,fun e => ?_⟩
      obtain ⟨z,_,eq⟩ := mem_image.mp e
      have hh : Sum.inl (j z)=i := gi eq
      subst i
      exact (Nat.not_le.mpr z.isLt) v
    have ct := card_le_card incl
    rw [card_image_of_injective _ gi] at ct
    have cov : (univ.image u).filter (keep b) ⊆ X ∪ (univ \ J).image u := by
      intro i a
      obtain ⟨a,hk⟩ := mem_filter.mp a
      obtain ⟨z,b,rfl⟩ := mem_image.mp a
      by_cases x : z ∈ J
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_image_of_mem _ x,hk⟩)
      exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨b,x⟩))
    have := (card_le_card cov).trans (card_union_le _ _)
    have : ((univ \ J).image u).card ≤ (univ \ J).card := card_image_le
    have := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at this
    omega
  simp [not_nonempty_iff_eq_empty.mp n]
#print axioms fill
end BurrP1.Twin.Spine.Sieve
namespace BurrP1.Twin.Spine.Sieve
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {k h : ℕ}
def Shape (h : ℕ) (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    0 < r.val ∧ (d=0 ∨ Spread r.val h u) ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2+2*h : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape h T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,pos,spread,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,eq⟩ := Density.pruneHost D
  let m := c+d+h-2
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [eq,show 2*(m+1)+2 = 2*k-2+2*h by unfold m;omega];exact chi
  obtain ⟨s,F,ok,reach⟩ := longFork E.Adj ori (c:=c+r.val-1) (by omega) (by unfold m;omega) ch
  obtain ⟨p,w,pi,sep,path,branch,bd,fw,tw,_⟩ := Jump.forkTrace E.Adj ok.path r pos reach
  let B := insert w (univ.image p)
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj (Function.Injective.of_comp pi) (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ B := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  obtain ⟨l,li,gl⟩ : ∃ l : Fin d → V, Function.Injective l ∧ ∀ z, l z ∈ inc E.Adj univ (g (u z)) \ B := by
    rcases spread with empty|many
    · subst d;exact ⟨Fin.elim0,fun z => Fin.elim0 z,fun z => Fin.elim0 z⟩
    exact fill E.Adj ori F ok.safe p w pi sep (fun i => ⟨(bd i).1,(bd i).2.1.trans (by omega)⟩) fw tw r.isLt (fun i => by rw [Nat.add_comm];exact (bd i).2.1) u (h:=h) (by unfold m;omega) many
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Wide.Edge r u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Wide.Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2+2*h : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape h (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := embed (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms embed
#print axioms embedDual

theorem reduce (rest : ∀ (k : ℕ), 2 ≤ k → ∀ (W : Type) [Fintype W] (D : Digraph W),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (∃ u v w, T.Adj u v ∧ T.Adj v w) → ¬ Thirteen.Hub T →
      ¬ Fits T → ¬ Fits (rev T) → ¬ AllLoads T → ¬ AllLoads (rev T) →
      ¬ Fork.Shape T → ¬ Fork.Shape (rev T) →
      ¬ Third.Shape T → ¬ Third.Shape (rev T) →
      ¬ Wide.Shape 0 T → ¬ Wide.Shape 0 (rev T) →
      ¬ Jump.Shape T → ¬ Jump.Shape (rev T) →
      ¬ JumpSource.Shape T → ¬ JumpSource.Shape (rev T) →
      ¬ Arm.Shape 0 T → ¬ Arm.Shape 0 (rev T) →
      ¬ Arm.Mixed T → ¬ Arm.Mixed (rev T) →
      ¬ Relay.Mixed T → ¬ Relay.Mixed (rev T) →
      ¬ Drift.Covered T → ¬ Drift.Covered (rev T) →
      ¬ Crook.Covered T → ¬ Crook.Covered (rev T) →
      ¬ Bridge.Covered T → ¬ Bridge.Covered (rev T) →
      ¬ Shape 0 T → ¬ Shape 0 (rev T) → ContainsSubdigraph D T) :
    type_of% @OMA.S_opg_oriented_trees_in_n_chromatic_digraphs.main := by
  apply Bridge.reduce
  intro k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn
  by_cases x : Shape 0 T
  · exact embed D hk (by simpa using chi) T x
  by_cases y : Shape 0 (rev T)
  · exact embedDual D hk (by simpa using chi) T y
  exact @rest k hk W inst D chi T tree mixed far f g a b r t u v z w o q aa bb cc dd ee ff gg hh ii jj kk ll mm nn x y


#print axioms reduce
end BurrP1.Twin.Spine.Sieve
