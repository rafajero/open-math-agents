import AVSlots
namespace BurrP1.Twin.Spine.Unified
open Finset SimpleGraph Wide Notch Tier Reach
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L j q R M s : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f g : V → ℕ} {w : V} {P : ℕ → V}
variable {r i top : Fin c} {u : Fin d → Wide.Base c} {y z : Fin d} {p : Fin c → V}
set_option maxHeartbeats 4400000


/-- One and the same frame supports every original path price.
    There is no restriction on the request list. -/
theorem simultaneous (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 7≤r.val) (arm : r.val+1<c) :
    ∃ f p w, Line A f r p ∧ (∀ j, p j≠w) ∧ A (p r) w ∧
      d ≤ (inc A univ w \ insert w (univ.image p)).card+(r.val-1)/2 ∧
      ∀ i, d≤(inc A univ (p i) \ insert w (univ.image p)).card+Descent.price r i := by
  let m := c+d-2
  have budget : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Unified.fullFork A ori (c:=c+r.val-2) (by omega) (by omega) ch

  obtain ⟨p,w,b,best,lex⟩ := Prefix.select (r:=r) good hr reach
  have original := Unified.original A full
  have size := budget
  have safe := Rich.reserve A (Rich.Full.strong A original)
  let o : Fin c := ⟨0,by have := r.isLt;omega⟩
  let j : Fin c := ⟨1,by omega⟩
  let v : Fin c := ⟨r.val-2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have E : l.val+1=r.val := by dsimp [l];omega
  have J : v.val+1=l.val := by dsimp [v,l];omega
  have hw := Notch.tip ori good safe (by omega) size b best o j v l rfl rfl J E
    (avoid good (by omega) b best o l rfl E)
  have line : Line A f r p := ⟨b.cap,b.pos,b.mono,b.path⟩


  refine ⟨f,p,w,line,b.sep,b.br,hw,fun i => ?_⟩
  by_cases lo : i.val<r.val
  · rw [Descent.price,if_pos lo]
    by_cases hi : r.val≤f (p i)
    · exact highSlots ori good (by omega) b best (Rich.Full.strong A original) size i lo hi
    exact Unified.lowSlots ori good full size b lex i (by omega)
  exact Nine.upperLine ori good original hr size arm line best b.br i (by omega)
#print axioms simultaneous

abbrev Ordered (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∀ z i, u z=Sum.inl i → Descent.price r i ≤ (PathBelow r u (Descent.price r i)).card

theorem assemble (order : Ordered r u) (b : Line A f r p) (sep : ∀ j, p j≠w) (br : A (p r) w)
    (hw : (tips u).card≤(inc A univ w \ insert w (univ.image p)).card)
    (hp : ∀ z i, u z=Sum.inl i → d≤(inc A univ (p i) \ insert w (univ.image p)).card+Descent.price r i) :
    Trio.FitsHere A r u := by
  let S := univ \ tips u
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  let L (z : Fin d) := Sum.elim (Descent.price r) (fun _ => 0) (u z)
  have path (z) (hz : z∈S) : ∃ i, u z=Sum.inl i := by
    cases e : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr a => exact False.elim ((mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  have av (z) (hz : z∈S) : d ≤ (F z).card+L z := by
    obtain ⟨i,eq⟩ := path z hz
    unfold F L;rw [eq];exact hp z i eq
  have cheaper (z) (hz : z∈S) : L z≤(S.filter fun j => L j<L z).card := by
    obtain ⟨i,eq⟩ := path z hz
    have cost : L z=Descent.price r i := by simp [L,eq]
    rw [cost]
    apply (order z i eq).trans
    apply card_le_card
    intro j hj
    obtain ⟨k,e,lt⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,by simpa [L,e] using lt⟩
    simp [tips,e]
  have rest (J : Finset (Fin d)) (dis : Disjoint J S) : J.card ≤ (J.biUnion F).card := by
    have sub : J⊆tips u := by
      intro z hz
      by_contra h
      exact Finset.disjoint_left.mp dis hz (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    by_cases h : J.Nonempty
    · obtain ⟨z,hz⟩ := h
      have eq := (mem_filter.mp (sub hz)).2
      have a : (tips u).card≤(F z).card := by unfold F;rw [eq,Sum.elim_inr];exact hw
      have := card_le_card sub
      exact le_trans (by omega : J.card≤(F z).card) (card_le_card (subset_biUnion_of_mem F hz))
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨l,li,le⟩ := Ascent.restore F S L av cheaper rest
  exact ⟨p,w,l,Function.Injective.of_comp b.inj,sep,b.path,br,li,le⟩
#print axioms assemble



/-- The simultaneous estimate can also be used with no tip requests. -/
theorem fit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 7≤r.val) (arm : r.val+1<c)
    (order : Ordered r u) (room : (tips u).card=0 ∨ (r.val-1)/2+(tips u).card ≤ d) :
    Trio.FitsHere A r u := by
  obtain ⟨f,p,w,line,sep,br,hw,hp⟩ := Unified.simultaneous ori chi hr arm
  exact assemble order line sep br (by omega) (fun _ i _ => hp i)
#print axioms fit

/-- F1, with its original Tier.First predicate and no arm or multiplicity cutoff. -/
theorem F1 (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (first : First r u) :
    Trio.FitsHere A r u := by
  let a := c-r.val-1
  have size : r.val+a+1=c := by unfold a;omega
  by_cases scope : Secure.Range r a u
  · exact Secure.general ori act chi size hr first scope
  unfold Secure.Range at scope
  push Not at scope
  exact fit ori chi (by omega) (by omega) first.2.2 (.inr (by omega))
#print axioms F1

/-- In the original F0 bookkeeping, this is exactly the branch where
    only tip requests remain after removing the deferred prefix. -/
theorem fromPrefix (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ∃ x i, u x=Sum.inl i ∧ i.val+1=c)
    (tip : ∃ y, u y=Sum.inr ()) (S : Finset (Fin d)) (pr : Tier.Prefix r u S)
    (all : ∀ z i, u z=Sum.inl i → z∈S) : Trio.FitsHere A r u :=
  F1 ori act chi hr ⟨src,tip,(Tier.completePath r u S pr).mp all⟩
#print axioms fromPrefix

/-- Transfer the result to a free source whenever cropping gives F1. -/
theorem cropped (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (more : r.val+1<c) (free : Descent.Free u)
    (normalized : ∀ n : ℕ, ∀ eq : c=n+1, ∀ R : Fin n, R.val=r.val → ∀ v : Fin (d+1) → Wide.Base n,
      (∃ i, v 0=Sum.inl i ∧ i.val+1=n) →
      (∀ z : Fin d, Sum.map (Fin.castLE (show n≤c by omega)) id (v z.succ)=u z) → First R v) :
    Trio.FitsHere A r u := by
  apply Notch.crop A r u 0 chi more _ free
  intro n eq R h v ch t rel
  rw [show c+1+d=n+1+(d+1) by omega] at act
  exact F1 ori act ch (by omega) (normalized n eq R h v t rel)
#print axioms cropped

def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    (3≤r.val ∧ Tier.First r u) ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem embed (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := F1 ori act ch covered.1 covered.2
  let g : Wide.Base c → V := Sum.elim p (fun _ => w)
  have gi : Function.Injective g :=
    Thirteen.joinInj pi (fun _ _ _ => Subsingleton.elim _ _) (fun i _ => sep i)
  have gb (x) : g x ∈ insert w (univ.image p) := by
    rcases x with i|z
    · exact mem_insert_of_mem (mem_image_of_mem p (mem_univ i))
    exact mem_insert_self _ _
  have ge : ∀ x y, Wide.Link r x y → E.Adj (g x) (g y) := by
    rintro (j|j) (i|i) a <;> simp only [Wide.Link] at a
    · exact path i j a
    subst j;exact branch
  let f := Sum.elim g l
  have dis (x z) : g x ≠ l z := fun a => (mem_sdiff.mp (gl z)).2 (a ▸ gb x)
  have copy : ∀ x y, Wide.Edge r u x y → E.Adj (f x) (f y) := by
    rintro (i|z) (j|v) a <;> simp only [Wide.Edge] at a
    · exact ge _ _ a
    subst j;exact (mem_filter.mp (mem_sdiff.mp (gl z)).1).2
  exact ⟨f ∘ e,(Thirteen.joinInj gi li dis).comp e.injective,
    fun x y a => sub _ _ (copy _ _ (arcs x y a))⟩

theorem embedDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Shape (rev T)) : ContainsSubdigraph D T := by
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
end BurrP1.Twin.Spine.Unified
