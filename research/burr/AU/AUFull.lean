import AULocal
namespace BurrP1.Twin.Spine.Secure
open Finset SimpleGraph Wide Notch Tier Reach
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L j q R M s : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f g : V → ℕ} {w : V} {P : ℕ → V}
variable {r i top : Fin c} {u : Fin d → Wide.Base c} {y z : Fin d} {p : Fin c → V}
set_option maxHeartbeats 4400000

theorem assemble (first : First r u) (b : Line A f r p) (sep : ∀ j, p j≠w) (br : A (p r) w)
    (hw : (tips u).card≤(inc A univ w \ insert w (univ.image p)).card)
    (hp : ∀ z i, u z=Sum.inl i → d≤(inc A univ (p i) \ insert w (univ.image p)).card+Descent.price r i) :
    Trio.FitsHere A r u := by
  obtain ⟨_,_,order⟩ := first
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


/-- A failed embedding must defeat every such choice of a ranked frame. -/
theorem failed (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Rich.Full A m f) (hr : 7≤r.val) (size : c+d=m+2) (arm : r.val+1<c)
    (b : Frame A f r p w) (best : Best A f r p) (lex : Nine.LexFive A f r p w)
    (first : First r u) (room : (r.val-1)/2+(tips u).card ≤ d)
    (no : ¬ Trio.FitsHere A r u) :
    ∃ z i, u z=Sum.inl i ∧ i.val+1<r.val ∧ 9≤f (p i) ∧ f (p i)<r.val ∧
      (inc A univ (p i) \ insert w (univ.image p)).card+1<d ∧
      ∃ q, 0<q ∧ q<f (p i) ∧ ∀ n≤c, Tight A f (p i) (segment p w n) q n := by
  have safe := Rich.reserve A (Rich.Full.strong A full)
  let o : Fin c := ⟨0,by omega⟩
  let j : Fin c := ⟨1,by omega⟩
  let v : Fin c := ⟨r.val-2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have E : l.val+1=r.val := by dsimp [l];omega
  have J : v.val+1=l.val := by dsimp [v,l];omega
  have hw := Notch.tip ori good safe (by omega) size b best o j v l rfl rfl J E
    (avoid good (by omega) b best o l rfl E)
  have line : Line A f r p := ⟨b.cap,b.pos,b.mono,b.path⟩
  by_contra h
  apply no
  apply assemble first line b.sep b.br (by omega)
  intro z i e
  by_cases lo : i.val<r.val
  · rw [Descent.price,if_pos lo]
    by_cases low : f (p i)≤7
    · exact lowSlots ori good hr b lex.four full size i low
    by_cases eight : f (p i)=8
    · exact Nine.eightSlots ori good hr b lex full size i eight
    by_cases high : r.val≤f (p i)
    · exact highSlots ori good (by omega) b best (Rich.Full.strong A full) size i lo high
    have ij : i.val+1<r.val := by
      let g (n : ℕ) := if h : n<c then f (p ⟨n,h⟩) else 0
      have st (n k : ℕ) (nk : n<k) (ki : k ≤ i.val) : g n<g k := by
        unfold g
        rw [dif_pos (by omega),dif_pos (by omega)]
        exact b.mono _ _ nk
      have oz : o.val=0 := rfl
      have rise := Descent.gap st o.val i.val (by omega) le_rfl
      simp only [g,dif_pos o.isLt,dif_pos i.isLt,Fin.eta] at rise
      have := b.pos o
      have : o.val=0 := rfl
      omega
    by_contra! bad
    exact h ⟨z,i,e,ij,by omega,by omega,bad,obstruction ori size full b bad⟩
  exact Nine.upperLine ori good full hr size arm line best b.br i (by omega)
#print axioms failed

/-- The residual obstruction has a geometric condition and a lower-rank
    witness. It is necessary for failure, with no sufficiency assertion. -/
theorem residual (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (size : r.val+a+1=c) (hr : 3≤r.val) (first : First r u) (no : ¬ Trio.FitsHere A r u) :
    10≤r.val ∧ r.val+2*(tips u).card<min (2*(a/2)) (2*(d-(tips u).card)) ∧
    Mixed r u ∧ ¬ Sorted r a u ∧
    ∃ f p w, Wide.Good A f ∧ Rich.Full A (c+d-2) f ∧ Frame A f r p w ∧ Best A f r p ∧
      Nine.LexFive A f r p w ∧ ∃ z i, u z=Sum.inl i ∧ i.val+1<r.val ∧ 9≤f (p i) ∧ f (p i)<r.val ∧
        (inc A univ (p i) \ insert w (univ.image p)).card+1<d ∧
        ∃ q, 0<q ∧ q<f (p i) ∧ ∀ n≤c, Tight A f (p i) (segment p w n) q n := by
  have absent : ¬ Range r a u := fun h => no (general ori act chi size hr first h)
  unfold Range at absent
  push Not at absent
  let m := c+d-2
  have budget : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Rich.fullFork A ori (c:=c+r.val-2) (by omega) (by omega) ch
  obtain ⟨p,w,b,best,lex⟩ := Nine.selectLexFive (r:=r) good (by omega) reach
  refine ⟨by omega,absent.2.1,absent.2.2,?_,f,p,w,good,full,b,best,lex,?_⟩
  · exact fun h => no (fitLists ori chi size (by omega) (by omega) (sorted.mpr h))
  exact failed ori good full (by omega) budget (by omega) b best lex first (by omega) no
#print axioms residual

def Covered (r : Fin c) (u : Fin d → Wide.Base c) :=
  DownCut.Covered r u ∨ ∃ a, r.val+a+1=c ∧
    ((3≤r.val ∧ First r u ∧ Range r a u) ∨ (4≤r.val ∧ 2≤a ∧ Sorted r a u))

theorem combined (ori : ∀ x y,A x y → ¬ A y x) (act : Relay.Active A (c+1+d))
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (covered : Covered r u) : Trio.FitsHere A r u := by
  rcases covered with h|⟨a,size,⟨hr,first,scope⟩|⟨hr,arm,s⟩⟩
  · exact DownCut.combined ori act chi h
  · exact general ori act chi size hr first scope
  exact fitLists ori chi size hr arm (sorted.mpr s)
#print axioms combined

def Shape (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    Covered r u ∧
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
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := combined ori act ch covered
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
end BurrP1.Twin.Spine.Secure
