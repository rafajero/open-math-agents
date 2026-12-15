import AVLoss
namespace BurrP1.Twin.Spine.Prefix
open Finset SimpleGraph Wide Notch Tier Reach
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L j q R M s : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f g : V → ℕ} {w : V} {P : ℕ → V}
variable {r i top : Fin c} {u : Fin d → Wide.Base c} {y z : Fin d} {p : Fin c → V}
set_option maxHeartbeats 4400000


/-- Only lower requests change price. -/
def cost (r i : Fin c) := if i.val<r.val then fee r.val i.val else Descent.price r i

def below (r : Fin c) (u : Fin d → Wide.Base c) (h : ℕ) :=
  univ.filter fun z => ∃ i, u z=Sum.inl i ∧ cost r i < h

def Ordered (r : Fin c) (u : Fin d → Wide.Base c) :=
  ∀ z i, u z=Sum.inl i → cost r i ≤ (below r u (cost r i)).card

theorem assemble (order : Ordered r u) (b : Line A f r p) (sep : ∀ j, p j≠w) (br : A (p r) w)
    (hw : (tips u).card≤(inc A univ w \ insert w (univ.image p)).card)
    (hp : ∀ z i, u z=Sum.inl i → d≤(inc A univ (p i) \ insert w (univ.image p)).card+cost r i) :
    Trio.FitsHere A r u := by
  let S := univ \ tips u
  let F (z : Fin d) := inc A univ (Sum.elim p (fun _ => w) (u z)) \ insert w (univ.image p)
  let L (z : Fin d) := Sum.elim (cost r) (fun _ => 0) (u z)
  have path (z) (hz : z∈S) : ∃ i, u z=Sum.inl i := by
    cases e : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr a => exact False.elim ((mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  have av (z) (hz : z∈S) : d ≤ (F z).card+L z := by
    obtain ⟨i,eq⟩ := path z hz
    unfold F L;rw [eq];exact hp z i eq
  have cheaper (z) (hz : z∈S) : L z≤(S.filter fun j => L j<L z).card := by
    obtain ⟨i,eq⟩ := path z hz
    have tag : L z=cost r i := by simp [L,eq]
    rw [tag]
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



theorem orderedFit (ori : ∀ x y,A x y → ¬ A y x) (good : Wide.Good A f)
    (full : Rich.Full A m f) (hr : 7≤r.val) (size : c+d=m+2) (arm : r.val+1<c)
    (b : Frame A f r p w) (best : Best A f r p) (lex : Optimal A f r p w)
    (order : Ordered r u) (room : (r.val-1)/2+(tips u).card ≤ d) :
    Trio.FitsHere A r u := by
  have safe := Rich.reserve A (Rich.Full.strong A full)
  let o : Fin c := ⟨0,by have := r.isLt;omega⟩
  let j : Fin c := ⟨1,by omega⟩
  let v : Fin c := ⟨r.val-2,by omega⟩
  let l : Fin c := ⟨r.val-1,by omega⟩
  have E : l.val+1=r.val := by dsimp [l];omega
  have J : v.val+1=l.val := by dsimp [v,l];omega
  have hw := Notch.tip ori good safe (by omega) size b best o j v l rfl rfl J E
    (avoid good (by omega) b best o l rfl E)
  have line : Line A f r p := ⟨b.cap,b.pos,b.mono,b.path⟩

  apply assemble order line b.sep b.br (by omega)
  intro z i e
  unfold cost
  split
  next lo =>
    by_cases hi : r.val≤f (p i)
    · have h := highSlots ori good (by omega) b best (Rich.Full.strong A full) size i lo hi
      exact h.trans (Nat.add_le_add_left (le_max_left _ _) _)
    exact slots ori good full size b lex i (by omega)
  exact Nine.upperLine ori good full hr size arm line best b.br i (by omega)
#print axioms orderedFit

theorem fit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 7≤r.val) (arm : r.val+1<c)
    (order : Ordered r u) (room : (r.val-1)/2+(tips u).card ≤ d) :
    Trio.FitsHere A r u := by
  let m := c+d-2
  have budget : c+d=m+2 := by unfold m;omega
  have ch : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rwa [show 2*(m+1)+2=2*(c+d) by omega]
  obtain ⟨f,good,reach,full⟩ := Rich.fullFork A ori (c:=c+r.val-2) (by omega) (by omega) ch

  obtain ⟨p,w,b,best,lex⟩ := Prefix.select (r:=r) good hr reach
  exact orderedFit ori good full hr budget arm b best lex order room
#print axioms fit
end BurrP1.Twin.Spine.Prefix
