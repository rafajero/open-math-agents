import BECount
namespace BurrP1.Twin.Spine.ArcBand
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook Cross
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


theorem bonus (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (src : ¬ ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (one : Sites r i u) (pay : budget i u 6) : Trio.FitsHere A r u := by
  by_cases easy : c≤r.val+1
  · exact Chord.fit A ori r hr u chi (by unfold Chord.eligible;omega)
  by_cases endi : i.val+2≥c
  · apply Rebate.near ori chi hr
    intro z j hz _
    by_cases e : j.val+1=c
    · omega
    rcases one z j hz (by omega) with h|⟨h,_⟩ <;> omega
  apply Notch.crop A r u 0 chi (by omega) _ (fun z i e h => src ⟨z,i,e,h⟩)
  intro n eq R he v ch first same
  have le := ArmFree.cropCount eq first same
  have ge : (tips u).card≤(tips v).card := by
    rw [←card_image_of_injective _ (Fin.succ_injective d)]
    apply card_le_card
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have a := same y
    rw [(mem_filter.mp hy).2] at a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases e : v y.succ with
    | inl i => rw [e] at a;contradiction
    | inr z => rfl
  obtain ⟨j,h,l⟩ := first
  let I : Fin n := ⟨min i.val (n-1),by omega⟩
  have iv : I.val=min i.val (n-1) := rfl
  have tc : (tips u).card≤d := by simpa using card_le_univ (tips u)
  apply countFit (r:=R) (u:=v) (i:=I) ori ch (by omega) ⟨0,j,h,l⟩
  · intro z k hz non
    cases z using Fin.cases with
    | zero =>
      rw [h] at hz
      have := Sum.inl.inj hz
      omega
    | succ y =>
      have z := same y
      rw [hz,Sum.map_inl] at z
      have p := one y _ z.symm (by simp only [Fin.val_castLE];omega)
      rcases p with eq|⟨late,cover⟩
      · left
        apply Fin.ext
        have t0 := congrArg Fin.val eq
        simp only [Fin.val_castLE] at t0
        omega
      simp only [Fin.val_castLE] at late cover
      right;constructor <;> omega
  have small : copies v I ≤ copies u i := by
    unfold copies
    have sz := card_image_of_injective (univ.filter fun z => u z=Sum.inl i) (Fin.succ_injective d)
    rw [←sz]
    apply card_le_card
    intro y hy
    have hy := (mem_filter.mp hy).2
    cases y using Fin.cases with
    | zero =>
      rw [h] at hy
      have := Sum.inl.inj hy
      omega
    | succ z =>
      refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      have e := same z
      rw [hy,Sum.map_inl] at e
      rw [←e]
      congr 1
      apply Fin.ext
      simp only [Fin.val_castLE]
      omega
  unfold budget at pay ⊢
  dsimp only at pay ⊢
  omega
#print axioms ArcBand.bonus

def Extra (r : Fin c) (u : Fin d → Wide.Base c) :=
  ArcBand.Covered r u ∨ ∃ i, Sites r i u ∧
    budget i u (if ∃ z j,u z=Sum.inl j ∧ j.val+1=c then 0 else 6)

theorem bigFit (ori : ∀ x y,A x y → ¬ A y x)
    (chi : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber)
    (hr : 3≤r.val) (rg : ArcBand.Extra r u) : Trio.FitsHere A r u := by
  rcases rg with h|⟨i,one,cost⟩
  · exact ArcBand.fit ori chi hr h
  split_ifs at cost with src
  · exact countFit ori chi hr src one cost
  exact bonus ori chi hr src one cost
#print axioms bigFit

theorem sixIff {b c t : ℕ} (bt : 3≤b) (lo : 19≤t) (hi : t≤24)
    (r : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+t+4)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c) :
    BridgeRank.Range r u ↔ b≤14*t+85 ∨ b=14*t+87 ∨ b=14*t+88 := by
  constructor
  · intro ok
    by_contra no
    exact Packing.gap lo hi (by omega) r rv sz u tt z ez ok
  intro small
  exact (Packing.six bt lo hi small r rv sz u tt z ez src).2
#print axioms sixIff

theorem sixCovered {b c t : ℕ} (bt : 3≤b) (lo : 19≤t) (hi : t≤24)
    (r : Fin c)
    (rv : r.val=2*b+1) (sz : c=r.val+b+t+4)
    (u : Fin (t+2) → Wide.Base c) (tt : (tips u).card=t)
    (z : Fin (t+2)) (ez : u z=Sum.inl r) (src : ∃ y j,u y=Sum.inl j ∧ j.val+1=c)
    (small : b≤14*t+85 ∨ b=14*t+87 ∨ b=14*t+88) : ArcBand.Covered r u :=
  .inl (.inr ⟨src,Packing.six bt lo hi small r rv sz u tt z ez src⟩)
#print axioms sixCovered

def General (T : Digraph (Fin k)) :=
  ∃ c d : ℕ, ∃ e : Fin k ≃ (Wide.Base c ⊕ Fin d), ∃ u : Fin d → Wide.Base c, ∃ r : Fin c,
    (3≤r.val ∧ ArcBand.Extra r u) ∧
      ∀ x y, T.Adj x y → Wide.Edge r u (e x) (e y)

set_option maxHeartbeats 1800000 in
theorem universal (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : ArcBand.General T) : ContainsSubdigraph D T := by
  obtain ⟨c,d,e,u,r,covered,arcs⟩ := shape
  have sz : k = c+1+d := by simpa [Wide.Base] using Fintype.card_congr e
  obtain ⟨E,ori,sub,hch,act⟩ := Relay.critical D hk chi
  rw [sz] at act
  have ch : ((2*(c+d) : ℕ) : ℕ∞) ≤ (fromRel E.Adj).chromaticNumber := by
    rw [show 2*(c+d)=2*k-2 by omega];exact hch
  obtain ⟨p,w,l,pi,sep,path,branch,li,gl⟩ := ArcBand.bigFit ori ch covered.1 covered.2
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

theorem universalDual (D : Digraph V) (hk : 2 ≤ k)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : ArcBand.General (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := ArcBand.universal (rev D) hk chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms ArcBand.universal
#print axioms universalDual


end BurrP1.Twin.Spine.ArcBand
