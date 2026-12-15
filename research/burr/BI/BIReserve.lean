import BFJoin
/- BI. Generalização de BGReserve.lateScarce a z emissores depois do pivô. -/
namespace BurrP1.Twin.Spine.Cross
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 5200000

open Nine Reach Rebook
variable {s : ℕ}
variable {R : Fin n} {P : Fin n → V}


variable {g : Fin c → V}

theorem reserveScarce (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : c+(c-r.val-1)≤n)
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (one : Single r u) (sm : r.val+s+1<c)
    (br : ∀ j : Fin n,j.val=r.val+s → A (P j) w)
    (z : ℕ) (Z : Finset (Fin c)) (zc : Z.card=t-z) (send : ∀ l∈Z,l.val<s ∧ A (g l) w)
    (x : Fin n) (xe : x.val=r.val+s)
    (j : Fin c)
    (extra : z ≤ (univ.filter fun l : Fin c => x.val<l.val ∧ l.val≤j.val ∧ A (g l) w).card)
    (late : z ≤ (univ.filter fun l : Fin n => j.val+(c-1-r.val)≤l.val ∧ A (P l) w).card)
    (lo : z≤t)
    (no : ¬Trio.FitsHere A r u) :
    ∃ U : Finset V, (∀ a∈U, A a (P x)) ∧
      ∀ y : Fin n,x.val<y.val → y.val≤c → A (P y) (P x) →
      2*(c-1-x.val+d)+s≤2*U.card+1 ∧ ∃ D : Finset V, D.card+(t-z)+1<d ∧
      ∀ v∈U, v∈D ∨ ∃ j : Fin n,y.val≤j.val ∧ j.val<y.val+(c-1-r.val) ∧ P j=v := by
  let e := Fin.castLE (by omega : x.val+1≤n)
  let I : Fin (x.val+1) := ⟨x.val,by omega⟩
  let J : Fin (x.val+1) := ⟨R.val,by omega⟩
  have bi := Side.trim (r:=J) b (by omega : x.val+1≤n) rfl (by omega)
  let U := inc A univ (P x) \ used w (P ∘ e)
  refine ⟨U,fun _ a => (mem_filter.mp (mem_sdiff.mp a).1).2,?_⟩
  intro y xy cap arc
  obtain ⟨q,hq,left,right,_⟩ := jump ori full bd b hr rv low r.val le_rfl (by omega) x y xe xy arc
    (by omega) (by omega) br
  let Q := Z.image g
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  let h := Fin.castLE (by omega : c≤n)
  have gi : Function.Injective g := by
    intro a v eq
    exact Fin.ext (congrArg (@Fin.val n) (pi (show P (h a)=P (h v) by rw [same _ a rfl,same _ v rfl,eq])))
  have qc : Q.card=t-z := (card_image_of_injective _ gi).trans zc
  have stock : Q⊆inc A univ w \ used w q := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,edge⟩ := send _ hl
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,fun hv => ?_⟩
    rw [←same (h l) l rfl] at hv
    obtain ⟨a,_,ea⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left (b.sep _))
    have hl' : (h l).val=l.val := rfl
    by_cases ha : a.val≤r.val
    · let j : Fin n := ⟨a.val+s,by omega⟩
      rw [left a j ha rfl] at ea
      have : a.val+s=l.val := congrArg Fin.val (pi ea)
      omega
    obtain ⟨j,je,eq⟩ := right a (by omega)
    rw [eq] at ea
    have := congrArg Fin.val (pi ea);omega
  let spare := (inc A univ w \ used w q) \ Q
  have available (l : Fin n) (hi : x.val<l.val)
      (skip : l.val<y.val ∨ y.val+(c-1-r.val)≤l.val) (edge : A (P l) w) : P l∈spare := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,?_⟩,?_⟩
    · intro hv
      obtain ⟨a,_,ea⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left (b.sep _))
      by_cases ha : a.val≤r.val
      · let k : Fin n := ⟨a.val+s,by omega⟩
        rw [left a k ha rfl] at ea
        have : a.val+s=l.val := congrArg Fin.val (pi ea)
        omega
      obtain ⟨k,ke,eq⟩ := right a (by omega)
      rw [eq] at ea
      have := congrArg Fin.val (pi ea)
      omega
    intro hv
    obtain ⟨a,ha,ea⟩ := mem_image.mp hv
    have eq : a.val=l.val := congrArg Fin.val (pi ((same (h a) a rfl).trans ea))
    have := (send _ ha).1
    omega
  have enough : z≤spare.card := by
    by_cases endBefore : y.val≤j.val
    · -- O sufixo acaba antes de j+(c-1-r).
      refine late.trans (card_le_card_of_injOn P ?_ pi.injOn)
      intro l hl
      obtain ⟨bound,edge⟩ := (mem_filter.mp hl).2
      exact available l (by omega) (.inr (by omega)) edge
    -- O salto omite os z emissores de (x,j].
    refine extra.trans (card_le_card_of_injOn g ?_ gi.injOn)
    intro l hl
    obtain ⟨lo,hi,edge⟩ := (mem_filter.mp hl).2
    rw [←same (h l) l rfl] at edge ⊢
    exact available (h l) lo (.inl (show l.val<y.val by omega)) edge
  obtain ⟨Y,ys,yc⟩ := exists_subset_card_eq enough
  have dis : Disjoint Q Y := disjoint_left.mpr fun _ hq hy => (mem_sdiff.mp (ys hy)).2 hq
  have card : (Q ∪ Y).card=t := by rw [card_union_of_disjoint dis];omega
  have ready : Q ∪ Y ⊆ inc A univ w \ used w q :=
    union_subset stock (fun _ hy => (mem_sdiff.mp (ys hy)).1)
  let D := (inc A univ (q r) \ used w q) \ Q
  have poorAll : ((inc A univ (q r) \ used w q) \ (Q ∪ Y)).card+t+1<d :=
    lt_of_not_ge (fun a => no (guard hq src tt one (Q ∪ Y) card ready a))
  have poor : D.card+(t-z)+1<d := by
    rw [Finset.sdiff_union_distrib,← Finset.sdiff_sdiff_left'] at poorAll
    change (D \ Y).card+t+1<d at poorAll
    have bound : D.card≤(D \ Y).card+Y.card := card_le_card_sdiff_add_card
    omega
  have thin := smallList (p:=q) (w:=w) ori r (Q ∪ Y) card poorAll
  rw [left r x le_rfl xe] at thin
  have gain0 := gain (d:=c-1-x.val+d) (s:=s) ori full (by omega) bi
    (show 1≤R.val by omega) I (show R.val+s≤x.val by omega)
    (show (inc A univ (P x)).card+1<x.val+1+(c-1-x.val+d) by omega)
  refine ⟨gain0,D,poor,?_⟩
  intro v hv
  obtain ⟨hv,out⟩ := mem_sdiff.mp hv
  have free (l : Fin n) (a : l.val≤x.val) : P l≠v := by
    intro eq;subst v
    exact out (mem_insert_of_mem (mem_image.mpr ⟨⟨l.val,by omega⟩,mem_univ _,rfl⟩))
  by_cases hit : v∈used w q
  · have ne : v≠w := by intro eq;subst v;exact out (mem_insert_self _ _)
    obtain ⟨l,_,eq⟩ := mem_image.mp ((mem_insert.mp hit).resolve_left ne)
    by_cases le : l.val≤r.val
    · let j : Fin n := ⟨l.val+s,by omega⟩
      rw [left l j le rfl] at eq
      exact False.elim (free j (show l.val+s≤x.val by omega) eq)
    obtain ⟨j,je,ej⟩ := right l (by omega)
    exact .inr ⟨j,by omega,by omega,ej.symm.trans eq⟩
  left
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨by rw [left r x le_rfl xe];exact hv,hit⟩,?_⟩
  intro hq
  obtain ⟨l,hl,e⟩ := mem_image.mp hq
  have := (send _ hl).1
  exact free (h l) (show l.val≤x.val by omega) ((same _ _ rfl).trans e)

#print axioms reserveScarce

end BurrP1.Twin.Spine.Cross
