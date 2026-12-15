import BAJump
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


def Single (i : Fin c) (u : Fin d → Wide.Base c) :=
  ∀ z j,u z=Sum.inl j → j.val+1<c → j=i

theorem guard (walk : Walk A w r d p) (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c)
    (tt : (tips u).card=t) (one : Single i u)
    (Q : Finset V) (total : Q.card=t) (tipok : Q⊆inc A univ w \ used w p)
    (rest : d≤((inc A univ (p i) \ used w p) \ Q).card+t+1) : Trio.FitsHere A r u := by
  let L (j : Fin c) := (inc A univ (p j) \ used w p) \ Q
  have last (j : Fin c) (e : j.val+1=c) : d≤(L j).card+t := by
    have := walk.last j e
    have := card_sdiff_add_card_inter (inc A univ (p j) \ used w p) Q
    have : ((inc A univ (p j) \ used w p) ∩ Q).card≤Q.card := card_le_card inter_subset_right
    unfold L;omega
  let F (z : Fin d) := Sum.elim L (fun _ => Q) (u z)
  have get (z) (h : z∉tips u) : ∃ i, u z=Sum.inl i := by
    cases a : u z with
    | inl i => exact ⟨i,rfl⟩
    | inr v => exact False.elim (h (mem_filter.mpr ⟨mem_univ _,a⟩))
  have slots (z) (hz : z∉tips u) : Fintype.card (Fin d) ≤ (F z).card+(tips u).card+1 := by
    obtain ⟨i,e⟩ := get z hz
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,e]]
    by_cases h : i.val+1=c
    · exact (last i h).trans (Nat.le_succ _)
    have := one z i e (by omega)
    rw [this]
    exact rest
  have top : ∃ z, z∉tips u ∧ Fintype.card (Fin d) ≤ (F z).card+(tips u).card := by
    obtain ⟨z,i,e,h⟩ := src
    refine ⟨z,by simp [tips,e],?_⟩
    rw [Fintype.card_fin,tt,show F z=L i by simp [F,e]]
    exact last i h
  obtain ⟨l,li,le⟩ := Side.book F (tips u) Q (total.trans tt.symm) (fun z hz => by
    have := (mem_filter.mp hz).2; simp [F,this]) (fun z hz => by
    obtain ⟨i,e⟩ := get z hz
    rw [show F z=L i by simp [F,e]]
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 b) slots top
  refine ⟨p,w,l,walk.inj,walk.sep,walk.path,walk.br,li,fun z => ?_⟩
  have e := le z
  cases v : u z with
  | inl i =>
    simp only [F,v,Sum.elim_inl] at e
    exact (mem_sdiff.mp e).1
  | inr v' =>
    simp only [F,v,Sum.elim_inr] at e
    exact tipok e

#print axioms guard

variable {g : Fin c → V}

theorem gain (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f r p w) (hr : 1≤r.val)
    (i : Fin c) (hi : r.val+s≤ i.val)
    (few : (inc A univ (p i)).card+1<c+d) :
    2*d+s≤2*(inc A univ (p i) \ used w p).card+1 := by
  obtain ⟨q,cut,cert⟩ := full _ (b.pos i)
  have pos : 0<q := by
    have := cert.1.1.1
    have : (inc A (pool f q) (p i)).card≤(inc A univ (p i)).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    omega
  have count := ArmFree.poolCount ori b i q
  have := cert.2 pos
  have := ArmFree.ranks b cut
  have := Unified.discount b i q
  have := b.cap i
  unfold used
  split at count <;> omega

theorem smallList (ori : ∀ x y,A x y → ¬ A y x) (i : Fin c) (Q : Finset V)
    (qc : Q.card=t)
    (poor : ((inc A univ (p i) \ used w p) \ Q).card+t+1<d) :
    (inc A univ (p i)).card+1<c+d := by
  let I := inc A univ (p i)
  let B := used w p
  have sub : I ∩ B ⊆ B.erase (p i) := by
    intro v h;obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_erase.mpr ⟨by rintro rfl;have e := (mem_filter.mp a).2;exact ori _ _ e e,b⟩
  have := card_le_card sub
  have := card_erase_add_one (show p i∈B from mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  have : B.card≤c+1 := cost w p
  have := card_sdiff_add_card_inter I B
  have := card_sdiff_add_card_inter (I \ B) Q
  have : ((I \ B) ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
  change ((I \ B) \ Q).card+t+1<d at poor
  change I.card+1<c+d
  omega
#print axioms gain
#print axioms smallList

theorem scarce (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<r.val)
    (same : ∀ (i : Fin n) (j : Fin c), i.val=j.val → P i=g j)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t)
    (one : Single i u) (ri : r.val≤ i.val) (sm : i.val+s+1<c)
    (br : ∀ j : Fin n,j.val=r.val+s → A (P j) w)
    (Z : Finset (Fin c)) (zc : Z.card=t) (send : ∀ l∈Z,l.val<s ∧ A (g l) w)
    (x : Fin n) (xe : x.val=i.val+s)
    (no : ¬Trio.FitsHere A r u) :
    ∃ U : Finset V, (∀ a∈U, A a (P x)) ∧
      ∀ y : Fin n,x.val<y.val → y.val≤c → A (P y) (P x) →
      2*(c-1-x.val+d)+s≤2*U.card+1 ∧ ∃ D : Finset V, D.card+t+1<d ∧
      ∀ v∈U, v∈D ∨ ∃ j : Fin n,y.val≤j.val ∧ j.val<y.val+(c-1-i.val) ∧ P j=v := by
  let e := Fin.castLE (by omega : x.val+1≤n)
  let I : Fin (x.val+1) := ⟨x.val,by omega⟩
  let J : Fin (x.val+1) := ⟨R.val,by omega⟩
  have bi := Side.trim (r:=J) b (by omega : x.val+1≤n) rfl (by omega)
  let U := inc A univ (P x) \ used w (P ∘ e)
  refine ⟨U,fun _ a => (mem_filter.mp (mem_sdiff.mp a).1).2,?_⟩
  intro y xy cap arc
  obtain ⟨q,hq,left,right,_⟩ := jump ori full bd b hr rv low i.val ri (by omega) x y xe xy arc
    (by omega) (by omega) br
  let Q := Z.image g
  have pi : Function.Injective P := Function.Injective.of_comp b.base.inj
  let h := Fin.castLE (by omega : c≤n)
  have gi : Function.Injective g := by
    intro a v eq
    exact Fin.ext (congrArg (@Fin.val n) (pi (show P (h a)=P (h v) by rw [same _ a rfl,same _ v rfl,eq])))
  have qc : Q.card=t := (card_image_of_injective _ gi).trans zc
  have stock : Q⊆inc A univ w \ used w q := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
    obtain ⟨lo,edge⟩ := send _ hl
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,fun hv => ?_⟩
    rw [←same (h l) l rfl] at hv
    obtain ⟨a,_,ea⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left (b.sep _))
    have hl' : (h l).val=l.val := rfl
    by_cases ha : a.val≤ i.val
    · let j : Fin n := ⟨a.val+s,by omega⟩
      rw [left a j ha rfl] at ea
      have : a.val+s=l.val := congrArg Fin.val (pi ea)
      omega
    obtain ⟨j,je,eq⟩ := right a (by omega)
    rw [eq] at ea
    have := congrArg Fin.val (pi ea);omega
  let D := (inc A univ (q i) \ used w q) \ Q
  have poor : D.card+t+1<d := lt_of_not_ge (fun a => no (guard hq src tt one Q qc stock a))
  have thin := smallList (p:=q) (w:=w) ori i Q qc poor
  rw [left i x le_rfl xe] at thin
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
    by_cases le : l.val≤ i.val
    · let j : Fin n := ⟨l.val+s,by omega⟩
      rw [left l j le rfl] at eq
      exact False.elim (free j (show l.val+s≤x.val by omega) eq)
    obtain ⟨j,je,ej⟩ := right l (by omega)
    exact .inr ⟨j,by omega,by omega,ej.symm.trans eq⟩
  left
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨by rw [left i x le_rfl xe];exact hv,hit⟩,?_⟩
  intro hq
  obtain ⟨l,hl,e⟩ := mem_image.mp hq
  have := (send _ hl).1
  exact free (h l) (show l.val≤x.val by omega) ((same _ _ rfl).trans e)

#print axioms scarce

end BurrP1.Twin.Spine.Cross
