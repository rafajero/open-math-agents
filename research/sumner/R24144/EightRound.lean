import DoublePairs
import Repeated
open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Seven.Repair
open private markCore highExists from SelectCore
open private fixed room survives from Families
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V]
variable {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

def Certified (key : L → P × Bool) : Prop :=
  ∃ pin, (∀ S, ¬Obstruction key pin S) ∨ ∃ b i j z, i≠j ∧ i≠z ∧ j≠z ∧
    ∀ S, Obstruction key pin S → Fintype.card L-S.card=2 ∧
      (i,b)∈S.image key ∧ (j,b)∈S.image key ∧ (z,b)∈S.image key

theorem selectCertified (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=8) (t : G.IsTournament) (hs : semi G (n-5))
    (cert : Certified key) : ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨pin,h⟩ := cert
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  rcases h with h|⟨b,i,j,z,ij,iz,jz,h⟩
  · obtain ⟨f,root⟩ := rootedCore tree order (by omega) t hs pin.1 v
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! bad
    exact h S (readObstruction G key _ f.property order host (by omega) t hs pin (root ▸ hv) S bad).1
  · obtain ⟨f,root,safe⟩ := markCore tree order (by omega) t hs pin.1 v i j z ij iz jz
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! bad
    obtain ⟨o,tri⟩ := readObstruction G key _ f.property order host (by omega) t hs pin (root ▸ hv) S bad
    obtain ⟨d,hi,hj,hz⟩ := h S o
    exact safe (tri d b i j z ij iz jz hi hj hz)

noncomputable section
open Classical in
def Mate (G : Digraph V) (x y : V) := x ≠ y ∧ ∀ z, z≠x → z≠y → (G.Adj x z ↔ G.Adj z y)

theorem mate_symm (t : G.IsTournament) {x y : V} (h : Mate G x y) : Mate G y x := by
  refine ⟨h.1.symm,fun z zy zx => ?_⟩
  have a := h.2 z zx zy
  have b := t.2 y z zy.symm
  have c := t.2 z x zx
  tauto

open Classical in
theorem mate_card (t : G.IsTournament) (x : V) :
    (univ.filter (Mate G x)).card ≤ 2 := by
  classical
  let A := univ.filter (Mate G x)
  have one (b : Bool) : (A.filter (fun y => decide (G.Adj x y)=b)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra ne
    have a := (mem_filter.mp (mem_filter.mp hy).1).2
    have c := (mem_filter.mp (mem_filter.mp hz).1).2
    have u := a.2 z c.1.symm (Ne.symm ne)
    have v := c.2 y a.1.symm ne
    have eq := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    have same : G.Adj x y ↔ G.Adj x z := by simpa using eq
    have opp := t.2 y z ne
    tauto
  have sum := card_filter_add_card_filter_not (s:=A) (p:=fun y => decide (G.Adj x y)=true)
  have a := one true
  have b := one false
  simp only [Bool.not_eq_true] at sum
  change A.card ≤ 2
  omega

theorem tightNeighbors (K U : Finset V) (p : V) (hp : p ∈ K)
    (R : V → Prop) [DecidablePred R] (irr : ¬ R p)
    (ext : ∀ z, z ∉ K → R z → z ∈ U) (small : U.card ≤ 4)
    (degree : K.card+3 ≤ (univ.filter R).card) :
    univ.filter R = K.erase p ∪ U := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    have r := (mem_filter.mp hz).2
    by_cases k : z∈K
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => irr (e ▸ r),k⟩)
    · exact mem_union_right _ (ext z k r)
  · have a := card_union_le (K.erase p) U
    rw [card_erase_of_mem hp] at a
    have nz := card_pos.mpr ⟨p,hp⟩
    omega

theorem tightMate (K U : Finset V) {x y : V} (ne : x≠y) (hx : x∈K) (hy : y∈K)
    (t : G.IsTournament) (small : U.card≤4) (m : K.card+8=n) (hs : semi G (n-5))
    (a : ∀ z, z∉K → G.Adj x z → z∈U) (b : ∀ z, z∉K → G.Adj z y → z∈U) :
    Mate G x y := by
  classical
  have dx := (hs x).1
  have dy := (hs y).2
  have ex := tightNeighbors K U x hx (G.Adj x) (t.1 x) a small (by omega)
  have ey := tightNeighbors K U y hy (fun z => G.Adj z y) (t.1 y) b small (by omega)
  refine ⟨ne,fun z zx zy => ?_⟩
  have X := Finset.ext_iff.mp ex z
  have Y := Finset.ext_iff.mp ey z
  simp [zx,zy] at X Y
  exact X.trans Y.symm

open Classical in
theorem rootedAvoidMate (tree : IsOrientedTree C) (order : Fintype.card P+8=n)
    (t : G.IsTournament) (hs : semi G (n-5)) (r i j : P) (ij : i≠j) (v : V) :
    ∃ f : Copy C G, f.val r=v ∧ ¬ Mate G (f.val i) (f.val j) := by
  classical
  let link (x y : P) := (x=i ∧ y=j) ∨ (x=j ∧ y=i)
  obtain ⟨f,fi,root,safe⟩ := Sumner.Eight.rootedAvoidPair _ (Fintype.card_pos_iff.mpr ⟨r⟩)
    C rfl tree r G t.1 (n-5) (by omega) hs v link
    (by intro x h; rcases h with ⟨a,b⟩|⟨a,b⟩ <;> grind)
    (by intro x y; dsimp [link]; tauto)
    (by intro x y z a b; rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rcases b with ⟨_,_⟩|⟨_,_⟩ <;> grind)
    (fun x => univ.filter (Mate G x)) (fun x => (mate_card t x).trans (by decide))
    (by intro x y h; exact mem_filter.mpr ⟨mem_univ _,mate_symm t (mem_filter.mp h).2⟩)
  exact ⟨⟨f,fi⟩,root,fun h => safe j i (Or.inr ⟨rfl,rfl⟩) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem selectTriple (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=8) (t : G.IsTournament) (hs : semi G (n-5))
    (pin : P × Bool) (w : 3 ≤ (fiber key pin).card) (x y : P) (xy : x≠y)
    (ix : (x,true) ∈ univ.image key) (iy : (y,false) ∈ univ.image key)
    (nx : (x,true) ≠ pin) (ny : (y,false) ≠ pin) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  obtain ⟨f,root,safe⟩ := rootedAvoidMate tree (by omega) t hs pin.1 x y xy v
  let g := fun p => f.val p
  refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
  by_contra! bad
  obtain ⟨o,_⟩ := readObstruction G key g f.property order host (by omega) t hs pin (by simpa only [g,root] using hv) S bad
  have bound := (room key o).2
  have few := o.few
  have eq := fixed key o (by omega)
  have memx : (x,true)∈S.image key := eq.symm ▸ survives key ix nx
  have memy : (y,false)∈S.image key := eq.symm ▸ survives key iy ny
  let K := used g
  let U := S.biUnion (choices G key g)
  have kc : K.card=Fintype.card P := by
    change (univ.image g).card=_
    rw [card_image_of_injective _ f.property,card_univ]
  have small : U.card≤4 := by change U.card<S.card at bad; omega
  apply safe
  apply tightMate K U (f.property.ne xy) (mem_image_of_mem _ (mem_univ x))
    (mem_image_of_mem _ (mem_univ y)) t small (by omega) hs
  · obtain ⟨l,hl,e⟩ := mem_image.mp (show (x,true)∈S.image key from memx)
    intro z hz a
    apply mem_biUnion.mpr
    exact ⟨l,hl,by simpa [choices,free,e,signed,K,g] using And.intro hz a⟩
  · obtain ⟨l,hl,e⟩ := mem_image.mp (show (y,false)∈S.image key from memy)
    intro z hz a
    apply mem_biUnion.mpr
    exact ⟨l,hl,by simpa [choices,free,e,signed,K,g] using And.intro hz a⟩
end
end Sumner.Repeated
