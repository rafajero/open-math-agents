import CoreLists
import SyncFamily
namespace E628.Faces76
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W Q T B C A X U : Finset V} {h b u x y z : V}
variable {P : Finset V → V → ℕ} {F : Finset V → Finset V}
variable {f : V → Fin 5} {S : Finset (Fin 5)} {J L I : Finset (Finset V)} {g : V → ℕ}
open E628.Sync
variable [Fintype V] {c : V → Fin 5} {i : Fin 5}
structure Frame (W Q A C : Finset V) : Prop where
  rank : rk G W = 8
  tri : Target G W 3 Q
  whole : A = common G W Q
  st : Stable G A
  cut : C ∪ A = W \ Q
  dj : Disjoint C A

theorem frame (rank : rk G W = 8) (t : Target G W 3 Q)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4) :
    Frame G W Q (common G W Q) ((W \ Q) \ common G W Q) :=
  ⟨rank,t,rfl,Ink.stable G t.1 t.2.1 t.2.2 cap,sdiff_union_of_subset
    (fun _ m => ((commonMem G).mp m).1),sdiff_disjoint⟩

theorem spectrum (rank : rk G W = 8) (t : Target G W 3 Q)
    (pc : TihanySeparator.Proper G (W \ Q) c) :
    (common G W Q).image c = univ := by
  let v := Fin.val ∘ c
  have hc : Proper G (W \ Q) v := fun _ a _ b e i => pc _ a _ b e (Fin.ext i)
  have sz : ((W \ Q).image v).card ≤ 5 := by
    unfold v
    rw [← image_image]
    exact card_image_le.trans (by simpa using card_le_univ ((W \ Q).image c))
  obtain ⟨a,b⟩ := allLabels G (s:=5) (t:=3) rank t.1 t.2.1 t.2.2 hc sz
  rw [← b] at a
  unfold v at a
  rw [← image_image] at a
  exact eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,Fintype.card_fin]
    exact a.ge.trans
      (card_image_le (s:=(common G W Q).image c) (f:=Fin.val)))

variable (d : Frame G W Q A C) (pc : TihanySeparator.Proper G C c)
include d pc
theorem forced (fit : Fit G C A c) (i : Fin 5) : ∃ y ∈ A, avail G C c y = {i} := by
  by_contra bad
  have a (y) (m : y ∈ A) : ∃ j ∈ avail G C c y, j ≠ i := by
    by_contra! no
    exact bad ⟨y,m,eq_of_subset_of_card_le
      (fun _ n => mem_singleton.mpr (no _ n)) (by rw [card_singleton];exact card_pos.mpr (fit _ m))⟩
  choose! r h k using a
  obtain ⟨l,v,_,u⟩ := paintLeaves G pc d.st d.dj h
  rw [d.cut] at v
  have p := spectrum G d.rank d.tri v
  rw [← d.whole] at p
  obtain ⟨y,m,w⟩ := mem_image.mp (show i ∈ A.image l by rw [p];exact mem_univ _)
  exact k _ m ((u _ m).symm.trans w)

theorem tight (fit : Fit G C A c) (n : A.card = 5) :
    ∃ a : Fin 5 → V, Function.Injective a ∧ univ.image a = A ∧
      ∀ i, avail G C c (a i) = {i} := by
  choose a h k using forced G d pc fit
  have inj : Function.Injective a := by
    intro i j e
    have b := k i
    rw [e,k] at b
    exact (singleton_inj.mp b).symm
  exact ⟨a,inj,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => h i))
    (by rw [card_image_of_injective _ inj,n,card_univ,Fintype.card_fin]),k⟩

omit pc in
theorem coreRank (low : rk G (W \ Q) ≤ 5) : rk G C = 5 := by
  have up := (rmono G (show C ⊆ W \ Q by rw [← d.cut];exact subset_union_left)).trans low
  by_contra ne
  let P := (univ : Finset (Fin 5)).erase 0
  have b : TihanySeparator.rank G C ≤ P.card := by
    change rk G C ≤ _
    have e : P.card = 4 := by simp [P]
    omega
  obtain ⟨c,k,l,_⟩ := TihanySeparator.paint G (by decide) P b
  have a (v : V) : 0 ∈ avail G C c v := (allowed G).mpr fun y m _ e =>
    (mem_erase.mp (l (mem_image_of_mem c m))).1 e.symm
  obtain ⟨y,_,u⟩ := forced G d k (fun v _ => ⟨0,a v⟩) 1
  have h := a y
  rw [u,mem_singleton] at h
  contradiction
#print axioms frame
#print axioms spectrum
#print axioms forced
#print axioms tight
#print axioms coreRank
end E628.Faces76
