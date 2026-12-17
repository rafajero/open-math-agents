import Hit80
namespace E628.Cuts80
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {Y P C D E F K : Finset V} {a b c d : V} {g : V → Fin 5}

def cut (P E : Finset V) (g : V → Fin 5) (c d : V) :=
  (P \ E).filter (fun v => g v ≠ g c ∧ g v ≠ g d)

theorem bounds (p : TihanySeparator.Proper G (P \ E) g)
    (edge : G.Adj c d) (u : c ∈ P \ E) (v : d ∈ P \ E) :
    rk G (cut P E g c d) ≤ 3 ∧ rk G ((P \ cut P E g c d) \ E) ≤ 2 := by
  have ne := p _ u _ v edge
  constructor
  · have sub : (cut P E g c d).image g ⊆ univ \ {g c,g d} := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have w := (mem_filter.mp hx).2
      simp [w.1,w.2]
    have t := card_le_card sub
    rw [card_sdiff_of_subset (subset_univ _),card_pair ne,card_univ,Fintype.card_fin] at t
    exact le_trans (TihanyCompression.lower G (TihanySeparator.restrict G p
      (show cut P E g c d ⊆ P \ E from filter_subset _ _))) t
  · let R := (P \ cut P E g c d) \ E
    have sub : R ⊆ P \ E := sdiff_subset_sdiff sdiff_subset (Subset.refl _)
    have im : R.image g ⊆ {g c,g d} := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have w := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
      by_contra bad
      simp only [mem_insert,mem_singleton,not_or] at bad
      exact w (mem_filter.mpr ⟨sub hx,bad⟩)
    exact (TihanyCompression.lower G (TihanySeparator.restrict G p sub)).trans
      ((card_le_card im).trans (card_pair ne).le)

theorem inside (p : TihanySeparator.Proper G (P \ {a,b}) g)
    (edge : G.Adj c d) (u : c ∈ P \ {a,b}) (v : d ∈ P \ {a,b})
    (s : D ⊆ P) (hi : 7 ≤ rk G D) :
    rk G (D ∩ cut P {a,b} g c d) = 3 ∧ rk G (D \ cut P {a,b} g c d) = 4 ∧
    ∃ K ⊆ D \ cut P {a,b} g c d, Critical G K 4 := by
  obtain ⟨l,r⟩ := bounds G p edge u v
  let L := cut P {a,b} g c d
  have low : rk G (P \ L) ≤ 4 := by
    by_contra! h
    have z := (oneSide G (Nat.le_of_lt h) r).2.2.2
    exact h.ne z.symm
  obtain ⟨m,n⟩ := exactParts G s (show 3+4 ≤ rk G D from hi) l low
  obtain ⟨K,w,t,_⟩ := E628.CoreIntersection.extract G (X:=D \ L) (I:=∅) (k:=4)
    (by rw [sdiff_empty]; exact n.ge)
  exact ⟨m,n,K,w,t⟩

theorem everyCore (low : rk G ((P \ C) \ {a,b}) ≤ 2)
    (sub : K ⊆ P \ C) (r : 4 ≤ rk G K) (ac : ¬ G.Adj a c) (bd : ¬ G.Adj b d)
    (ab : G.Adj a b) (sep : Disjoint ({a,b} : Finset V) {c,d}) :
    a ∈ K ∧ b ∈ K ∧ rk G (K \ {a,b}) = 2 ∧ 3 ≤ rk G (K \ {c,d}) ∧
    ∀ f : V → Fin 2, TihanySeparator.Proper G (K \ {a,b}) f →
      ∀ i : Fin 2, ∃ z ∈ (K \ {a,b}) \ {c,d}, G.Adj a z ∧ G.Adj b z ∧ f z = i := by
  have h := (rmono G (sdiff_subset_sdiff sub (Subset.refl _))).trans low
  obtain ⟨m,n,j,_⟩ := oneSide G r h
  refine ⟨m,n,j,?_,fun _ p => twin G r ac bd p⟩
  obtain ⟨f,p,_,_⟩ := bit G h ab
  obtain ⟨z,hz,az,bz,_⟩ := twin G r ac bd p 0
  by_contra! small
  exact noTriangle G (Nat.le_of_lt_succ small) ab
    (mem_sdiff.mpr ⟨m,disjoint_left.mp sep (by simp)⟩)
    (mem_sdiff.mpr ⟨n,disjoint_left.mp sep (by simp)⟩)
    (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hz).1).1,(mem_sdiff.mp hz).2⟩) az bz

#print axioms bounds
#print axioms inside
#print axioms everyCore
end E628.Cuts80
