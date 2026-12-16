import CrossGap
/- Erdős 628 P60. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Cross
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

open E628.SameRow
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable [Fintype V] {Q U : Finset V} {s t : ℕ} {g h : V → ℕ}

def Covers (D : Finset V) (s : ℕ) (P : Finset (Set (V × V))) :=
  ∀ g : V → ℕ, Proper G D g → (D.image g).card ≤ s → trace D g ∈ P

theorem separate (rank : rk G W = s + t) (qw : Q ⊆ W)
    (cap : ∀ D ⊆ Q, G.IsClique (D : Set V) → D.card ≤ t)
    (tq : T ⊆ Q) (cl : G.IsClique (T : Set V)) (st : T.card = t)
    (uq : U ⊆ Q) (su : U.card = t)
    (hf : Proper G (W \ T) h) (hs : ((W \ T).image h).card ≤ s)
    (hg : Proper G (W \ U) g) (gs : ((W \ U).image g).card ≤ s)
    (tr : trace (W \ Q) h = trace (W \ Q) g) : T = U := by
  have out := beyond G (W:=W) cap tq cl st
  have l := loss G qw tq uq cl out hg gs
  have d := traceBound tr.symm out
  obtain ⟨c,e⟩ := allLabels G rank (tq.trans qw) cl st hf hs
  rw [e,c] at d
  have n : (T \ U).card = 0 := by omega
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp n)) (by omega)

/-- Every t-clique in a domain of clique number at most t needs
a different partition of the *same* complement. -/
theorem packing (rank : rk G W = s + t) (ns : ¬ Split G W (s+1) t)
    (qw : Q ⊆ W) (cap : ∀ D ⊆ Q, G.IsClique (D : Set V) → D.card ≤ t)
    (L : Finset (Finset V)) (data : ∀ T ∈ L, T ⊆ Q ∧ G.IsClique (T : Set V) ∧ T.card = t)
    {P : Finset (Set (V × V))} (cov : Covers G (W \ Q) s P) : L.card ≤ P.card := by
  classical
  have per : ∀ T ∈ L, ∃ g : V → ℕ, Proper G (W \ T) g ∧ ((W \ T).image g).card ≤ s := by
    intro T i
    obtain ⟨tq,c,sz⟩ := data T i
    have low := lowOutside G ns (tq.trans qw) (show t ≤ rk G T by rw [clRank G c,sz])
    obtain ⟨g,hg,n⟩ := (color_minimum G (W \ T)).1
    change ((W \ T).image g).card = rk G (W \ T) at n
    exact ⟨g,hg,by omega⟩
  choose! g hg sz using per
  apply card_le_card_of_injOn (fun T => trace (W \ Q) (g T))
  · intro T i
    have sub : W \ Q ⊆ W \ T := sdiff_subset_sdiff (Subset.refl _) (data T i).1
    exact cov _ (fun _ u _ v => hg T i _ (sub u) _ (sub v))
      ((card_le_card (image_subset_image sub)).trans (sz T i))
  intro T i U j tr
  obtain ⟨tq,c,n⟩ := data T i
  exact separate G rank qw cap tq c n (data U j).1 (data U j).2.2
    (hg T i) (sz T i) (hg U j) (sz U j) tr

theorem criterion (rank : rk G W = s + t)
    (qw : Q ⊆ W) (cap : ∀ D ⊆ Q, G.IsClique (D : Set V) → D.card ≤ t)
    (L : Finset (Finset V)) (data : ∀ T ∈ L, T ⊆ Q ∧ G.IsClique (T : Set V) ∧ T.card = t)
    {P : Finset (Set (V × V))} (cov : Covers G (W \ Q) s P) (few : P.card < L.card) :
    Split G W (s+1) t := by
  by_contra ns
  exact few.not_ge (packing G rank ns qw cap L data cov)

#print axioms separate
#print axioms packing
#print axioms criterion
end E628.Cross
