import TwoSources
import HighTriangle
open Finset SumnerUniversalTournamentConjecture
namespace SumnerLowDegree.TwoSources
open Degrees HallCut
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {L : Finset W}

/-- At width at most three every ordinary point receives a pair of high-score
source parents missing exactly the same color, from a single copy. -/
theorem pair_over_each_point {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    (three : L.card=3) (P : LeafPlan D L) (s i j : L)
    (cover : ∀ l : L, l=s ∨ l=i ∨ l=j)
    (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j) (different : P.parent i ≠ P.parent j)
    (hs : P.sink s=true) (hi : P.sink i=false) (hj : P.sink j=false)
    (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ y, G.Adj y v → #(out G.Adj (out G.Adj univ v) y) ≤ 3)
    (bad : ¬ HasPinnedSink D G v) (z : V) (zv : G.Adj z v) :
    ∃ q x y, G.Adj v q ∧ x ≠ y ∧
      x ∈ HighTriangle.candidates G v n ∧ y ∈ HighTriangle.candidates G v n ∧
      G.Adj x z ∧ G.Adj y z ∧ inc G.Adj (out G.Adj univ v) x={q} ∧
      inc G.Adj (out G.Adj univ v) y={q} ∧
      n ≤ #(out G.Adj univ x ∩ out G.Adj univ y) := by
  classical
  let Q := out G.Adj univ v
  obtain ⟨f,fi,avoids⟩ := ThreeLeafPin.copy_omitting_one (D:=D) hn ih pat tree host tour three v z four.le
  have ordinary (a) : G.Adj (f a) v := (tour.2 _ _ (avoids a).1).mpr (avoids a).2.1
  let F := coreImage (fun a => f a)
  have incoming (y : V) (yv : G.Adj y v) : ∃ q, G.Adj v q ∧ G.Adj q y := by
    by_contra! all
    have sub : Q ⊆ out G.Adj Q y := by
      intro q h
      have vq := (mem_filter.mp h).2
      have vy : y ≠ v := fun e => tour.1 v (e ▸ yv)
      have ne : y ≠ q := fun e => (tour.2 _ _ vy).mp yv (e ▸ vq)
      exact mem_filter.mpr ⟨h,(tour.2 _ _ ne).mpr (all q vq)⟩
    have := card_le_card sub
    have lim := width y yv
    change Q.card=4 at four
    change #(out G.Adj Q y) ≤ 3 at lim
    omega
  obtain ⟨q,vq,lockI,lockJ⟩ := common_missing_color tour P s i j cover si sj ij hs hi hj
    f fi v ordinary incoming bad
  have qQ : q ∈ Q := mem_filter.mpr ⟨mem_univ _,vq⟩
  have freeQ : Q ⊆ Fᶜ := by
    intro c hc
    apply mem_compl.mpr
    rintro h
    obtain ⟨a,_,e⟩ := mem_image.mp h
    exact (avoids a).2.1 (e ▸ (mem_filter.mp hc).2)
  have freez : z ∈ Fᶜ := by
    apply mem_compl.mpr
    rintro h
    obtain ⟨a,_,eq⟩ := mem_image.mp h
    exact (avoids a).2.2 eq
  have zq : z ≠ q := fun e =>
    (tour.2 _ _ (show z≠v from fun h => tour.1 v (h ▸ zv))).mp zv (e ▸ vq)
  let T := Fᶜ.erase q
  have fsz : F.card = n-3 := by
    change (univ.image (fun a => f a)).card = n-3
    rw [card_image_of_injective _ fi,card_univ,Fintype.card_coe,card_compl,pat,three]
  have tsz : T.card = n := by
    dsimp [T]
    rw [card_erase_of_mem (freeQ qQ),card_compl,host,fsz]
    omega
  have data (a : ↥(Lᶜ)) (lock : inc G.Adj Fᶜ (f a)={q}) :
      T ⊆ out G.Adj univ (f a) ∧ inc G.Adj Q (f a)={q} ∧
      f a ∈ HighTriangle.candidates G v n := by
    have beat (b : V) (bt : b ∈ T) : G.Adj (f a) b := by
      obtain ⟨bq,free⟩ := mem_erase.mp bt
      have ab : f a ≠ b := fun e => mem_compl.mp free (e ▸ mem_image_of_mem _ (mem_univ a))
      apply (tour.2 _ _ ab).mpr
      intro ba
      exact bq (mem_singleton.mp (lock ▸ mem_filter.mpr ⟨free,ba⟩))
    have sub : T ⊆ out G.Adj univ (f a) := fun b h => mem_filter.mpr ⟨mem_univ _,beat b h⟩
    have co : inc G.Adj Q (f a)={q} := by
      ext b
      constructor
      · intro h
        obtain ⟨bQ,ba⟩ := mem_filter.mp h
        rw [←lock]; exact mem_filter.mpr ⟨freeQ bQ,ba⟩
      · intro h
        have bq := mem_singleton.mp h
        have bf : b ∈ inc G.Adj Fᶜ (f a) := lock.symm ▸ h
        obtain ⟨_,bw⟩ := mem_filter.mp bf
        exact mem_filter.mpr ⟨bq ▸ qQ,bw⟩
    have subQ : Q.erase q ⊆ out G.Adj Q (f a) := fun b h =>
      mem_filter.mpr ⟨(mem_erase.mp h).2,beat b (mem_erase.mpr ⟨(mem_erase.mp h).1,freeQ (mem_erase.mp h).2⟩)⟩
    have count := card_le_card subQ
    rw [card_erase_of_mem qQ] at count
    change Q.card=4 at four
    exact ⟨sub,co,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ordinary a⟩,by change 3 ≤ #(out G.Adj Q (f a)); omega,
      tsz ▸ card_le_card sub⟩⟩
  obtain ⟨subI,colI,highI⟩ := data _ lockI
  obtain ⟨subJ,colJ,highJ⟩ := data _ lockJ
  have zz : z ∈ T := mem_erase.mpr ⟨zq,freez⟩
  exact ⟨q,_,_,vq,fun e => different (fi e),highI,highJ,(mem_filter.mp (subI zz)).2,
    (mem_filter.mp (subJ zz)).2,colI,colJ,tsz ▸ card_le_card (subset_inter subI subJ)⟩

omit [Fintype V] in
/-- Two internal predecessors at every vertex force at least five vertices. -/
theorem five_of_paired_domination (tour : G.IsTournament) (S : Finset V) (nonempty : S.Nonempty)
    (pairs : ∀ z ∈ S, ∃ x ∈ S, ∃ y ∈ S, x≠y ∧ G.Adj x z ∧ G.Adj y z) : 5 ≤ S.card := by
  classical
  let H : Digraph V := ⟨fun x y => G.Adj y x⟩
  let _ : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (G.Adj b a))
  have hT : H.IsTournament := Reversal.reverseTour G.Adj tour
  obtain ⟨z,zs,small⟩ := exists_at_most_average hT S nonempty
  obtain ⟨x,xs,y,ys,ne,xz,yz⟩ := pairs z zs
  have sub : ({x,y} : Finset V) ⊆ out H.Adj S z := insert_subset (mem_filter.mpr ⟨xs,xz⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨ys,yz⟩))
  have := card_le_card sub
  rw [card_pair ne] at this
  omega

theorem five_high_of_failure {n : ℕ} (hn : 5 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D)
    (host : Fintype.card V=2*n-2) (tour : G.IsTournament)
    (three : L.card=3) (P : LeafPlan D L) (s i j : L)
    (cover : ∀ l : L, l=s ∨ l=i ∨ l=j)
    (si : s ≠ i) (sj : s ≠ j) (ij : i ≠ j) (different : P.parent i ≠ P.parent j)
    (hs : P.sink s=true) (hi : P.sink i=false) (hj : P.sink j=false)
    (v : V) (four : #(out G.Adj univ v)=4)
    (width : ∀ y, G.Adj y v → #(out G.Adj (out G.Adj univ v) y) ≤ 3)
    (bad : ¬ HasPinnedSink D G v)
    : 5 ≤ (HighTriangle.candidates G v n).card := by
  classical
  let S := HighTriangle.candidates G v n
  have pairs (z) (zv : G.Adj z v) := pair_over_each_point hn ih pat tree host tour three P s i j
    cover si sj ij different hs hi hj v four width bad z zv
  have size := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at size
  obtain ⟨z,zI⟩ := card_pos.mp (show 0 < #(inc G.Adj univ v) by omega)
  obtain ⟨_,x,_,_,_,xS,_,_⟩ := pairs z (mem_filter.mp zI).2
  apply five_of_paired_domination tour S ⟨x,xS⟩
  intro y hy
  have h : y ∈ inc G.Adj univ v := (mem_filter.mp hy).1
  obtain ⟨_,a,b,_,ne,aS,bS,ay,by',_⟩ := pairs y (mem_filter.mp h).2
  exact ⟨a,aS,b,bS,ne,ay,by'⟩

#print axioms five_high_of_failure
#print axioms pair_over_each_point
#print axioms five_of_paired_domination
end SumnerLowDegree.TwoSources
