import TinyPath
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Short Sumner.Round49
open private highExists from SelectCore
open private splitCount tour from CopyHall
namespace Sumner.Round54
variable {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
private theorem supply : SixSupply := fun A _ t b => Routes.finiteRoute A t b

private def Route (G : Digraph V) (H : Finset V) (k : ℕ) (b : ℕ → Bool) (g : ℕ → V) :=
  (∀ i<k, g i∈H) ∧ (∀ i<k, ∀ j<k, g i=g j → i=j) ∧
    ∀ i, i+1<k → step G (b i) (g i) (g (i+1))

private theorem tailSmall (t : G.IsTournament) (m : ℕ) (lo : 5≤m) (hi : m≤6)
    (H : Finset V) (sz : m≤H.card) (b : ℕ → Bool) : ∃ g, Route G H (m-1) b g := by
  by_cases h : m=5
  · obtain ⟨g,a,c,e⟩ := tailFour t H (by omega) b
    exact ⟨g,fun _ i => a _ (by omega),fun _ i _ j => c _ (by omega) _ (by omega),fun _ i => e _ (by omega)⟩
  · obtain ⟨g,a,c,e⟩ := tailSix supply t H (by omega) b
    exact ⟨g,fun _ i => a _ (by omega),fun _ i _ j => c _ (by omega) _ (by omega),fun _ i => e _ (by omega)⟩

private theorem reserve (t : G.IsTournament) (m : ℕ) (lo : 5≤m) (hi : m≤6)
    (H : Finset V) (sz : 9≤H.card) (b : ℕ → Bool) :
    ∃ g, Route G H (m-1) b g ∧ ∃ u∈H, ∃ v∈H, u≠v ∧
      (∀ i<m-1, g i≠u ∧ g i≠v) ∧ G.Adj u (g (m-2)) ∧ G.Adj v (g (m-2)) := by
  classical
  obtain ⟨A,sub,szA⟩ := exists_subset_card_eq sz
  obtain ⟨R,sR,cR,hit⟩ := dominateNine (tour t false) A szA
  have rem : 6≤(A\R).card := by rw [card_sdiff_of_subset sR,szA]; omega
  let bits := fun i => if i=m-2 then false else b i
  obtain ⟨g,mem,inj,ed⟩ := tailSix supply t _ rem bits
  obtain ⟨v,hv,ev⟩ := hit (g (m-2)) (mem _ (by omega))
  have e := ed (m-2) (by omega)
  have pos : m-2+1=m-1 := by omega
  have into : ∀ i<6, g i∈H := fun i h => sub (mem_sdiff.mp (mem i h)).1
  refine ⟨g,⟨fun i h => into i (by omega), fun i h j k => inj i (by omega) j (by omega),?_⟩,
    g (m-1),into _ (by omega),v,sub (sR hv),?_,?_,?_,?_⟩
  · intro i h
    simpa [bits,show i≠m-2 by omega] using ed i (by omega)
  · intro eq
    exact (mem_sdiff.mp (mem (m-1) (by omega))).2 (eq ▸ hv)
  · intro i ih
    exact ⟨fun eq => (show i≠m-1 by omega) (inj i (by omega) _ (by omega) eq),
      fun eq => (mem_sdiff.mp (mem i (by omega))).2 (eq ▸ hv)⟩
  · simpa [bits,step,pos] using e
  · simpa [signed] using ev

def coreSet (x : V) (g : ℕ → V) (m : ℕ) := insert x ((range (m-1)).image g)

theorem endpointHall (t : G.IsTournament) (m : ℕ) (lo : 5≤m) (hi : m≤6)
    (host : Fintype.card V=2*(m+5)-2) (hs : semi G m) (b : ℕ → Bool) :
    ∃ x g, let K := coreSet x g m
           (∀ i<m-1, x≠g i) ∧ (∀ i<m-1, ∀ j<m-1, g i=g j → i=j) ∧
           step G (b 0) x (g 0) ∧ (∀ i, i+1<m-1 → step G (b (i+1)) (g i) (g (i+1))) ∧
           5≤((univ\K).filter (G.Adj x)).card ∧ 2≤((univ\K).filter (fun z => G.Adj z (g (m-2)))).card := by
  classical
  obtain ⟨x,high⟩ := highExists (by omega) host t true
  change m+5-1≤(univ.filter (G.Adj x)).card at high
  let H := univ.filter ((signed G (b 0)).Adj x)
  let bits := fun i => b (i+1)
  have ban : x∉H := fun h => (tour t (b 0)).1 x (mem_filter.mp h).2
  have choice : ∃ g, Route G H (m-1) bits g ∧
      2≤((univ\coreSet x g m).filter fun z => G.Adj z (g (m-2))).card := by
    cases h : b 0
    · have size : m≤H.card := by simpa [H,h,signed] using (hs x).2
      obtain ⟨g,r⟩ := tailSmall t m lo hi H size bits
      let y := g (m-2)
      let K := coreSet x g m
      have hy : y∈H := r.1 _ (by omega)
      have yx : G.Adj y x := by simpa [H,h,signed] using (mem_filter.mp hy).2
      have neq : y≠x := fun e => t.1 x (e ▸ yx)
      have yK : y∈K := mem_insert_of_mem (mem_image_of_mem g (mem_range.mpr (by omega : m-2<m-1)))
      have xK : x∈K := mem_insert_self _ _
      have cK := card_insert_le x ((range (m-1)).image g)
      have img := card_image_le (s:=range (m-1)) (f:=g)
      rw [card_range] at img
      have sub : K.filter (fun z => G.Adj z y) ⊆ (K.erase x).erase y := by
        intro z hz
        exact mem_erase.mpr ⟨fun eq => t.1 y (eq ▸ (mem_filter.mp hz).2),mem_erase.mpr
          ⟨fun eq => ((t.2 x y neq.symm).mp (eq ▸ (mem_filter.mp hz).2)) yx,(mem_filter.mp hz).1⟩⟩
      have bound := card_le_card sub
      rw [card_erase_of_mem (mem_erase.mpr ⟨neq,yK⟩),card_erase_of_mem xK] at bound
      have d := (hs y).2
      have cut := splitCount K (fun z => G.Adj z y)
      change m≤(univ.filter fun z => G.Adj z y).card at d
      refine ⟨g,r,?_⟩
      change 2≤((univ\K).filter fun z => G.Adj z y).card
      change K.card≤_ at cK
      omega
    · have sz : 9≤H.card := by simpa [H,h,signed] using (show 9≤(univ.filter (G.Adj x)).card by omega)
      obtain ⟨g,r,u,hu,v,hv,ne,free,eu,ev⟩ := reserve t m lo hi H sz bits
      have outside (z : V) (hz : z∈H) (diff : ∀ i<m-1,g i≠z) : z∉coreSet x g m := by
        simp only [coreSet,mem_insert,mem_image,mem_range,not_or]
        exact ⟨fun e => ban (e ▸ hz),fun ⟨i,ih,eq⟩ => diff i ih eq⟩
      let F := (univ\coreSet x g m).filter fun z => G.Adj z (g (m-2))
      have um : u∈F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,outside u hu (fun i h => (free i h).1)⟩,eu⟩
      have vm : v∈F := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,outside v hv (fun i h => (free i h).2)⟩,ev⟩
      exact ⟨g,r,one_lt_card.mpr ⟨u,um,v,vm,ne⟩⟩
  obtain ⟨g,r,double⟩ := choice
  let K := coreSet x g m
  have sub : K.filter (G.Adj x) ⊆ (range (m-1)).image g := by
    intro z hz
    rcases mem_insert.mp (mem_filter.mp hz).1 with e|a
    · exact False.elim (t.1 x (e ▸ (mem_filter.mp hz).2))
    · exact a
  have cc := (card_le_card sub).trans card_image_le
  rw [card_range] at cc
  have cut := splitCount K (G.Adj x)
  refine ⟨x,g,fun i ih eq => ban (eq ▸ r.1 i ih),r.2.1,?_,r.2.2,?_,double⟩
  · exact (mem_filter.mp (r.1 0 (by omega))).2
  · change 5≤((univ\K).filter (G.Adj x)).card
    omega
end Sumner.Round54
