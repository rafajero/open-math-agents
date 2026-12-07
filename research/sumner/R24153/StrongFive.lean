import RepeatedFive
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private partition sidePartition from Families
namespace Sumner.Round53
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

theorem strongFive (tree : IsOrientedTree C) (k : L → P × Bool)
    (m : Fintype.card P+5=n) (host : Fintype.card V=2*n-2) (hk : Fintype.card L=5)
    (hn : 10≤n) (cap : n≤11) (t : G.IsTournament) (hs : semi G (n-4)) :
    ∃ f : Copy C G, score C G k f=0 := by
  classical
  by_cases ki : Function.Injective k
  case neg => exact strongRepeated tree k m host hk t hs ki
  have semi0 : semi G (n-5) := fun z => ⟨(by omega : n-5≤n-4).trans (hs z).1,(by omega : n-5≤n-4).trans (hs z).2⟩
  have four (f : Copy C G) (S : Finset L) (bad : (S.biUnion (choices G k f.val)).card<S.card) : 4≤S.card := by
    obtain ⟨sz,c⟩ := strongSize k f m host hk t hs S bad
    have a := c true
    have z := c false
    have tt := partition k S
    rw [card_image_of_injective _ ki] at tt
    omega
  let N (b : Bool) := univ.filter (fun l => (k l).2=b)
  have nsz (b : Bool) : (N b).card+(N (!b)).card=5 := by
    simpa [N,←hk] using sidePartition k univ b
  by_cases two : ∃ b, 6≤(highSet G n b).card ∧ 2≤(N b).card
  · obtain ⟨b,large,count⟩ := two
    obtain ⟨l,hl,r,hr,lr⟩ := one_lt_card.mp count
    let i := (k l).1
    let j := (k r).1
    obtain ⟨T,ht,ho⟩ := tree
    obtain ⟨p,ip,len⟩ := ht.connected.exists_path_of_dist i j
    obtain ⟨f,mem⟩ := pathHigh ht ho t m cap semi0 b large p ip len
    refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
    by_contra! bad
    have excluded (u : L) (sign : (k u).2=b) (mark : (k u).1∈p.support) : u∉S := by
      have hi := (mem_filter.mp (mem _ mark)).2
      have h := (readFive k f m host hk t semi0 (k u) (by simpa only [sign] using hi) S bad).1.omitted
      exact fun hu => h (mem_image_of_mem k hu)
    have la := excluded l (mem_filter.mp hl).2 p.start_mem_support
    have ra := excluded r (mem_filter.mp hr).2 p.end_mem_support
    have sub : S⊆(univ.erase l).erase r := fun u hu => mem_erase.mpr ⟨fun e => ra (e ▸ hu),mem_erase.mpr ⟨fun e => la (e ▸ hu),mem_univ _⟩⟩
    have bound := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨lr.symm,mem_univ _⟩),card_erase_of_mem (mem_univ l),card_univ,hk] at bound
    have z := four f S bad
    omega
  obtain ⟨b,major⟩ : ∃ b : Bool, 3≤(N b).card := by
    have h := nsz true
    by_cases z : 3≤(N true).card
    · exact ⟨true,z⟩
    · exact ⟨false,by change (N true).card+(N false).card=5 at h; omega⟩
  have small : (highSet G n b).card≤5 := by by_contra! no; exact two ⟨b,no,by omega⟩
  have cov := highCover host (by omega) t b
  have minor : (N (!b)).card≤1 := by by_contra! no; exact two ⟨!b,by omega,no⟩
  let H := univ.filter fun v => n-3≤degreeS G b v
  have enough : 3*Fintype.card P-3≤Fintype.card ↥H := by
    rw [Fintype.card_coe,show Fintype.card P=n-5 by omega]
    exact (sparseSupply b t hn cap host semi0 small).2
  obtain ⟨f,mem⟩ := wholeIn tree t m hn H enough
  let a (q : P × Bool) : ℕ := if q.2=b then 3 else 2
  have lo (p : P) (c : Bool) : a (p,c)+Fintype.card P≤degreeS G c (f.val p)+1 := by
    by_cases eq : c=b
    · subst c; have z := (mem_filter.mp (mem p)).2; change n-3≤degreeS G b (f.val p) at z
      simp only [a,if_true]; omega
    · have z : n-4≤degreeS G c (f.val p) := by cases c <;> first | exact (hs _).1 | exact (hs _).2
      simp only [a,eq,if_false]; omega
  refine ⟨f,(zero_iff_hall _).mpr (fun S => ?_)⟩
  by_contra! bad
  have sz := four f S bad
  have top := card_le_univ S
  rw [hk] at top
  have cb := (readBudget k f m host hk t a lo S bad).2.2.2 b 3
  have same : ((groups k S b).filter (fun q => 3≤a q))=groups k S b := by
    apply filter_eq_self.mpr
    intro q h
    simp [a,(mem_filter.mp h).2]
  rw [same] at cb
  have inject (c : Bool) : (groups k S c).card=(S.filter fun l => (k l).2=c).card := by
    have eq : groups k S c=(S.filter fun l => (k l).2=c).image k := by
      ext q
      simp [groups,mem_filter,mem_image]
      grind
    rw [eq,card_image_of_injective _ ki]
  have split := sidePartition k S b
  have sm := card_le_card (filter_subset_filter (fun l => (k l).2=(!b)) (subset_univ S))
  change _≤(N (!b)).card at sm
  rw [inject] at cb
  omega
end Sumner.Round53
