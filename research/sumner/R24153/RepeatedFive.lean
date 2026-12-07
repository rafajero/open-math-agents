import Seeds
open Finset Digraph SimpleGraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49
open private highExists from SelectCore
open private partition from Families
namespace Sumner.Round53
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

theorem strongSize (k : L → P × Bool) (f : Copy C G) (m : Fintype.card P+5=n)
    (host : Fintype.card V=2*n-2) (hk : Fintype.card L=5) (t : G.IsTournament)
    (hs : semi G (n-4)) (S : Finset L) (bad : (S.biUnion (choices G k f.val)).card<S.card) :
    3≤S.card ∧ ∀ b, (groups k S b).card≤2*(S.card-3)+1 := by
  classical
  have lo (p : P) (b : Bool) : 2+Fintype.card P≤degreeS G b (f.val p)+1 := by
    have d : n-4≤degreeS G b (f.val p) := by cases b <;> first | exact (hs _).1 | exact (hs _).2
    omega
  obtain ⟨ne,_,ind,cap⟩ := readBudget k f m host hk t (fun _ => 2) lo S bad
  obtain ⟨l,hl⟩ := ne
  refine ⟨by have h := ind l hl; dsimp only at h; omega,?_⟩
  intro b
  simpa [Nat.sub_sub] using cap b 2

theorem strongRepeated (tree : IsOrientedTree C) (key : L → P × Bool)
    (m : Fintype.card P+5=n) (host : Fintype.card V=2*n-2) (hk : Fintype.card L=5)
    (t : G.IsTournament) (hs : semi G (n-4)) (rep : ¬Function.Injective key) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp rep
  obtain ⟨pin,_,maximal⟩ := exists_max_image univ (fun q => (fiber key q).card) ⟨key i,mem_univ _⟩
  have mass : 2≤(fiber key pin).card := (one_lt_card.mpr
    ⟨i,by simp [fiber],j,by simp [fiber,e],ne⟩ : 1<(fiber key (key i)).card) |>.trans_le (maximal _ (mem_univ _))
  let R := univ \ fiber key pin
  have room : R.card≤3 := by
    dsimp only [R]; rw [card_sdiff_of_subset (subset_univ _),card_univ,hk]; omega
  have semi0 : semi G (n-5) := fun z => ⟨(by omega : n-5≤n-4).trans (hs z).1,(by omega : n-5≤n-4).trans (hs z).2⟩
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  have identify (f : Copy C G) (root : f.val pin.1=v) (S : Finset L)
      (fail : (S.biUnion (choices G key f.val)).card<S.card) : S=R := by
    have omitted := (readFive key f m host hk t semi0 pin (root ▸ hv) S fail).1.omitted
    have sub : S⊆R := by
      intro l hl; exact mem_sdiff.mpr ⟨mem_univ _,fun h => omitted ((mem_filter.mp h).2 ▸ mem_image_of_mem key hl)⟩
    have size := (strongSize key f m host hk t hs S fail).1
    exact eq_of_subset_of_card_le sub (by omega)
  obtain ⟨f,root⟩ := rootedCore tree m (by decide) t semi0 pin.1 v
  by_cases z : score C G key f=0
  · exact ⟨f,z⟩
  have notHall := mt (zero_iff_hall (choices G key f.val)).mpr z
  push Not at notHall
  obtain ⟨S,fail⟩ := notHall
  have eq := identify f root S fail
  subst S
  obtain ⟨sz,cap⟩ := strongSize key f m host hk t hs R fail
  have rc : R.card=3 := by omega
  have pc : (fiber key pin).card≤2 := by
    change (univ\fiber key pin).card=3 at rc
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hk] at rc; omega
  have atLeast : 2≤(R.image key).card := by
    by_contra! low
    have bound := card_le_one.mp (by omega : (R.image key).card≤1)
    obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0<R.card)
    have sub : R⊆fiber key (key l) := fun x hx => mem_filter.mpr ⟨mem_univ _,bound _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hl)⟩
    have a := card_le_card sub
    have b := maximal (key l) (mem_univ _)
    omega
  have ct := cap true
  have cf := cap false
  have sum := partition key R
  have pick (b : Bool) : ∃ p, (p,b)∈R.image key := by
    have pos : 0<(groups key R b).card := by cases b <;> omega
    obtain ⟨⟨p,c⟩,h⟩ := card_pos.mp pos
    obtain ⟨h,eq⟩ := mem_filter.mp h
    exact ⟨p,eq ▸ h⟩
  obtain ⟨x,hx⟩ := pick true
  obtain ⟨y,hy⟩ := pick false
  have separate := (readFive key f m host hk t semi0 pin (root ▸ hv) R fail).1.separate
  have xy : x≠y := fun h => separate y (h ▸ hx) hy
  have shift : n+1-5=n-4 := by omega
  obtain ⟨g,gr,safe⟩ := rootedSixMate (n:=n+1) tree (by omega) t (shift ▸ hs) pin.1 x y xy v
  refine ⟨g,(zero_iff_hall _).mpr (fun S => ?_)⟩
  by_contra! bad
  have eq := identify g gr S bad
  subst S
  let K := used g.val
  let U := R.biUnion (choices G key g.val)
  have kc : K.card=Fintype.card P := by rw [show K=univ.image g.val from rfl,card_image_of_injective _ g.property,card_univ]
  apply safe
  apply sixMate (n:=n+1) K U (g.property.ne xy) (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y)) t (by change U.card<R.card at bad; omega) (by omega) (shift ▸ hs)
  · obtain ⟨l,hl,e⟩ := mem_image.mp hx
    intro z hz a
    exact mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,e,signed,K] using And.intro hz a⟩
  · obtain ⟨l,hl,e⟩ := mem_image.mp hy
    intro z hz a
    exact mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,e,signed,K] using And.intro hz a⟩
end Sumner.Round53
