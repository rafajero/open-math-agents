import Bridge
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private highExists from SelectCore
open private tour from CopyHall
namespace Sumner.Repeated
variable {V P L : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  [Fintype L] [DecidableEq L] {G : Digraph V} [DecidableRel G.Adj]
  {C : Digraph P} [DecidableRel C.Adj] {n : ℕ}
def Bare (G : Digraph V) (x y : V) := G.Adj x y ∧ ¬∃ z, G.Adj x z ∧ G.Adj z y
def Block (G : Digraph V) (x y : V) := Bare G x y ∨ Bare G y x
open Classical in
theorem block_card (t : G.IsTournament) (x : V) : (univ.filter (Block G x)).card≤2 := by
  classical
  let A := univ.filter (Bare G x)
  let B := univ.filter (fun y => Bare G y x)
  have a : A.card≤1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra ne
    have u := (mem_filter.mp hy).2
    have v := (mem_filter.mp hz).2
    by_cases e : G.Adj y z
    · exact v.2 ⟨y,u.1,e⟩
    · exact u.2 ⟨z,v.1,(t.2 z y (Ne.symm ne)).mpr e⟩
  have b : B.card≤1 := by
    apply card_le_one.mpr
    intro y hy z hz
    by_contra ne
    have u := (mem_filter.mp hy).2
    have v := (mem_filter.mp hz).2
    by_cases e : G.Adj y z
    · exact u.2 ⟨z,e,v.1⟩
    · exact v.2 ⟨y,(t.2 z y (Ne.symm ne)).mpr e,u.1⟩
  have sub : univ.filter (Block G x) ⊆ A∪B := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have q := (card_le_card sub).trans (card_union_le A B)
  omega

theorem bare_of_tight (K U : Finset V) {x y : V} (hx : x∈K) (hy : y∈K)
    (t : G.IsTournament) (xy : G.Adj x y) (small : U.card≤5) (m : K.card+8=n) (hs : semi G (n-5))
    (outx : ∀ z, z∉K → G.Adj x z → z∈U) (outy : ∀ z, z∉K → G.Adj y z → z∈U) :
    Bare G x y := by
  classical
  have ne : x≠y := by rintro rfl; exact t.1 _ xy
  have rev := (t.2 _ _ ne).mp xy
  let B := (K.erase y).erase x
  have sub : univ.filter (G.Adj y) ⊆ B∪U := by
    intro z hz
    have a := (mem_filter.mp hz).2
    by_cases k : z∈K
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => rev (e ▸ a),mem_erase.mpr ⟨fun e => t.1 _ (e ▸ a),k⟩⟩)
    · exact mem_union_right _ (outy z k a)
  have hB : B.card+2=K.card := by
    dsimp [B]; rw [card_erase_of_mem (mem_erase.mpr ⟨ne,hx⟩),card_erase_of_mem hy]
    have h2 := card_le_card (show ({x,y}:Finset V) ⊆ K by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption)
    simp [ne] at h2
    omega
  have eq := eq_of_subset_of_card_le sub (show (B∪U).card≤_ by have := card_union_le B U; have := (hs y).1; omega)
  refine ⟨xy,?_⟩
  rintro ⟨z,xz,zy⟩
  have zx : z≠x := by rintro rfl; exact t.1 _ xz
  have zy' : z≠y := by rintro rfl; exact t.1 _ zy
  have h : z∈B∪U := by
    by_cases k : z∈K
    · exact mem_union_left _ (mem_erase.mpr ⟨zx,mem_erase.mpr ⟨zy',k⟩⟩)
    · exact mem_union_right _ (outx _ k xz)
  exact (t.2 _ _ zy').mp zy ((mem_filter.mp (eq.symm ▸ h)).2)

theorem selectForcedPair (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=8) (t : G.IsTournament) (hs : semi G (n-5))
    (pin : P × Bool) (b : Bool) (x y : P) (xy : x≠y)
    (forced : ∀ S, Obstruction key pin S → S.card≤6 ∧ (x,b)∈S.image key ∧ (y,b)∈S.image key) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  let A := signed G b
  have ta : A.IsTournament := tour t b
  have sa : semi A (n-5) := by cases b <;> intro z <;> first | exact hs z | exact ⟨(hs z).2,(hs z).1⟩
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  let link (i j : P) := (i=x ∧ j=y) ∨ (i=y ∧ j=x)
  obtain ⟨f,fi,root,safe⟩ := Sumner.Eight.rootedAvoidPair _ (Fintype.card_pos_iff.mpr ⟨x⟩)
    C rfl tree pin.1 G t.1 (n-5) (by omega) hs v link
    (by intro z h; rcases h with ⟨_,_⟩|⟨_,_⟩ <;> grind)
    (by intro i j; dsimp [link]; tauto)
    (by intro i j z a c; rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rcases c with ⟨_,_⟩|⟨_,_⟩ <;> grind)
    (fun z => univ.filter (Block A z)) (fun z => (block_card ta z).trans (by decide))
    (by intro i j h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.elim Or.inr Or.inl⟩)
  refine ⟨⟨f,fi⟩,(zero_iff_hall _).mpr (fun S => ?_)⟩
  by_contra! bad
  obtain ⟨o,_⟩ := readObstruction G key _ fi order host (by omega) t hs pin (root ▸ hv) S bad
  obtain ⟨size,ix,iy⟩ := forced S o
  let K := used f
  let U := S.biUnion (choices G key f)
  have m : K.card+8=n := by change (univ.image f).card+8=n; rw [card_image_of_injective _ fi,card_univ]; omega
  have small : U.card≤5 := by change U.card<S.card at bad; omega
  have ext (p : P) (i : (p,b)∈S.image key) :
      ∀ z, z∉K → A.Adj (f p) z → z∈U := by
    obtain ⟨l,hl,e⟩ := mem_image.mp i
    intro z hz a
    exact mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,e,K,A] using And.intro hz a⟩
  apply safe y x (Or.inr ⟨rfl,rfl⟩)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have inside (p : P) : f p ∈ K := mem_image_of_mem _ (mem_univ p)
  by_cases edge : A.Adj (f x) (f y)
  · exact Or.inl (bare_of_tight K U (inside x) (inside y) ta edge small m sa (ext x ix) (ext y iy))
  · exact Or.inr (bare_of_tight K U (inside y) (inside x) ta ((ta.2 _ _ (fi.ne xy.symm)).mpr edge) small m sa (ext y iy) (ext x ix))
theorem selectDouble (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=8) (t : G.IsTournament) (hs : semi G (n-5))
    (bound : ∀ e, (fiber key e).card≤2) (pin : P × Bool) (w : (fiber key pin).card=2)
    (b : Bool) (x y : P) (xy : x≠y) (ix : (x,b)∈(univ \ fiber key pin).image key)
    (iy : (y,b)∈(univ \ fiber key pin).image key) :
    ∃ f : Copy C G, score C G key f=0 := by
  apply selectForcedPair tree key order host hk t hs pin b x y xy
  intro S o
  obtain ⟨d,eq⟩ := two_fixed key (by omega) bound w o
  exact ⟨by omega,eq.symm ▸ ix,eq.symm ▸ iy⟩
end Sumner.Repeated
