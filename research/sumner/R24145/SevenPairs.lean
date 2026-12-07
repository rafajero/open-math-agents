import Budget
open private fixed room survives from Families
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private highExists from SelectCore
open private tour from CopyHall
namespace Sumner.Repeated
variable {V P L : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  [Fintype L] [DecidableEq L] {G : Digraph V} [DecidableRel G.Adj]
  {C : Digraph P} [DecidableRel C.Adj] {n : ℕ}
noncomputable section
theorem sevenNeighbors (K U : Finset V) (p : V) (hp : p ∈ K)
    (R : V → Prop) [DecidablePred R] (irr : ¬ R p)
    (ext : ∀ z, z ∉ K → R z → z ∈ U) (small : U.card ≤ 3)
    (degree : K.card+2 ≤ (univ.filter R).card) :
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

theorem sevenMate (K U : Finset V) {x y : V} (ne : x≠y) (hx : x∈K) (hy : y∈K)
    (t : G.IsTournament) (small : U.card≤3) (m : K.card+7=n) (hs : semi G (n-5))
    (a : ∀ z, z∉K → G.Adj x z → z∈U) (b : ∀ z, z∉K → G.Adj z y → z∈U) :
    Mate G x y := by
  classical
  have dx := (hs x).1
  have dy := (hs y).2
  have ex := sevenNeighbors K U x hx (G.Adj x) (t.1 x) a small (by omega)
  have ey := sevenNeighbors K U y hy (fun z => G.Adj z y) (t.1 y) b small (by omega)
  refine ⟨ne,fun z zx zy => ?_⟩
  have X := Finset.ext_iff.mp ex z
  have Y := Finset.ext_iff.mp ey z
  simp [zx,zy] at X Y
  exact X.trans Y.symm

open Classical in
theorem rootedSevenMate (tree : IsOrientedTree C) (order : Fintype.card P+7=n)
    (t : G.IsTournament) (hs : semi G (n-5)) (r i j : P) (ij : i≠j) (v : V) :
    ∃ f : Copy C G, f.val r=v ∧ ¬ Mate G (f.val i) (f.val j) := by
  classical
  let link (x y : P) := (x=i ∧ y=j) ∨ (x=j ∧ y=i)
  obtain ⟨f,fi,root,safe⟩ := Sumner.Eight.rootedAvoidBudget 2 _ (Fintype.card_pos_iff.mpr ⟨r⟩)
    C rfl tree r G t.1 (n-5) (by omega) hs v link
    (by intro x h; rcases h with ⟨a,b⟩|⟨a,b⟩ <;> grind)
    (by intro x y; dsimp [link]; tauto)
    (by intro x y z a b; rcases a with ⟨_,_⟩|⟨_,_⟩ <;> rcases b with ⟨_,_⟩|⟨_,_⟩ <;> grind)
    (fun x => univ.filter (Mate G x)) (fun x => (mate_card t x).trans (by decide))
    (by intro x y h; exact mem_filter.mpr ⟨mem_univ _,mate_symm t (mem_filter.mp h).2⟩)
  exact ⟨⟨f,fi⟩,root,fun h => safe j i (Or.inr ⟨rfl,rfl⟩) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem selectSevenTriple (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=7) (t : G.IsTournament) (hs : semi G (n-5))
    (pin : P × Bool) (w : 3 ≤ (fiber key pin).card) (x y : P) (xy : x≠y)
    (ix : (x,true) ∈ univ.image key) (iy : (y,false) ∈ univ.image key)
    (nx : (x,true) ≠ pin) (ny : (y,false) ≠ pin) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  obtain ⟨f,root,safe⟩ := rootedSevenMate tree (by omega) t hs pin.1 x y xy v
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
  have small : U.card≤3 := by change U.card<S.card at bad; omega
  apply safe
  apply sevenMate K U (f.property.ne xy) (mem_image_of_mem _ (mem_univ x))
    (mem_image_of_mem _ (mem_univ y)) t small (by omega) hs
  · obtain ⟨l,hl,e⟩ := mem_image.mp (show (x,true)∈S.image key from memx)
    intro z hz a
    apply mem_biUnion.mpr
    exact ⟨l,hl,by simpa [choices,free,e,signed,K,g] using And.intro hz a⟩
  · obtain ⟨l,hl,e⟩ := mem_image.mp (show (y,false)∈S.image key from memy)
    intro z hz a
    apply mem_biUnion.mpr
    exact ⟨l,hl,by simpa [choices,free,e,signed,K,g] using And.intro hz a⟩
theorem sevenBare (K U : Finset V) {x y : V} (hx : x∈K) (hy : y∈K)
    (t : G.IsTournament) (xy : G.Adj x y) (small : U.card≤4) (m : K.card+7=n) (hs : semi G (n-5))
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

omit [DecidableEq L] in
theorem selectSevenPair (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=7) (t : G.IsTournament) (hs : semi G (n-5))
    (pin : P × Bool) (b : Bool) (x y : P) (xy : x≠y)
    (forced : ∀ S, Obstruction key pin S → S.card≤5 ∧ (x,b)∈S.image key ∧ (y,b)∈S.image key) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  let A := signed G b
  have ta : A.IsTournament := tour t b
  have sa : semi A (n-5) := by cases b <;> intro z <;> first | exact hs z | exact ⟨(hs z).2,(hs z).1⟩
  obtain ⟨v,hv⟩ := highExists (by omega) host t pin.2
  let link (i j : P) := (i=x ∧ j=y) ∨ (i=y ∧ j=x)
  obtain ⟨f,fi,root,safe⟩ := Sumner.Eight.rootedAvoidBudget 2 _ (Fintype.card_pos_iff.mpr ⟨x⟩)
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
  have m : K.card+7=n := by change (univ.image f).card+7=n; rw [card_image_of_injective _ fi,card_univ]; omega
  have small : U.card≤4 := by change U.card<S.card at bad; omega
  have ext (p : P) (i : (p,b)∈S.image key) :
      ∀ z, z∉K → A.Adj (f p) z → z∈U := by
    obtain ⟨l,hl,e⟩ := mem_image.mp i
    intro z hz a
    exact mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,e,K,A] using And.intro hz a⟩
  apply safe y x (Or.inr ⟨rfl,rfl⟩)
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have inside (p : P) : f p ∈ K := mem_image_of_mem _ (mem_univ p)
  by_cases edge : A.Adj (f x) (f y)
  · exact Or.inl (sevenBare K U (inside x) (inside y) ta edge small m sa (ext x ix) (ext y iy))
  · exact Or.inr (sevenBare K U (inside y) (inside x) ta ((ta.2 _ _ (fi.ne xy.symm)).mpr edge) small m sa (ext y iy) (ext x ix))
end
end Sumner.Repeated
