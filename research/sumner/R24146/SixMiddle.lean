import SixHall
import BalancedSeed
import MajorSeed
import Initial
import SevenFrontier
import TwoFive
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Eight
open private degree_sum_finset two_mul_sum_outDeg_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour splitCount from CopyHall
open private highExists from SelectCore
open private partition from Families
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
  [Fintype V] [DecidableEq V] {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}
theorem sixBare (K U : Finset V) {x y : V} (hx : x∈K) (hy : y∈K)
    (t : G.IsTournament) (xy : G.Adj x y) (small : U.card≤3) (m : K.card+6=n) (hs : semi G (n-5))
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

def side (key : L → P × Bool) (S : Finset L) (b : Bool) :=
  (S.filter fun l => (key l).2=b).image (fun l => (key l).1)

theorem sideMem (key : L → P × Bool) (S : Finset L) (b : Bool) (p : P) :
    p∈side key S b ↔ (p,b)∈S.image key := by
  simp only [side,mem_image,mem_filter,Prod.ext_iff]
  constructor
  · rintro ⟨l,⟨hl,hb⟩,hp⟩; exact ⟨l,hl,hp,hb⟩
  · rintro ⟨l,hl,hp,hb⟩; exact ⟨l,⟨hl,hb⟩,hp⟩

abbrev highSet (G : Digraph V) [DecidableRel G.Adj] (n : ℕ) (b : Bool) :=
  univ.filter fun v => n-1 ≤ (univ.filter ((signed G b).Adj v)).card

theorem highCover (host : Fintype.card V=2*n-2) (hn : 2≤n) (t : G.IsTournament) (b : Bool) :
    2*n-2 ≤ (highSet G n b).card+(highSet G n (!b)).card := by
  have sub : univ ⊆ highSet G n b ∪ highSet G n (!b) := by
    intro v hv
    have d := degree_sum_finset t univ v hv
    rw [card_univ,host] at d
    have alt : n-1≤(univ.filter (G.Adj v)).card ∨ n-1≤(univ.filter (fun u => G.Adj u v)).card := by omega
    apply mem_union.mpr
    cases b
    · exact alt.symm.imp (fun h => mem_filter.mpr ⟨hv,h⟩) (fun h => mem_filter.mpr ⟨hv,h⟩)
    · exact alt.imp (fun h => mem_filter.mpr ⟨hv,h⟩) (fun h => mem_filter.mpr ⟨hv,h⟩)
  simpa [host] using (card_le_card sub).trans (card_union_le _ _)

theorem fourAfterTwo (key : L → P × Bool) (f : Copy C G)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=6) (t : G.IsTournament) (hs : semi G (n-5))
    (pi : Function.Injective (fun l => (key l).1)) (b : Bool) {i j : P}
    (hi : i∈side key univ b) (hj : j∈side key univ b) (ij : i≠j)
    (vi : f.val i ∈ highSet G n b) (vj : f.val j ∈ highSet G n b)
    {S : Finset L} (fail : (S.biUnion (choices G key f.val)).card<S.card) :
    S.card=4 ∧ (∀ {x c}, (x,c)∈univ.image key → x≠i → x≠j → (x,c)∈S.image key) ∧
      Obstruction key (i,b) S := by
  classical
  have oi := (readObstruction G key _ f.property order host (by omega) t hs (i,b) (mem_filter.mp vi).2 S fail).1
  have oj := (readObstruction G key _ f.property order host (by omega) t hs (j,b) (mem_filter.mp vj).2 S fail).1
  have live := (sideMem _ _ _ _).mp hi
  have sz := sixSizes key hk (fun _ _ e => pi (congrArg Prod.fst e)) oi live
  obtain ⟨a,_,ea⟩ := mem_image.mp live
  obtain ⟨z,_,ez⟩ := mem_image.mp ((sideMem _ _ _ _).mp hj)
  have az : a≠z := by rintro rfl; exact ij (congrArg Prod.fst (ea.symm.trans ez))
  have sub : S ⊆ (univ.erase a).erase z := by
    intro l hl
    have mem := mem_image_of_mem key hl
    exact mem_erase.mpr ⟨fun e => oj.omitted (ez ▸ e ▸ mem),mem_erase.mpr ⟨fun e => oi.omitted (ea ▸ e ▸ mem),mem_univ _⟩⟩
  have cc : ((univ.erase a).erase z).card=4 := by simp [card_erase_of_mem,Ne.symm az,hk]
  have le := card_le_card sub
  have sc : S.card=4 := by omega
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨sc,?_,oi⟩
  intro x c hl xi xj
  obtain ⟨l,_,el⟩ := mem_image.mp hl
  apply mem_image.mpr
  refine ⟨l,eq ▸ mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩,el⟩
  · rintro rfl; exact xj (congrArg Prod.fst (el.symm.trans ez))
  · rintro rfl; exact xi (congrArg Prod.fst (el.symm.trans ea))

theorem blockAtFour (key : L → P × Bool) (f : Copy C G)
    (order : Fintype.card P+6=n) (t : G.IsTournament) (hs : semi G (n-5))
    (b : Bool) {i j : P} (ij : i≠j) {S : Finset L}
    (sc : S.card=4) (fail : (S.biUnion (choices G key f.val)).card<S.card)
    (mi : (i,b)∈S.image key) (mj : (j,b)∈S.image key) :
    Block (signed G b) (f.val i) (f.val j) := by
  classical
  let A := signed G b
  have ta : A.IsTournament := tour t b
  have sa : semi A (n-5) := by cases b <;> intro z <;> first | exact hs z | exact ⟨(hs z).2,(hs z).1⟩
  let K := used f.val
  let U := S.biUnion (choices G key f.val)
  have m : K.card+6=n := by change (univ.image f.val).card+6=n; rw [card_image_of_injective _ f.property,card_univ]; exact order
  have small : U.card≤3 := by change U.card<S.card at fail; omega
  have ext (p) (mem : (p,b)∈S.image key) : ∀ z, z∉K → A.Adj (f.val p) z → z∈U := by
    obtain ⟨l,hl,e⟩ := mem_image.mp mem
    intro z hz a
    exact mem_biUnion.mpr ⟨l,hl,by simpa [choices,free,e,K,A] using And.intro hz a⟩
  have ins (p : P) : f.val p∈K := mem_image_of_mem _ (mem_univ p)
  by_cases edge : A.Adj (f.val i) (f.val j)
  · exact Or.inl (sixBare K U (ins i) (ins j) ta edge small m sa (ext i mi) (ext j mj))
  · exact Or.inr (sixBare K U (ins j) (ins i) ta ((ta.2 _ _ (f.property.ne ij.symm)).mpr edge) small m sa (ext j mj) (ext i mi))
end Sumner.Repeated
