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
private theorem fiveFromSix (K T U : Finset V) (hG : G.IsTournament) (hc : T.card = 5)
    (sub : T ⊆ K) (hu : U.card ≤ 4)
    (cut : ∀ v ∈ T, (K.filter (G.Adj v)).card ≤ 2)
    (supply : ∀ v ∈ T, K.card + 1 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (choices : ∀ v ∈ T, ((Finset.univ \ K).filter (fun u => G.Adj u v)) ⊆ U) :
    five G T := by
  classical
  let b (v : V) := (T.filter (G.Adj v)).card
  have le (v) (hv : v ∈ T) : b v ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (cut _ hv)
  have total := two_mul_sum_outDeg_finset hG T
  change 2*(∑ v ∈ T, b v) = T.card*(T.card-1) at total
  rw [hc] at total
  have reg (v) (hv : v ∈ T) : b v = 2 := by
    have e := Finset.add_sum_erase T b hv
    have l : ∑ u ∈ T.erase v, b u ≤ ∑ _u ∈ T.erase v, 2 := Finset.sum_le_sum fun u h => le _ (Finset.mem_erase.mp h).2
    simp [Finset.card_erase_of_mem hv,hc] at l
    have := le v hv
    omega
  have eqInside (v) (hv : v ∈ T) : T.filter (G.Adj v) = K.filter (G.Adj v) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ sub) (by have := cut v hv; have := reg v hv; change (T.filter (G.Adj v)).card = 2 at this; omega)
  have eqOutside (v) (hv : v ∈ T) : (Finset.univ \ K).filter (fun u => G.Adj u v) = U := by
    refine Finset.eq_of_subset_of_card_le (choices _ hv) ?_
    have eq := degree_sum_finset hG K v (sub hv)
    rw [←eqInside v hv] at eq
    have hr := reg v hv
    change (T.filter (G.Adj v)).card = 2 at hr
    have part := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun u => G.Adj u v)) (p := fun z => z ∈ K)
    have e1 : (Finset.univ.filter (fun u => G.Adj u v)).filter (fun z => z ∈ K) = K.filter (fun u => G.Adj u v) := by ext; simp [and_comm]
    have e2 : (Finset.univ.filter (fun u => G.Adj u v)).filter (fun z => z ∉ K) = (Finset.univ \ K).filter (fun u => G.Adj u v) := by ext; simp [and_comm]
    rw [e1,e2] at part
    have := supply v hv
    omega
  refine ⟨hc,?_,balancedCuts T hG hc reg,reg⟩
  intro z hz p hp q hq
  have nz (v) (hv : v ∈ T) : v ≠ z := fun eq => hz (eq ▸ hv)
  have same : G.Adj z p ↔ G.Adj z q := by
    by_cases hK : z ∈ K
    · have forced (v) (hv : v ∈ T) : G.Adj z v := by
        apply (hG.2 _ _ (nz v hv).symm).mpr
        intro bad
        have mem : z ∈ K.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hK,bad⟩
        rw [←eqInside v hv] at mem
        exact hz (Finset.mem_filter.mp mem).1
      exact iff_of_true (forced _ hp) (forced _ hq)
    · have iffU (v) (hv : v ∈ T) : G.Adj z v ↔ z ∈ U := by
        rw [←eqOutside v hv]; simp [hK]
      exact (iffU _ hp).trans (iffU _ hq).symm
  exact ⟨same,(hG.2 _ _ (nz p hp)).trans (same.not.trans (hG.2 _ _ (nz q hq)).symm)⟩

omit [Fintype P] [DecidableEq L] in
theorem sixSizes (key : L → P × Bool) (hk : Fintype.card L=6) (ki : Function.Injective key)
    {S : Finset L} {pin : P × Bool} (obs : Obstruction key pin S) (live : pin ∈ univ.image key) :
    S.card=4 ∨ S.card=5 := by
  have few := obs.few
  have a := obs.capacity true
  have b := obs.capacity false
  have c := partition key S
  rw [card_image_of_injective _ ki] at c
  have ne : S≠univ := fun eq => obs.omitted (eq ▸ live)
  have lt := card_lt_card (ssubset_univ_iff.mpr ne)
  rw [card_univ] at lt
  omega

theorem selectSixEdge (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=6) (t : G.IsTournament) (hs : semi G (n-5))
    (pi : Function.Injective (fun l => (key l).1)) (r : L) (b : Bool)
    (same : ∀ l, l≠r → (key l).2=b) :
    ∃ f : Copy C G, score C G key f=0 := by
  classical
  let par (l : L) := (key l).1
  let M := (univ.erase r).image par
  have mc : M.card=5 := by dsimp only [M]; rw [card_image_of_injective _ (show Function.Injective par from pi)]; simp [hk]
  let A := signed G (!b)
  let D := signed C (!b)
  have ta : A.IsTournament := tour t _
  obtain ⟨T,ht,ho⟩ := tree
  have od : D.IsOrientation T := by cases b <;> first | exact ho | exact ⟨fun i j h => (ho.1 j i h).symm,fun i j h => ho.2 j i h.symm⟩
  have sa : semi A (Fintype.card P+1) := by
    have h : Fintype.card P+1=n-5 := by omega
    rw [h]; cases b <;> intro v <;> first | exact hs v | exact ⟨(hs v).2,(hs v).1⟩
  obtain ⟨v,hv⟩ := highExists (by omega) host t (key r).2
  let i := par r
  obtain ⟨g,gi,root,avoid⟩ := Sumner.Seven.Five.regrowFive ht od sa ta M mc i {i}
    (mem_singleton_self _) (by intro w hw; obtain rfl := mem_singleton.mp hw; exact ⟨.nil,by simp⟩)
    (fun _ => v) (fun _ hx _ hy _ => (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    (by intro s; have := card_le_card s; simp [mc] at this)
    (by intro x hx y hy e; exact False.elim ((od.1 _ _ e).ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)))
  let f : C →g G := ⟨g,by intro x y h; cases b <;> exact g.map_adj' h⟩
  have gr : f (key r).1=v := root i (mem_singleton_self _)
  refine ⟨⟨f,gi⟩,(zero_iff_hall _).mpr (fun S => ?_)⟩
  by_contra! fail
  obtain ⟨obs,_⟩ := readObstruction G key f gi order host (by omega) t hs (key r) (gr ▸ hv) S fail
  have no : r∉S := fun h => obs.omitted (mem_image_of_mem key h)
  have ss : S ⊆ univ.erase r := by intro l hl; exact mem_erase.mpr ⟨fun e => no (e ▸ hl),mem_univ _⟩
  have sg (l) (hl : l∈S) := same l (mem_erase.mp (ss hl)).1
  have ki : Function.Injective key := fun _ _ e => pi (congrArg Prod.fst e)
  have size := sixSizes key hk ki obs (mem_image_of_mem key (mem_univ r))
  have sz : (groups key S b).card=S.card := by
    have eq : groups key S b=S.image key := by
      apply filter_eq_self.mpr
      rintro _ h; obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact sg l hl
    rw [eq,card_image_of_injective _ ki]
  have cap := obs.capacity b
  rw [sz,hk] at cap
  have sc : S.card=5 := by omega
  have eqS : S=univ.erase r := eq_of_subset_of_card_le ss (by simp [hk,sc])
  let K := used f
  let U := S.biUnion (choices G key f)
  let H := M.image f
  have kc : K.card=Fintype.card P := by dsimp only [K,used]; rw [card_image_of_injective _ (show Function.Injective f from gi),card_univ]
  have uc : U.card≤4 := by change U.card<S.card at fail; omega
  have memK : H⊆K := image_subset_image (subset_univ _)
  have ch (x) (hx : x∈H) : ((univ \ K).filter (fun z => A.Adj z x)) ⊆ U := by
    obtain ⟨_,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    have ins : l∈S := eqS ▸ hl
    have e := sg l ins
    have incl := subset_biUnion_of_mem (choices G key f) ins
    cases b <;> simpa [choices,K,free,par,A,signed,e] using incl
  have deg (x) : K.card+1≤(univ.filter fun z => A.Adj z x).card := kc ▸ (sa x).2
  have mod : five A H := by
    apply fiveFromSix K H U ta (by dsimp only [H]; rw [card_image_of_injective _ (show Function.Injective f from gi),mc]) memK uc _ (fun x _ => deg x) ch
    intro x hx
    have split := splitCount K (fun z => A.Adj z x)
    have sum := degree_sum_finset ta K x (memK hx)
    have bound := card_le_card (ch x hx)
    have := deg x
    omega
  exact avoid H mod (fun w hw => mem_image_of_mem _ hw)
end Sumner.Repeated
