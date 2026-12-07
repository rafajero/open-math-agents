import Families
import TriangleAt

open Finset Digraph Sumner.Eight.Helpers Sumner.Seven.Repair
open private degree_sum_finset two_mul_sum_inDeg_finset from
  OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V]

abbrev signed (G : Digraph V) (b : Bool) : Digraph V :=
  ⟨fun x y => if b then G.Adj x y else G.Adj y x⟩
instance signedDec (G : Digraph V) [DecidableRel G.Adj] (b : Bool) :
    DecidableRel (signed G b).Adj := fun _ _ => inferInstanceAs (Decidable (ite _ _ _))
omit [Fintype V] [DecidableEq V] in
private theorem tour {G : Digraph V} (t : G.IsTournament) (b : Bool) : (signed G b).IsTournament := by
  cases b
  · exact ⟨t.1,fun x y ne => t.2 y x ne.symm⟩
  · exact t

abbrev used (f : P → V) := univ.image f
abbrev free (f : P → V) := univ \ used f
def choices (G : Digraph V) [DecidableRel G.Adj] (key : L → P × Bool) (f : P → V) (l : L) :=
  (free f).filter ((signed G (key l).2).Adj (f (key l).1))

/-- Natural subtraction gives the same maximum as signed subtraction, since the
empty leaf set is among the competitors. -/
def deficit (A : L → Finset V) : ℕ := univ.sup fun S : Finset L => S.card - (S.biUnion A).card

omit [DecidableEq L] [Fintype V] in
theorem zero_iff_hall (A : L → Finset V) :
    deficit A = 0 ↔ ∀ S : Finset L, S.card ≤ (S.biUnion A).card := by
  constructor
  · intro h S
    have le : S.card - (S.biUnion A).card ≤ deficit A := le_sup (s:=univ)
      (f:=fun U : Finset L => U.card-(U.biUnion A).card) (mem_univ S)
    omega
  · intro all
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le_iff.mpr fun S _ => (Nat.sub_eq_zero_of_le (all S)).le

theorem minimum_exists {X : Type} (inh : Nonempty X) (cost : X → ℕ) :
    ∃ f, ∀ g, cost f ≤ cost g := by
  classical
  have someCost : ∃ d, ∃ f, cost f=d := ⟨_,inh.some,rfl⟩
  obtain ⟨f,hf⟩ := Nat.find_spec someCost
  exact ⟨f,fun g => hf ▸ Nat.find_min' someCost ⟨g,rfl⟩⟩

private theorem splitCount (K : Finset V) (p : V → Prop) [DecidablePred p] :
    ((univ \ K).filter p).card + (K.filter p).card = (univ.filter p).card := by
  have eq : (univ \ K).filter p ∪ K.filter p = univ.filter p := by ext; simp; tauto
  rw [←eq,card_union_of_disjoint]
  exact disjoint_left.mpr fun v h j => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_filter.mp j).1

omit [Fintype V] [DecidableEq V] in
private theorem badReverse {G : Digraph V} (t : G.IsTournament) {a b c : V}
    (h : Bad (fun x y => G.Adj y x) a b c) : Bad G.Adj a b c := by
  obtain ⟨ab,ac,bc,cy,ht⟩ := h
  refine ⟨ab,ac,bc,cy.symm,?_⟩
  intro z za zb zc
  obtain ⟨p,q⟩ := ht z za zb zc
  exact ⟨(t.2 z a za).trans (p.not.trans (t.2 z b zb).symm),
         (t.2 z a za).trans (q.not.trans (t.2 z c zc).symm)⟩

omit [Fintype V] [DecidableEq V] in
private theorem boolOpp {A : Digraph V} [DecidableRel A.Adj] (t : A.IsTournament) (x y : V) (ne : x≠y) :
    decide (A.Adj y x) = !decide (A.Adj x y) := by
  by_cases e : A.Adj x y <;> simp [t.2 y x ne.symm,e]

private theorem supply_arith {m k n total inside opp outside : ℕ}
    (ord : m+k=n) (hk : 5≤k) (mp : 0<m) (sem : n-5≤total)
    (tally : inside+opp=m-1) (split : outside+inside=total) : k-4+opp≤outside := by omega

omit [DecidableEq L] in
/-- Every deficient leaf set for this particular anchored copy gives signed
parent capacities. At two omissions, any three selected parents of one sign
form a cyclic module of the entire host. -/
theorem readObstruction (G : Digraph V) [DecidableRel G.Adj] (key : L → P × Bool)
    (f : P → V) (inj : Function.Injective f) {n : ℕ}
    (order : Fintype.card P + Fintype.card L = n)
    (host : Fintype.card V = 2*n-2) (hk : 5≤Fintype.card L)
    (t : G.IsTournament) (hs : semi G (n-5)) (pin : P × Bool)
    (high : n-1 ≤ (univ.filter ((signed G pin.2).Adj (f pin.1))).card)
    (S : Finset L) (fail : (S.biUnion (choices G key f)).card < S.card) :
    Obstruction key pin S ∧ (Fintype.card L-S.card=2 →
      ∀ b i j z, i≠j → i≠z → j≠z →
        (i,b) ∈ S.image key → (j,b) ∈ S.image key → (z,b) ∈ S.image key →
          Bad G.Adj (f i) (f j) (f z)) := by
  classical
  let k := Fintype.card L
  let K := used f
  let F := free f
  let U := S.biUnion (choices G key f)
  let d := k-S.card
  change U.card<S.card at fail
  have ks : S.card≤k := card_le_univ S
  have szK : K.card = Fintype.card P := by rw [show K=univ.image f from rfl,card_image_of_injective _ inj,card_univ]
  have szF : F.card = 2*n-2-Fintype.card P := by
    rw [show F=univ\K from rfl,card_sdiff_of_subset (subset_univ _),card_univ,host,szK]
  have inK (p : P) : f p ∈ K := mem_image_of_mem _ (mem_univ _)
  have Kpos : 0 < K.card := card_pos.mpr ⟨_,inK pin.1⟩
  have orders : K.card + k = n := by rw [szK]; exact order
  have candidates {e : P × Bool} (he : e ∈ S.image key) :
      F.filter ((signed G e.2).Adj (f e.1)) ⊆ U := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp he
    exact subset_biUnion_of_mem (choices G key f) hl
  have split (b : Bool) (p : P) := splitCount K ((signed G b).Adj (f p))
  have tally (b : Bool) (p : P) := degree_sum_finset (tour t b) K _ (inK p)
  have supply (b : Bool) (p : P) : k-4 + (K.filter (fun z => (signed G b).Adj z (f p))).card ≤
      (F.filter ((signed G b).Adj (f p))).card := by
    have sr : n-5≤(univ.filter ((signed G b).Adj (f p))).card := by
      cases b
      · exact (hs _).2
      · exact (hs _).1
    have a := split b p; have h := tally b p
    change (F.filter _).card + (K.filter _).card = _ at a
    exact supply_arith orders hk Kpos sr h a
  have upper {p : P} {b : Bool} (mem : (p,b)∈S.image key) :
      (K.filter (fun z => (signed G b).Adj z (f p))).card ≤ 3-d := by
    have a := supply b p
    have c := card_le_card (candidates mem)
    change (F.filter ((signed G b).Adj (f p))).card ≤ U.card at c
    dsimp only [d,k] at *; omega
  have excluded : pin∉S.image key := by
    intro mem
    have le := card_le_card (candidates mem)
    have a := split pin.2 pin.1; have h := tally pin.2 pin.1
    change (F.filter _).card + (K.filter _).card = _ at a
    have ext : (F.filter ((signed G pin.2).Adj (f pin.1))).card ≤ U.card := le
    omega
  have sep (p : P) (a : (p,true)∈S.image key) (b : (p,false)∈S.image key) : False := by
    have sub : F⊆U := by
      intro z hz
      have nz : f p≠z := fun eq => (mem_sdiff.mp hz).2 (eq ▸ inK p)
      by_cases ed : G.Adj (f p) z
      · exact candidates a (mem_filter.mpr ⟨hz,ed⟩)
      · exact candidates b (mem_filter.mpr ⟨hz,(t.2 z _ nz.symm).mpr ed⟩)
    have le := card_le_card sub
    dsimp only [k] at ks; omega
  obtain ⟨l,hl⟩ := card_pos.mp (show 0<S.card by omega)
  have a := supply (key l).2 (key l).1
  have c := card_le_card (candidates (mem_image_of_mem key hl))
  have few : d<4 := by dsimp only [d,k] at *; omega
  have cap (b : Bool) : (groups key S b).card ≤ 2*(3-d)+1 := by
    let Q := groups key S b
    let g (e : P × Bool) := f e.1
    let H := Q.image g
    have sz : H.card=Q.card := card_image_of_injOn (by
      intro x hx y hy h
      exact Prod.ext (inj h) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    have sub : H ⊆ K := by intro v hv; obtain ⟨x,_,rfl⟩ := mem_image.mp hv; exact inK _
    have le : ∑ v ∈ H, (H.filter fun x => (signed G b).Adj x v).card ≤ ∑ _v ∈ H, (3-d) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨⟨p,s⟩,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨mem,eq⟩ := mem_filter.mp hp
      dsimp at eq; subst s
      exact (card_le_card (filter_subset_filter _ sub)).trans (upper mem)
    simp only [sum_const,smul_eq_mul] at le
    have total := two_mul_sum_inDeg_finset (tour t b) H
    apply parent_bound Q.card (3-d) 0
    rw [←sz]
    rw [Nat.mul_zero,Nat.add_zero,←total,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 le
  refine ⟨⟨excluded,sep,few,cap⟩,?_⟩
  intro dd b i j z ij iz jz im jm zm
  let R (x y : V) := decide ((signed G b).Adj y x)
  have opp (x y : V) (ne : x≠y) : R x y = !(R y x) := by
    exact boolOpp (tour t b) x y ne
  have cnt (B : Finset V) (p : V → Prop) [DecidablePred p] :
      B.toList.countP (fun v => decide (p v)) = (B.filter p).card := by
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.filter_sublist.nodup B.nodup_toList)]
    congr 1; ext v; simp
  have each (v : V) (hv : v=f i ∨ v=f j ∨ v=f z) :
      v∈K ∧ k-4+(K.filter (fun x => (signed G b).Adj x v)).card ≤ (F.filter ((signed G b).Adj v)).card ∧
      F.filter ((signed G b).Adj v) ⊆ U := by
    rcases hv with rfl|rfl|rfl
    · exact ⟨inK _,supply b _,candidates im⟩
    · exact ⟨inK _,supply b _,candidates jm⟩
    · exact ⟨inK _,supply b _,candidates zm⟩
  have tri := hallTriangleAt (k-4) R opp K.toList F.toList U.toList F.nodup_toList
    (fun x => by by_cases h : x∈K <;> simp [F,free,K] at h ⊢ <;> tauto)
    (by rw [length_toList]; change k-S.card=2 at dd; omega)
    (f i) (f j) (f z) (fun e => ij (inj e)) (fun e => iz (inj e)) (fun e => jz (inj e))
    (fun v hv => mem_toList.mpr (each _ hv).1)
    (fun v hv => by simpa only [R,cnt] using (each _ hv).2.1)
    (fun v hv x hx => by
      obtain ⟨mem,edge⟩ := List.mem_filter.mp hx
      exact mem_toList.mpr ((each _ hv).2.2 (mem_filter.mpr ⟨mem_toList.mp mem,of_decide_eq_true edge⟩)))
  have rev : Bad (fun x y => (signed G b).Adj y x) (f i) (f j) (f z) := by
    simpa only [R,decide_eq_true_eq] using tri
  cases b
  · exact rev
  · exact badReverse t rev
end Sumner.Repeated
