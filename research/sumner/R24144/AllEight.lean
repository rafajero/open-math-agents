import Detour
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers
open private highExists from SelectCore
open private room partition weightBound oneSide sidePartition from Families
namespace Sumner.Repeated
variable {P L V : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] {C : Digraph P} [DecidableRel C.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

private theorem twoOfSide (key : L → P × Bool) (U : Finset L) (size : 2<(U.image key).card) :
    ∃ b x y, x≠y ∧ (x,b)∈U.image key ∧ (y,b)∈U.image key := by
  classical
  have part := partition key U
  have big : ∃ b,(groups key U b).card>1 := by
    by_contra! h
    have := h true; have := h false; omega
  obtain ⟨b,big⟩ := big
  obtain ⟨⟨x,c⟩,⟨y,d⟩,hx,hy,ne⟩ := one_lt_card_iff.mp big
  obtain ⟨ix,hc⟩ := mem_filter.mp hx
  change c=b at hc; subst b
  obtain ⟨iy,hd⟩ := mem_filter.mp hy
  change d=c at hd; subst d
  exact ⟨c,x,y,fun eq => ne (by rw [eq]),ix,iy⟩

theorem selectEightRepeated (tree : IsOrientedTree C) (key : L → P × Bool)
    (order : Fintype.card P+Fintype.card L=n) (host : Fintype.card V=2*n-2)
    (hk : Fintype.card L=8) (t : G.IsTournament) (hs : semi G (n-5))
    (rep : ¬Function.Injective (fun l => (key l).1)) : ∃ f : Copy C G, score C G key f=0 := by
  classical
  by_contra none
  have plain (e : P × Bool) : ∃ S, Obstruction key e S := by
    obtain ⟨v,hv⟩ := highExists (by omega) host t e.2
    obtain ⟨f,root⟩ := rootedCore tree order (by omega) t hs e.1 v
    have no := fun h => none ⟨f,(zero_iff_hall _).mpr h⟩
    change ¬∀ S : Finset L, S.card ≤ (S.biUnion (choices G key (fun p => f.val p))).card at no
    push Not at no
    obtain ⟨S,fail⟩ := no
    exact ⟨S,(readObstruction G key _ f.property order host (by omega) t hs e (root ▸ hv) S fail).1⟩
  have alive : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e,he,mx⟩ := exists_max_image (univ.image key) (fun x => (fiber key x).card)
    (univ_nonempty.image key)
  let w := (fiber key e).card
  have bound (x : P × Bool) : (fiber key x).card≤w := by
    by_cases hx : x∈univ.image key
    · exact mx x hx
    · have z : fiber key x=∅ := eq_empty_iff_forall_notMem.mpr (fun l h =>
          hx ((mem_filter.mp h).2 ▸ mem_image_of_mem key (mem_univ l)))
      simp [z]
  obtain ⟨S,o⟩ := plain e
  have rr := (room key o).2
  change w≤_ at rr
  have few := o.few
  by_cases high : 3≤w
  · have d : Fintype.card L-S.card=3 := by omega
    have cap (b) : (groups key S b).card≤1 := by simpa [d] using o.capacity b
    have both (b) : (groups key S b).Nonempty := by
      apply card_pos.mp
      have split := sidePartition key S b
      have a := oneSide key S b 3 (fun p _ => (bound p).trans (by omega))
      have c := oneSide key S (!b) 3 (fun p _ => (bound p).trans (by omega))
      have := cap b; have := cap (!b); omega
    obtain ⟨⟨x,b⟩,hx⟩ := both true
    obtain ⟨⟨y,c⟩,hy⟩ := both false
    obtain ⟨ix,hb⟩ := mem_filter.mp hx
    obtain ⟨iy,hc⟩ := mem_filter.mp hy
    change b=true at hb; change c=false at hc; subst b; subst c
    exact none (selectTriple tree key order host hk t hs e high x y
      (fun eq => o.separate y (eq ▸ ix) iy) (image_subset_image (subset_univ S) ix)
      (image_subset_image (subset_univ S) iy) (fun h => o.omitted (h ▸ ix)) (fun h => o.omitted (h ▸ iy)))
  by_cases dbl : w=2
  · have lim p := (bound p).trans (show w≤2 by omega)
    obtain ⟨d,eq⟩ := two_fixed key (by omega) lim dbl o
    have size := weightBound key S 2 (fun p _ => lim p)
    obtain ⟨b,x,y,xy,ix,iy⟩ := twoOfSide key S (by omega)
    exact none (selectDouble tree key order host hk t hs lim e dbl b x y xy (eq ▸ ix) (eq ▸ iy))
  have inj : Function.Injective key := by
    intro i j h
    by_contra ne
    have sub : ({i,j}:Finset L) ⊆ fiber key (key i) := by
      intro l hl; rcases mem_insert.mp hl with rfl|h' <;> simp_all [fiber]
    have c := card_le_card sub
    rw [card_pair ne] at c
    have := bound (key i); omega
  obtain ⟨i,j,ij,same⟩ : ∃ i j, i≠j ∧ (key i).1=(key j).1 := by
    by_contra! h; exact rep (fun i j q => by by_contra ne; exact h i j ne q)
  let A := (univ.erase i).erase j
  have ac : A.card=6 := by simp [A,card_erase_of_mem,ij,Ne.symm ij,hk]
  obtain ⟨r,hr⟩ := card_pos.mp (show 0<A.card by omega)
  let U := A.erase r
  have uc : (U.image key).card=5 := by simp [U,card_image_of_injective _ inj,card_erase_of_mem hr,ac]
  obtain ⟨b,x,y,xy,hx,hy⟩ := twoOfSide key U (by omega)
  apply none
  apply selectForcedPair tree key order host hk t hs (key r) b x y xy
  intro Q obs
  have omitted : r∉Q := fun h => obs.omitted (mem_image_of_mem _ h)
  have apart : i∉Q ∨ j∉Q := by
    by_contra! h
    have a := mem_image_of_mem key h.1
    have c := mem_image_of_mem key h.2
    have diff : (key i).2≠(key j).2 := fun eq => ij (inj (Prod.ext same eq))
    generalize ei : key i = u at a same diff
    generalize ej : key j = v at c same diff
    obtain ⟨p,sg⟩ := u; obtain ⟨q,z⟩ := v
    dsimp at same diff; subst q
    cases sg <;> cases z <;> first | contradiction | exact obs.separate p a c | exact obs.separate p c a
  have low : Fintype.card L-Q.card≤2 := by
    have d := obs.few
    by_contra! ov
    have eq : Fintype.card L-Q.card=3 := by omega
    have a := obs.capacity true; have c := obs.capacity false
    rw [eq] at a c
    have z := partition key Q
    rw [card_image_of_injective _ inj] at z
    omega
  have ri : r≠i := (mem_erase.mp (mem_erase.mp hr).2).1
  have rj : r≠j := (mem_erase.mp hr).1
  have claim (s : L) (rs : r≠s) (out : s∉Q) : Q=(univ.erase r).erase s := by
    have sub : Q ⊆ (univ.erase r).erase s := by intro z hz; exact mem_erase.mpr ⟨fun eq => out (eq ▸ hz),mem_erase.mpr ⟨fun eq => omitted (eq ▸ hz),mem_univ _⟩⟩
    apply eq_of_subset_of_card_le sub
    simp [card_erase_of_mem,rs,Ne.symm rs,hk]; omega
  have finish (s : L) (rs : r≠s) (out : s∉Q) (mem : s=i ∨ s=j) :
      Q.card≤6 ∧ (x,b)∈Q.image key ∧ (y,b)∈Q.image key := by
    rw [claim s rs out]
    have sub : U ⊆ (univ.erase r).erase s := by rcases mem with rfl|rfl <;> intro z hz <;> simp_all [U,A]
    exact ⟨by simp [card_erase_of_mem,rs,Ne.symm rs,hk],image_subset_image sub hx,image_subset_image sub hy⟩
  exact apart.elim (fun hi => finish i ri hi (Or.inl rfl)) (fun hj => finish j rj hj (Or.inr rfl))
end Sumner.Repeated
