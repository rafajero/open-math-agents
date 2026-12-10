import GreedyAbsorption
import QuartetClasses
import OfficialRootPin

open Finset SumnerUniversalTournamentConjecture

namespace SumnerLowDegree.QuartetBalance
open Degrees SinkRelayBand HallCut FanResidual

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj] {n : ℕ}

abbrev width (G : Digraph V) [DecidableRel G.Adj] (v x : V) :=
  #(out G.Adj (out G.Adj univ v) x)

def countWidth (G : Digraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) :=
  #((inc G.Adj univ v).filter fun x => width G v x = k)

/-- The six arcs inside the quartet and all arcs across the cut give an exact identity. -/
theorem score_width_identity (tour : G.IsTournament) (v : V) (four : #(out G.Adj univ v) = 4) :
    (∑ q ∈ out G.Adj univ v, #(out G.Adj univ q)) +
      (∑ x ∈ inc G.Adj univ v, width G v x) = 4 * #(inc G.Adj univ v) + 6 := by
  classical
  let Q := out G.Adj univ v
  let I := inc G.Adj univ v
  have cardQ : Q.card = 4 := four
  have notI : v ∉ I := fun h => tour.1 v (mem_filter.mp h).2
  have comp : Qᶜ = insert v I := by
    ext x
    by_cases xv : x = v
    · subst x
      simp [Q,out,tour.1]
    · simp [Q,I,out,inc,xv,(tour.2 x v xv)]
  have noV : inc G.Adj Q v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q h
    obtain ⟨hq,qv⟩ := mem_filter.mp h
    have vq := (mem_filter.mp hq).2
    exact (tour.2 v q (fun e => tour.1 q (e ▸ vq))).mp vq qv
  have sumQ := GreedyAbsorption.sum_global_outdegrees_decomposition tour Q
  rw [cardQ,comp,sum_insert notI,noV,card_empty,zero_add] at sumQ
  have cross (x : V) (hx : x ∈ I) : #(inc G.Adj Q x) + width G v x = 4 := by
    have dis : x ∉ Q := by
      have xv := (mem_filter.mp hx).2
      exact fun h => (tour.2 x v (fun e => tour.1 v (e ▸ xv))).mp xv (mem_filter.mp h).2
    have rest : inc G.Adj Q x = Q \ out G.Adj Q x := by
      ext q
      by_cases hq : q ∈ Q
      · have xq : x ≠ q := fun e => dis (e ▸ hq)
        simp [inc,out,hq,(tour.2 q x xq.symm)]
      · simp [inc,out,hq]
    have sub : out G.Adj Q x ⊆ Q := filter_subset _ _
    rw [rest,card_sdiff_of_subset sub]
    have small := card_le_card sub
    change Q.card - #(out G.Adj Q x) + #(out G.Adj Q x) = 4
    omega
  have sumI := sum_congr (s₁ := I) rfl cross
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at sumI
  change (∑ q ∈ Q, #(out G.Adj univ q)) + (∑ x ∈ I, width G v x) = 4 * I.card + 6
  omega

/-- In a failed induction step, remote sink leaves and the indegree of their
chosen comparison parent each add four to the minimum sum of ordinary widths. -/
theorem total_width_of_failure (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (p s a t : W) (st : s ≠ t) (ps : D.Adj p s) (at' : D.Adj a t)
    (sLeaf : (∀ x, D.Adj x s → x = p) ∧ (∀ x, ¬ D.Adj s x))
    (tLeaf : (∀ x, D.Adj x t → x = a) ∧ (∀ x, ¬ D.Adj t x))
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G) :
    2 * #(inc G.Adj univ v) + 4 * (#(inc D.Adj univ p) + #(remote D p)) ≤
      ∑ x ∈ inc G.Adj univ v, width G v x := by
  let Q := out G.Adj univ v
  have cardQ : Q.card = 4 := four
  have bounds := sum_le_sum (s := Q) (g := fun _ => n) (fun q hq =>
    bound_for_every_successor hn ih pat tree host tour p s a t st ps at' sLeaf tLeaf
      v q four.le (mem_filter.mp hq).2 bad)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,cardQ] at bounds
  have identity := score_width_identity tour v four
  change (∑ q ∈ Q, #(out G.Adj univ q)) + _ = _ at identity
  have size := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at size
  omega

omit [DecidableEq V] in
/-- Count the two sides of the excess above width two by the five width classes. -/
theorem width_class_balance (v : V) (four : #(out G.Adj univ v) = 4) (k : ℕ)
    (total : 2 * #(inc G.Adj univ v) + k ≤ ∑ x ∈ inc G.Adj univ v, width G v x) :
    2 * countWidth G v 0 + countWidth G v 1 + k ≤ countWidth G v 3 + 2 * countWidth G v 4 := by
  classical
  let I := inc G.Adj univ v
  let w := width G v
  have per (x : V) (_ : x ∈ I) :
      w x + 2 * (if w x = 0 then 1 else 0) + (if w x = 1 then 1 else 0) =
      2 + (if w x = 3 then 1 else 0) + 2 * (if w x = 4 then 1 else 0) := by
    have hi : w x ≤ 4 := (card_le_card (filter_subset _ _)).trans four.le
    have range : w x = 0 ∨ w x = 1 ∨ w x = 2 ∨ w x = 3 ∨ w x = 4 := by omega
    rcases range with h|h|h|h|h <;> rw [h] <;> decide
  have identity := sum_congr (s₁ := I) rfl per
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,← card_filter] at identity
  change 2 * I.card + k ≤ ∑ x ∈ I, w x at total
  unfold countWidth
  change 2 * #(I.filter fun x => w x = 0) + #(I.filter fun x => w x = 1) + k ≤
    #(I.filter fun x => w x = 3) + 2 * #(I.filter fun x => w x = 4)
  omega

/-- Distinct deferred parents supply two independent width-one vertices per color. -/
theorem eight_singletons {L : Finset W} (hn : 4 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W=n) (tree : IsOrientedTree D) (host : Fintype.card V=2*n-2)
    (tour : G.IsTournament) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (two : L.card=2) (P : LeafPlan D L) (pure : ∀ l, P.sink l = true)
    (i j : L) (diff : P.parent i ≠ P.parent j) (v : V) (four : #(out G.Adj univ v)=4)
    (bad : ¬ Embeds D G) : 8 ≤ countWidth G v 1 := by
  classical
  let Q := out G.Adj univ v
  have cardQ : Q.card = 4 := four
  have disjoint : (Q : Set V).PairwiseDisjoint (QuartetClasses.colorClass G v) :=
    fun _ _ _ _ ne => QuartetClasses.colorClass_disjoint v ne
  have sub : Q.biUnion (QuartetClasses.colorClass G v) ⊆
      (inc G.Adj univ v).filter fun x => width G v x = 1 := by
    intro x hx
    obtain ⟨q,_,hit⟩ := mem_biUnion.mp hx
    obtain ⟨hi,one⟩ := mem_filter.mp hit
    exact mem_filter.mpr ⟨hi,by simp only [width,one,card_singleton]⟩
  have noPin : ¬ HasPinnedSink D G v := by
    rintro ⟨_,_,_,F,fi,_⟩
    exact bad ⟨F,fi⟩
  have bound := sum_le_sum (s := Q) (f := fun _ => 2) (fun q hq =>
    QuartetClasses.two_in_every_color_class hn ih pat tree host tour exc two P pure i j diff
      v q four.le (mem_filter.mp hq).2 noPin)
  rw [← card_biUnion disjoint] at bound
  simpa [cardQ,countWidth] using bound.trans (card_le_card sub)

/-- A leaf outside a terminal fan has a parent whose remote set contains
at least the five children of the fan. -/
theorem remote_witness_of_failure (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G) :
    ∃ a s p t : W, a ≠ p ∧ s ≠ t ∧ D.Adj a s ∧ D.Adj p t ∧
      ((∀ x, D.Adj x s → x = a) ∧ (∀ x, ¬ D.Adj s x)) ∧
      ((∀ x, D.Adj x t → x = p) ∧ (∀ x, ¬ D.Adj t x)) ∧ 5 ≤ #(remote D a) := by
  classical
  obtain ⟨⟨p,fan⟩,all⟩ := LastParent.terminal_parent_of_nonembedding hn ih pat tree host tour heart exc v four bad
  have five := all p fan.1 fan.2
  obtain ⟨t,pt⟩ := fan.1
  obtain ⟨s,kept,sink⟩ := outside_sink_of_no_heart tree p fan (by omega) heart
  have ps := (TerminalFanGlue.mem_pruned.mp kept).2
  have allSinks := (FourResidual.constraints_of_nonembedding hn ih pat tree host tour heart exc v four bad).1
  obtain ⟨a,only⟩ := card_eq_one.mp (allSinks s sink)
  have as' : D.Adj a s :=
    (mem_filter.mp (show a ∈ ({z | D.Adj z s} : Finset W) from only.symm ▸ mem_singleton_self a)).2
  have ap : a ≠ p := fun eq => ps (eq ▸ as')
  have st : s ≠ t := fun eq => ps (eq.symm ▸ pt)
  have leaf : (∀ x, D.Adj x s → x = a) ∧ (∀ x, ¬ D.Adj s x) := by
    refine ⟨fun x h => mem_singleton.mp ?_,sink⟩
    exact only ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : x ∈ ({z | D.Adj z s} : Finset W))
  have fanRemote : out D.Adj univ p ⊆ remote D a := by
    intro y hy
    have py := (mem_filter.mp hy).2
    obtain ⟨unique,stop⟩ := fan.2 y py
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,allSinks y stop,stop⟩,fun ay => ap (unique a ay)⟩
  exact ⟨a,s,p,t,ap,st,as',pt,leaf,fan.2 t pt,five.trans (card_le_card fanRemote)⟩

/-- Global score and internal quartet score determine exactly how many
ordinary vertices beat an individual color. -/
theorem column_identity (tour : G.IsTournament) (v q : V) (vq : G.Adj v q) :
    #(out G.Adj univ q) + #(inc G.Adj (inc G.Adj univ v) q) =
      #(inc G.Adj univ v) + #(out G.Adj (out G.Adj univ v) q) := by
  classical
  let Q := out G.Adj univ v
  let I := inc G.Adj univ v
  have qQ : q ∈ Q := mem_filter.mpr ⟨mem_univ _,vq⟩
  have qv : ¬ G.Adj q v := (tour.2 v q (fun e => tour.1 q (e ▸ vq))).mp vq
  have notI : q ∉ I := fun h => qv (mem_filter.mp h).2
  have comp : Qᶜ = insert v I := by
    ext x
    by_cases xv : x = v
    · subst x
      simp [Q,out,tour.1]
    · simp [Q,I,out,inc,xv,(tour.2 x v xv)]
  have split : out G.Adj univ q = out G.Adj Q q ∪ out G.Adj Qᶜ q := by
    simp only [out, ← filter_union, union_compl]
  have dis : Disjoint (out G.Adj Q q) (out G.Adj Qᶜ q) :=
    disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)
  have outside : out G.Adj Qᶜ q = out G.Adj I q := by simp only [comp,out,filter_insert,if_neg qv]
  have rest : inc G.Adj I q = I \ out G.Adj I q := by
    ext x
    by_cases hx : x ∈ I
    · have qx : q ≠ x := fun e => notI (e ▸ hx)
      simp [inc,out,hx,(tour.2 x q qx.symm)]
    · simp [inc,out,hx]
  have sub : out G.Adj I q ⊆ I := filter_subset _ _
  have lo := card_le_card sub
  change #(out G.Adj univ q) + #(inc G.Adj I q) = I.card + #(out G.Adj Q q)
  rw [split,card_union_of_disjoint dis,outside,rest,card_sdiff_of_subset sub]
  omega

/-- Ordered by internal score, every color must have at least n plus that score
ordinary predecessors. -/
theorem official_column_lower_bound (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G) (q : V) (vq : G.Adj v q) :
    n + #(out G.Adj (out G.Adj univ v) q) ≤ #(inc G.Adj (inc G.Adj univ v) q) := by
  obtain ⟨a,s,p,t,_,st,as',pt,leaf,leafT,large⟩ :=
    remote_witness_of_failure hn ih pat tree host tour heart exc v four bad
  have upper := bound_for_every_successor (by omega) ih pat tree host tour a s p t st as' pt
    leaf leafT v q four.le vq bad
  have col := column_identity tour v q vq
  have size := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at size
  omega

private theorem two_leaf_plan (tree : IsOrientedTree D) (size : 3 ≤ Fintype.card W)
    {a s p t : W} (ap : a ≠ p) (st : s ≠ t) (as' : D.Adj a s) (pt : D.Adj p t)
    (leaf : (∀ x, D.Adj x s → x = a) ∧ (∀ x, ¬ D.Adj s x))
    (leafT : (∀ x, D.Adj x t → x = p) ∧ (∀ x, ¬ D.Adj t x)) :
    ∃ L : Finset W, L.card = 2 ∧ ∃ P : LeafPlan D L,
      (∀ l, P.sink l = true) ∧ ∃ i j : L, P.parent i ≠ P.parent j := by
  classical
  let L : Finset W := {s,t}
  have two : L.card = 2 := card_pair st
  have leaves (x : W) (hx : x ∈ L) : #{z | D.Adj z x} = 1 ∧ ∀ z, ¬ D.Adj x z := by
    have withParent {x b : W} (arc : D.Adj b x)
        (h : (∀ z, D.Adj z x → z = b) ∧ (∀ z, ¬ D.Adj x z)) :
        #{z | D.Adj z x} = 1 ∧ ∀ z, ¬ D.Adj x z := by
      refine ⟨card_eq_one.mpr ⟨b,?_⟩,h.2⟩
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨h.1 z,fun e => e.symm ▸ arc⟩
    rcases (mem_insert.mp hx) with rfl | h
    · exact withParent as' leaf
    · exact (mem_singleton.mp h).symm ▸ withParent pt leafT
  obtain ⟨P,pure,i,j,diff⟩ := exists_sink_leaf_plan_with_distinct_parents tree size leaves
    (show s ∈ L by simp [L]) (show t ∈ L by simp [L]) as' pt ap
  exact ⟨L,two,P,pure,i,j,diff⟩

/-- Any two colors are beaten simultaneously by at least eleven ordinary
vertices plus their two internal scores. The width-one classes for the
other two colors are disjoint from both columns. -/
theorem official_pair_lower_bound (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G)
    (q r : V) (qr : q ≠ r) (vq : G.Adj v q) (vr : G.Adj v r) :
    11 + #(out G.Adj (out G.Adj univ v) q) + #(out G.Adj (out G.Adj univ v) r) ≤
      #(inc G.Adj (inc G.Adj univ v) q ∩ inc G.Adj (inc G.Adj univ v) r) := by
  classical
  obtain ⟨a,s,p,t,ap,st,as',pt,leaf,leafT,_⟩ :=
    remote_witness_of_failure hn ih pat tree host tour heart exc v four bad
  obtain ⟨L,two,P,pure,i,j,diff⟩ := two_leaf_plan tree (by omega) ap st as' pt leaf leafT
  have noPin : ¬ HasPinnedSink D G v := by
    rintro ⟨_,_,_,F,fi,_⟩
    exact bad ⟨F,fi⟩
  let Q := out G.Adj univ v
  let I := inc G.Adj univ v
  let A (z : V) := inc G.Adj I z
  let T := Q \ {q,r}
  have subPair : ({q,r} : Finset V) ⊆ Q := insert_subset
    (mem_filter.mpr ⟨mem_univ _,vq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,vr⟩))
  have stwo : T.card = 2 := by
    change #(Q \ {q,r}) = 2
    rw [card_sdiff_of_subset subPair,card_pair qr,show Q.card=4 from four]
  have disjoint : (T : Set V).PairwiseDisjoint (QuartetClasses.colorClass G v) :=
    fun _ _ _ _ ne => QuartetClasses.colorClass_disjoint v ne
  have total := sum_le_sum (s := T) (f := fun _ => 2) (fun z hz =>
    QuartetClasses.two_in_every_color_class (by omega) ih pat tree host tour exc two P pure i j diff
      v z four.le (mem_filter.mp (mem_sdiff.mp hz).1).2 noPin)
  rw [← card_biUnion disjoint] at total
  have fourUnused : 4 ≤ #(T.biUnion (QuartetClasses.colorClass G v)) := by simpa [stwo] using total
  have misses : T.biUnion (QuartetClasses.colorClass G v) ⊆ I \ (A q ∪ A r) := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
    obtain ⟨inI,only⟩ := mem_filter.mp hx
    have ne : z ≠ q ∧ z ≠ r := by simpa using (mem_sdiff.mp hz).2
    have all {b : V} (vb : G.Adj v b) (hit : x ∈ A b) : b = z :=
      mem_singleton.mp (only ▸ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,vb⟩,(mem_filter.mp hit).2⟩ :
        b ∈ out G.Adj Q x))
    exact mem_sdiff.mpr ⟨inI,fun h => (mem_union.mp h).elim (fun hit => ne.1 (all vq hit).symm)
      (fun hit => ne.2 (all vr hit).symm)⟩
  have fourMissing := fourUnused.trans (card_le_card misses)
  have contained : A q ∪ A r ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [card_sdiff_of_subset contained] at fourMissing
  have count := card_union_add_card_inter (A q) (A r)
  have col (z : V) (vz : G.Adj v z) : n + #(out G.Adj Q z) ≤ #(A z) :=
    official_column_lower_bound hn ih pat tree host tour heart exc v four bad z vz
  have cq := col q vq
  have cr := col r vr
  have size := Degrees.split G.Adj tour (mem_univ v)
  rw [card_univ,host,four] at size
  change 4 + I.card + 1 = _ at size
  change 11 + #(out G.Adj Q q) + #(out G.Adj Q r) ≤ #(A q ∩ A r)
  omega

/-- In the official outdegree-four branch, even the remote leaves of one other
parent force an excess of at least twenty. Four color classes contribute at
least eight width-one predecessors. -/
theorem official_width_distribution (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (four : #(out G.Adj univ v) = 4) (bad : ¬ Embeds D G) :
    8 ≤ countWidth G v 1 ∧ 2 * #(inc G.Adj univ v) + 20 ≤ (∑ x ∈ inc G.Adj univ v, width G v x) ∧
      2 * countWidth G v 0 + countWidth G v 1 + 20 ≤ countWidth G v 3 + 2 * countWidth G v 4 := by
  classical
  obtain ⟨a,s,p,t,ap,st,as',pt,leaf,leafT,large⟩ :=
    remote_witness_of_failure hn ih pat tree host tour heart exc v four bad
  have sum := total_width_of_failure (by omega) ih pat tree host tour a s p t st as' pt leaf
    leafT v four bad
  have total : 2 * #(inc G.Adj univ v) + 20 ≤ ∑ x ∈ inc G.Adj univ v, width G v x := by omega
  obtain ⟨L,two,P,pure,i,j,diff⟩ := two_leaf_plan tree (by omega) ap st as' pt leaf leafT
  exact ⟨eight_singletons (by omega) ih pat tree host tour exc two P pure i j diff v four bad,
    total,width_class_balance v four 20 total⟩

/-- Fewer than 28 weighted wide vertices suffice for embedding every tree in the
official branch. Each width-three vertex has weight one, and each width-four
vertex has weight two. -/
theorem embeds_of_few_wide (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (four : #(out G.Adj univ v) = 4)
    (few : countWidth G v 3 + 2 * countWidth G v 4 < 28) : Embeds D G := by
  by_contra bad
  obtain ⟨eight,_,balance⟩ := official_width_distribution hn ih pat tree host tour heart exc v four bad
  omega

/-- In particular, a quartet of maximum ordinary width two admits every tree in
the official branch, independently of the oriented degrees of its sources. -/
theorem embeds_of_width_two (hn : 7 ≤ n) (ih : Induction.SmallerSumner n)
    (pat : Fintype.card W = n) (tree : IsOrientedTree D)
    (host : Fintype.card V = 2*n-2) (tour : G.IsTournament)
    (heart : ¬ Heart220.HasFourHeart D) (exc : AbsorbingPairs.NoSinkAbsorption G D n)
    (v : V) (four : #(out G.Adj univ v) = 4)
    (cap : ∀ x ∈ inc G.Adj univ v, width G v x ≤ 2) : Embeds D G := by
  by_contra bad
  have total := (official_width_distribution hn ih pat tree host tour heart exc v four bad).2.1
  have upper := sum_le_sum (s := inc G.Adj univ v) (g := fun _ => 2) cap
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at upper
  omega

#print axioms score_width_identity
#print axioms total_width_of_failure
#print axioms width_class_balance
#print axioms eight_singletons
#print axioms remote_witness_of_failure
#print axioms column_identity
#print axioms official_column_lower_bound
#print axioms official_pair_lower_bound
#print axioms official_width_distribution
#print axioms embeds_of_few_wide
#print axioms embeds_of_width_two
end SumnerLowDegree.QuartetBalance
