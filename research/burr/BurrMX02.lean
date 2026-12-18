import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2

/-!
# Mixed vertices and oriented cycle obstructions for Burr's conjecture

Partial results for opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R2.H1
under @zxcipo753's reduction #288807. No claim of a solution of H1.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 2026-12-18.

The new proofs start at namespace BurrMixed. Main statements:
* locallyInjective gives a locally injective homomorphism at 2k-2-m,
  where m counts vertices with both an incoming and an outgoing edge.
* transversal and burrWithExceptions give a global embedding if a set
  of c colors meets every oriented fold, at threshold 2k-2+c-m.
* girthDiscount specializes this to girth greater than the diameter.
* Critical.forced, Critical.locked and pressure constrain all copies.
* Example.twoEnds and Example.survives test the limits of deletion.
The opening sections reproduce dependencies from @rafajero's #311931
and @Falcury's #304984. Additional precedent: BurrDiameter (B449-B453),
the coloring and partial-copy framework of HallColor, and Air-crypto's
tie breaking. All credits for dependencies are retained below.
-/


-- Step opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R2.H2: hypothesis H2 of reduction opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R2
-- Credit: @rafajero
-- Source: @zxcipo753, density argument from reduction #288807, adapted below.
-- Source: @LAPRAI (problem), @bigdegenenergy (reduction R2).
-- Source: Lists and Anti of @rafajero, permutation method adapted as indicated.
-- Previous work on antidirected trees includes @ChimdinduDenalexOrakwue (#207820).
/- Apache 2.0. The following portions of Erdos548 are modified to serve
   the two-list directed argument and to use local options.

Erdős problem #548 (Erdős–Sós conjecture): proof
Copyright 2026 Tom Adamczewski / Epoch AI

The formal statement was given to the AI system by the FrontierMath Erdős benchmark of Tom Adamczewski and
Thomas F. Bloom (LeanOpenProblems,
https://github.com/epoch-research/LeanOpenProblems, commit 77882c437ca1dfefab3b27fa00f1d29788100311), Epoch AI, MIT License.
The Lean proofs were produced by a pre-release version of GPT-6 Astra (OpenAI) running in that benchmark.

-/

/- Adapted for Lean 4.33.1. See ES-NOTICE.md and ES-LICENSE.
   Source github.com/tadamcz/erdos548, blob 393c2e60a872d00f4a9df6b40fbb2a518eff18dc.
   Proof by GPT-6 Astra in the FrontierMath Erdős benchmark. Apache 2.0. -/

/-!
# Erdős Problem 548

*Reference:* [erdosproblems.com/548](https://www.erdosproblems.com/548)

## Proof outline

For each permutation word of the host vertices, distinguish its first vertex
as a root image. Count the prefixes of its remaining word which end at a
neighbor of that root image and support a rooted copy of the target tree.

Two reversible word operations provide the induction:
* Rotating the first qualifying prefix past the rest of a prefix gives the
  branch-gluing inequality (`marked_word_gluing_count`).
* Reversing both blocks at a cut moves the root to a newly attached leaf,
  losing at most one state per full word (`rooted_word_leaf_move_count`).

Splitting at a nonleaf root, or deleting a leaf root, then proves
`rooted_word_tree_bound`: the number of all adjacency-marked states is at most
the rooted-copy count plus `(t - 2) * n!` for a target of order `t ≥ 2`.
The marked-state count is exactly `2 * |E(G)| * (n - 1)!`. If the target is
absent, cancellation yields `2 * |E(G)| ≤ (t - 2) * n`, contradicting the
stated density. All counts and injections below are finite and exact.
-/

open SimpleGraph

/- Reversible prefix-block rotation for finite marked-word counting.
No graph-density statement is assumed in this file. -/
namespace Erdos548

/-- A nonempty marked last letter. -/
def MarkedEnd {α : Type*} (N : α → Prop) (l : List α) : Prop :=
  ∃ a, l.getLast? = some a ∧ N a

set_option maxHeartbeats 2000000 in
lemma markedEnd_not_nil {α : Type*} {N : α → Prop} {l : List α}
    (h : MarkedEnd N l) : l ≠ [] := by
  rintro rfl
  obtain ⟨a,ha,_⟩ := h
  simp at ha

set_option maxHeartbeats 2000000 in
lemma markedEnd_append_right {α : Type*} {N : α → Prop} {r x : List α}
    (h : MarkedEnd N (r++x)) (hx : x ≠ []) : MarkedEnd N x := by
  obtain ⟨a,ha,hN⟩ := h
  have hn : x.getLast? ≠ none := fun he => hx (List.getLast?_eq_none_iff.mp he)
  cases he : x.getLast? with
  | none => exact (hn he).elim
  | some b =>
    rw [List.getLast?_append,he] at ha
    change some b = some a at ha
    have hba := Option.some.inj ha
    subst b
    exact ⟨a,he,hN⟩

set_option maxHeartbeats 2000000 in
/-- The displayed word is the first qualifying prefix of any extension. -/
def FirstPrefix {α : Type*} (P : List α → Prop) (r : List α) : Prop :=
  P r ∧ ∀ j < r.length, ¬P (r.take j)

set_option maxHeartbeats 2000000 in
lemma firstPrefix_unique {α : Type*} {P : List α → Prop} {r y r' y' : List α}
    (hr : FirstPrefix P r) (hr' : FirstPrefix P r') (he : r++y=r'++y') :
    r=r' ∧ y=y' := by
  have hlen : r.length=r'.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hh := congrArg (List.take r.length) he
      rw [List.take_left,List.take_append_of_le_length h.le] at hh
      exact hr'.2 r.length h (hh ▸ hr.1)
    · have hh := congrArg (List.take r'.length) he
      rw [List.take_append_of_le_length h.le,List.take_left] at hh
      exact hr.2 r'.length h (hh.symm ▸ hr'.1)
  exact ⟨List.append_inj_left he hlen,List.append_inj_right he hlen⟩

set_option maxHeartbeats 2000000 in
lemma firstPrefix_rotation_injective {α : Type*} {P : List α → Prop}
    {r x y r' x' y' : List α} (hr : FirstPrefix P r) (hr' : FirstPrefix P r')
    (he : (x++(r++y),x.length)=(x'++(r'++y'),x'.length)) :
    ((r++x)++y,r.length+x.length)=((r'++x')++y',r'.length+x'.length) := by
  have hword := congrArg Prod.fst he
  have hlen := congrArg Prod.snd he
  have hx : x=x' := List.append_inj_left hword hlen
  have hs : r++y=r'++y' := List.append_inj_right hword hlen
  obtain ⟨hrEq,hyEq⟩ := firstPrefix_unique hr hr' hs
  subst x'
  subst r'
  subst y'
  rfl

/-- Cut at the first qualifying marked prefix and rotate it past the rest of
an input prefix. Its new prefix is a disjoint difference and hence cannot
belong to the second family. -/
lemma marked_prefix_rotation_exists {α : Type*} [DecidableEq α]
    (N : α → Prop) (A B C : Finset α → Prop)
    (hglue : ∀ R X, Disjoint R X → A R → B X → C (R ∪ X))
    (l : List α) (hl : l.Nodup) (k : ℕ) (hk : k ≤ l.length)
    (hm : MarkedEnd N (l.take k)) (hA : A (l.take k).toFinset)
    (hC : ¬C (l.take k).toFinset) :
    ∃ r x y : List α,
      l=(r++x)++y ∧ k=r.length+x.length ∧
      FirstPrefix (fun q => MarkedEnd N q ∧ A q.toFinset ∧ ¬C q.toFinset) r ∧
      (x=[] ∨ MarkedEnd N x) ∧ ¬B x.toFinset := by
  classical
  let P : List α → Prop := fun q => MarkedEnd N q ∧ A q.toFinset ∧ ¬C q.toFinset
  have hex : ∃ j, j ≤ k ∧ P (l.take j) := ⟨k,le_rfl,hm,hA,hC⟩
  let j := Nat.find hex
  have hjk : j ≤ k := (Nat.find_spec hex).1
  have hjP : P (l.take j) := (Nat.find_spec hex).2
  let r := l.take j
  let x := (l.drop j).take (k-j)
  let y := l.drop k
  have hrlen : r.length=j := by simp only [r,List.length_take]; omega
  have hxlen : x.length=k-j := by
    simp only [x,List.length_take,List.length_drop]
    omega
  have hrx : r++x=l.take k := by
    dsimp only [r,x]
    rw [← List.take_add]
    congr 1
    omega
  have hword : (r++x)++y=l := by
    rw [hrx]
    exact List.take_append_drop k l
  refine ⟨r,x,y,hword.symm,by omega,⟨hjP,?_⟩,?_,?_⟩
  · intro i hi hPi
    have hij : i < j := by omega
    have hp : P (l.take i) := by
      simpa only [r,List.take_take,Nat.min_eq_left hij.le] using hPi
    exact Nat.find_min hex hij ⟨by omega,hp⟩
  · by_cases hx : x=[]
    · exact Or.inl hx
    · exact Or.inr (markedEnd_append_right (hrx.symm ▸ hm) hx)
  · intro hB
    have hnr : (r++x).Nodup := hrx.symm ▸ hl.sublist (List.take_sublist k l)
    have hd : Disjoint r.toFinset x.toFinset := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (List.disjoint_left.mp hnr.disjoint) (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    have hh := hglue r.toFinset x.toFinset hd hjP.2.1 hB
    apply hC
    rwa [← List.toFinset_append,hrx] at hh

/-- The relation records the reversible block rotation, without choosing a
particular implementation of the first-prefix search. -/
def PrefixRotation {α : Type*} (P : List α → Prop)
    (u v : List α × ℕ) : Prop :=
  ∃ r x y : List α, u=((r++x)++y,r.length+x.length) ∧
    v=(x++(r++y),x.length) ∧ FirstPrefix P r

set_option maxHeartbeats 2000000 in
lemma prefixRotation_left_unique {α : Type*} {P : List α → Prop}
    {u u' v : List α × ℕ} (h : PrefixRotation P u v) (h' : PrefixRotation P u' v) : u=u' := by
  obtain ⟨r,x,y,rfl,hv,hr⟩ := h
  obtain ⟨r',x',y',rfl,hv',hr'⟩ := h'
  exact firstPrefix_rotation_injective hr hr' (hv.symm.trans hv')

noncomputable def allowedWordCuts {α : Type*} (W : Finset (List α)) (m : ℕ)
    (N : α → Prop) : Finset (List α × ℕ) := by
  classical
  exact (W ×ˢ Finset.range (m+1)).filter (fun p => p.2=0 ∨ MarkedEnd N (p.1.take p.2))

noncomputable def goodWordCuts {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A : Finset α → Prop) :
    Finset (List α × ℕ) := by
  classical
  exact (W ×ˢ Finset.range (m+1)).filter
    (fun p => MarkedEnd N (p.1.take p.2) ∧ A (p.1.take p.2).toFinset)

set_option maxHeartbeats 2000000 in
lemma goodWordCuts_subset_allowed {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A : Finset α → Prop) :
    goodWordCuts W m N A ⊆ allowedWordCuts W m N := by
  classical
  intro p hp
  obtain ⟨hp,hm,_⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,Or.inr hm⟩

set_option maxHeartbeats 2000000 in
lemma goodWordCuts_mono {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A C : Finset α → Prop)
    (hCA : ∀ X, C X → A X) : goodWordCuts W m N C ⊆ goodWordCuts W m N A := by
  classical
  intro p hp
  obtain ⟨hp,hm,hC⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,hm,hCA _ hC⟩

set_option maxHeartbeats 2000000 in
/-- The exact finite marked-word gluing inequality. The ambient word family
must be closed under permutation; every word is repetition-free. -/
lemma marked_word_gluing_count {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) (A B C : Finset α → Prop)
    (hlen : ∀ l ∈ W, l.length=m) (hnodup : ∀ l ∈ W, l.Nodup)
    (hperm : ∀ l ∈ W, ∀ l', l'.Perm l → l' ∈ W)
    (hCA : ∀ X, C X → A X)
    (hglue : ∀ R X, Disjoint R X → A R → B X → C (R ∪ X)) :
    (goodWordCuts W m N A).card + (goodWordCuts W m N B).card ≤
      (allowedWordCuts W m N).card + (goodWordCuts W m N C).card := by
  classical
  let D := goodWordCuts W m N A \ goodWordCuts W m N C
  let E := allowedWordCuts W m N \ goodWordCuts W m N B
  let P : List α → Prop := fun q => MarkedEnd N q ∧ A q.toFinset ∧ ¬C q.toFinset
  have hex : ∀ u : ↥D, ∃ v : ↥E, PrefixRotation P u.val v.val := by
    rintro ⟨⟨l,k⟩,hu⟩
    obtain ⟨huA,huC⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hbase,hm,hA⟩ := Finset.mem_filter.mp huA
    obtain ⟨hlW,hkr⟩ := Finset.mem_product.mp hbase
    have hlm := hlen l hlW
    have hk : k ≤ l.length := by have := Finset.mem_range.mp hkr; omega
    have hC : ¬C (l.take k).toFinset := by
      intro hc
      exact huC (Finset.mem_filter.mpr ⟨hbase,hm,hc⟩)
    obtain ⟨r,x,y,hword,hcut,hr,hx,hBx⟩ :=
      marked_prefix_rotation_exists N A B C hglue l (hnodup l hlW) k hk hm hA hC
    let q := x++(r++y)
    have hqperm : q.Perm l := by
      rw [hword]
      simpa only [q,List.append_assoc] using
        (List.perm_append_comm (l₁:=x) (l₂:=r)).append_right y
    have hqW : q ∈ W := hperm l hlW q hqperm
    have hqLen : q.length=m := (List.Perm.length_eq hqperm).trans hlm
    have hxle : x.length ≤ m := by simp only [q,List.length_append] at hqLen; omega
    have htake : q.take x.length=x := List.take_left
    have hqBase : (q,x.length) ∈ W ×ˢ Finset.range (m+1) :=
      Finset.mem_product.mpr ⟨hqW,Finset.mem_range.mpr (by omega)⟩
    have hqAllowed : (q,x.length) ∈ allowedWordCuts W m N := by
      apply Finset.mem_filter.mpr
      refine ⟨hqBase,?_⟩
      rcases hx with hx | hx
      · exact Or.inl (hx ▸ rfl)
      · exact Or.inr (htake.symm ▸ hx)
    have hqNot : (q,x.length) ∉ goodWordCuts W m N B := by
      intro hh
      have hb := (Finset.mem_filter.mp hh).2.2
      rw [htake] at hb
      exact hBx hb
    refine ⟨⟨(q,x.length),Finset.mem_sdiff.mpr ⟨hqAllowed,hqNot⟩⟩,r,x,y,?_,rfl,hr⟩
    exact Prod.ext hword hcut
  choose f hf using hex
  have hi : Function.Injective f := by
    intro u u' he
    apply Subtype.ext
    apply prefixRotation_left_unique (hf u)
    rw [he]
    exact hf u'
  have hcard : D.card ≤ E.card := Finset.card_le_card_of_injective hi
  have hAC := Finset.card_sdiff_add_card_eq_card (goodWordCuts_mono W m N A C hCA)
  have hBE := Finset.card_sdiff_add_card_eq_card (goodWordCuts_subset_allowed W m N B)
  change (goodWordCuts W m N A \ goodWordCuts W m N C).card ≤
    (allowedWordCuts W m N \ goodWordCuts W m N B).card at hcard
  omega

end Erdos548

/- Exact cardinalities of permutation words and marked prefixes. -/
namespace Erdos548
open Classical

noncomputable def permutationWords {α : Type*} [DecidableEq α] (l : List α) :
    Finset (List α) := l.permutations.toFinset

set_option maxHeartbeats 2000000 in
lemma mem_permutationWords {α : Type*} [DecidableEq α] (l q : List α) :
    q ∈ permutationWords l ↔ q.Perm l := by
  simp only [permutationWords,List.mem_toFinset,List.mem_permutations]

set_option maxHeartbeats 2000000 in
lemma permutationWords_card {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) :
    (permutationWords l).card=l.length.factorial := by
  rw [permutationWords,List.toFinset_card_of_nodup (List.nodup_permutations l hl),
    List.length_permutations]

set_option maxHeartbeats 2000000 in
lemma markedEnd_take_succ {α : Type*} (N : α → Prop) (l : List α) (i : ℕ)
    (hi : i < l.length) : MarkedEnd N (l.take (i+1)) ↔ N l[i] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [MarkedEnd,List.getLast?_concat,Option.some.injEq]
  constructor
  · rintro ⟨a,he,ha⟩
    exact he.symm ▸ ha
  · intro h
    exact ⟨l[i],rfl,h⟩

set_option maxHeartbeats 2000000 in
lemma markedEnd_take_pos {α : Type*} {N : α → Prop} {l : List α} {k : ℕ}
    (h : MarkedEnd N (l.take k)) : 0 < k := by
  by_contra hn
  have hk : k=0 := by omega
  rw [hk,List.take_zero] at h
  exact markedEnd_not_nil h rfl

set_option maxHeartbeats 2000000 in
lemma markedEnd_take_iff {α : Type*} (N : α → Prop) (l : List α) (k : ℕ)
    (hk : k ≤ l.length) :
    MarkedEnd N (l.take k) ↔ ∃ h : 0<k, N (l[k-1]'(by omega)) := by
  constructor
  · intro h
    have hp := markedEnd_take_pos h
    refine ⟨hp,?_⟩
    have hh := (markedEnd_take_succ N l (k-1) (by omega)).mp
      (show MarkedEnd N (l.take ((k-1)+1)) from by simpa only [Nat.sub_add_cancel hp] using h)
    exact hh
  · rintro ⟨hp,h⟩
    have hh := (markedEnd_take_succ N l (k-1) (by omega)).mpr h
    simpa only [Nat.sub_add_cancel hp] using hh

set_option maxHeartbeats 2000000 in
lemma marked_prefix_card {α : Type*} [DecidableEq α] (N : α → Prop)
    (l : List α) (hl : l.Nodup) :
    (Finset.filter (fun k => MarkedEnd N (l.take k)) (Finset.range (l.length+1))).card =
      (l.toFinset.filter N).card := by
  classical
  let F := Finset.filter (fun k => MarkedEnd N (l.take k)) (Finset.range (l.length+1))
  have hk : ∀ k ∈ F, k ≤ l.length := by
    intro k hk
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hp : ∀ k ∈ F, 0 < k := fun k hk => markedEnd_take_pos (Finset.mem_filter.mp hk).2
  let f : (k : ℕ) → k ∈ F → α := fun k h => l[k-1]'(by have := hk k h; have := hp k h; omega)
  apply Finset.card_bij f
  · intro k h
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    exact ((markedEnd_take_iff N l k (hk k h)).mp (Finset.mem_filter.mp h).2).2
  · intro k h j hj he
    have hh : k-1=j-1 := hl.getElem_inj_iff.mp he
    have := hp k h
    have := hp j hj
    omega
  · intro a ha
    obtain ⟨haL,haN⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,hi,hia⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp haL)
    have hm : MarkedEnd N (l.take (i+1)) := (markedEnd_take_succ N l i hi).mpr (hia.symm ▸ haN)
    have hF : i+1 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hm⟩
    refine ⟨i+1,hF,?_⟩
    simpa only [f,Nat.add_sub_cancel] using hia

set_option maxHeartbeats 2000000 in
lemma goodWordCuts_true_card {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop)
    (hlen : ∀ l ∈ W, l.length=m) (hnodup : ∀ l ∈ W, l.Nodup) :
    (goodWordCuts W m N (fun _ => True)).card =
      ∑ l ∈ W, (l.toFinset.filter N).card := by
  classical
  unfold goodWordCuts
  rw [Finset.card_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [and_true]
  rw [← Finset.card_filter,← hlen l hl,marked_prefix_card N l (hnodup l hl)]

set_option maxHeartbeats 2000000 in
lemma allowedWordCuts_card {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (m : ℕ) (N : α → Prop) :
    (allowedWordCuts W m N).card = W.card+(goodWordCuts W m N (fun _ => True)).card := by
  classical
  let E := W.image (fun l => (l,0))
  have hdis : Disjoint E (goodWordCuts W m N (fun _ => True)) := by
    apply Finset.disjoint_left.mpr
    rintro p hp hgood
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hp
    simp only [goodWordCuts,Finset.mem_filter] at hgood
    have hm := hgood.2.1
    simp only [List.take_zero] at hm
    exact markedEnd_not_nil hm rfl
  have he : allowedWordCuts W m N = E ∪ goodWordCuts W m N (fun _ => True) := by
    ext p
    simp only [allowedWordCuts,goodWordCuts,Finset.mem_filter,Finset.mem_product,
      Finset.mem_range,Finset.mem_union,and_true]
    constructor
    · rintro ⟨⟨hl,hk⟩,he | hm⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨p.1,hl,Prod.ext rfl he.symm⟩)
      · exact Or.inr ⟨⟨hl,hk⟩,hm⟩
    · rintro (hp | hp)
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
        exact ⟨⟨hl,by omega⟩,Or.inl rfl⟩
      · exact ⟨hp.1,Or.inr hp.2⟩
  rw [he,Finset.card_union_of_disjoint hdis]
  congr 1
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

end Erdos548

/- Full permutation words, grouped by their first letter. -/
namespace Erdos548
open Classical

/-- The first letter is a distinguished root, and a marked cut is taken in
the remaining word. The family is allowed to depend on that root. -/
def FullWordQualifies {α : Type*} [DecidableEq α]
    (N : α → α → Prop) (A : α → Finset α → Prop) (l : List α) (k : ℕ) : Prop :=
  ∃ b q, l=b::q ∧ MarkedEnd (N b) (q.take k) ∧ A b (q.take k).toFinset

set_option maxHeartbeats 2000000 in
lemma fullWordQualifies_cons {α : Type*} [DecidableEq α]
    (N : α → α → Prop) (A : α → Finset α → Prop) (b : α) (q : List α) (k : ℕ) :
    FullWordQualifies N A (b::q) k ↔
      MarkedEnd (N b) (q.take k) ∧ A b (q.take k).toFinset := by
  constructor
  · rintro ⟨b',q',he,hm,hA⟩
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨hm,hA⟩
  · rintro ⟨hm,hA⟩
    exact ⟨b,q,rfl,hm,hA⟩

noncomputable def fullGoodWordCuts {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) : Finset (List α × ℕ) :=
  (permutationWords l₀ ×ˢ Finset.range l₀.length).filter
    (fun p => FullWordQualifies N A p.1 p.2)

noncomputable def fullWordCount {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) : ℕ :=
  (fullGoodWordCuts l₀ N A).card

set_option maxHeartbeats 2000000 in
lemma mem_fullGoodWordCuts {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) (l : List α) (k : ℕ) :
    (l,k) ∈ fullGoodWordCuts l₀ N A ↔ l.Perm l₀ ∧ k<l₀.length ∧ FullWordQualifies N A l k := by
  simp only [fullGoodWordCuts,Finset.mem_filter,Finset.mem_product,mem_permutationWords,
    Finset.mem_range,and_assoc]

set_option maxHeartbeats 2000000 in
lemma fullWordCount_eq_sum {α : Type*} [DecidableEq α]
    (l₀ : List α) (N : α → α → Prop) (A : α → Finset α → Prop) :
    fullWordCount l₀ N A = ∑ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (A b)).card := by
  classical
  let F := fun b => goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (A b)
  let E := fun b => (F b).image (fun p => (b::p.1,p.2))
  have he : fullGoodWordCuts l₀ N A = l₀.toFinset.biUnion E := by
    ext p
    rcases p with ⟨l,k⟩
    rw [mem_fullGoodWordCuts,Finset.mem_biUnion]
    constructor
    · rintro ⟨hl,hk,b,q,rfl,hm,hA⟩
      obtain ⟨hb,hq⟩ := List.cons_perm_iff_perm_erase.mp hl
      refine ⟨b,List.mem_toFinset.mpr hb,Finset.mem_image.mpr ⟨(q,k),?_,rfl⟩⟩
      have hn : 0 < l₀.length := by have := List.length_pos_of_mem hb; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(mem_permutationWords _ _).mpr hq,Finset.mem_range.mpr (by omega)⟩,hm,hA⟩
    · rintro ⟨b,hb,hp⟩
      obtain ⟨⟨q,j⟩,hq,heq⟩ := Finset.mem_image.mp hp
      have hword : b::q=l := congrArg Prod.fst heq
      have hj : j=k := congrArg Prod.snd heq
      subst l
      subst j
      obtain ⟨hbase,hm,hA⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hk⟩ := Finset.mem_product.mp hbase
      have hbL := List.mem_toFinset.mp hb
      have hn := List.length_pos_of_mem hbL
      refine ⟨List.cons_perm_iff_perm_erase.mpr ⟨hbL,(mem_permutationWords _ _).mp hq⟩,
        by have := Finset.mem_range.mp hk; omega,b,q,rfl,hm,hA⟩
  have hd : (l₀.toFinset : Set α).PairwiseDisjoint E := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    rintro p hp hq
    obtain ⟨⟨q,k⟩,_,he₁⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨r,j⟩,_,he₂⟩ := Finset.mem_image.mp hq
    have hword := congrArg Prod.fst (he₁.trans he₂.symm)
    exact hbc (List.cons.inj hword).1
  unfold fullWordCount
  rw [he,Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.card_image_of_injective
  rintro ⟨q,k⟩ ⟨r,j⟩ h
  have hq := (List.cons.inj (congrArg Prod.fst h)).2
  have hk : k=j := congrArg Prod.snd h
  exact Prod.ext hq hk

set_option maxHeartbeats 2000000 in
/-- Sum of the numbers of outer words: exactly one full word for every
choice of its head and its outer permutation. -/
lemma sum_outer_words_card {α : Type*} [DecidableEq α] (l₀ : List α) (hl : l₀.Nodup)
    (hne : l₀ ≠ []) :
    (∑ b ∈ l₀.toFinset, (permutationWords (l₀.erase b)).card) = (permutationWords l₀).card := by
  classical
  have hn : 0 < l₀.length := List.length_pos_iff.mpr hne
  have he : ∀ b ∈ l₀.toFinset,
      (permutationWords (l₀.erase b)).card=(l₀.length-1).factorial := by
    intro b hb
    rw [permutationWords_card _ (hl.erase b),List.length_erase_of_mem (List.mem_toFinset.mp hb)]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup hl,permutationWords_card l₀ hl]
  simpa only [Nat.cast_id, Nat.sub_add_cancel hn] using (Nat.factorial_succ (l₀.length-1)).symm

set_option maxHeartbeats 2000000 in
/-- Root-dependent gluing, summed over ALL full permutation words. -/
lemma full_word_gluing_count {α : Type*} [DecidableEq α]
    (l₀ : List α) (hl : l₀.Nodup) (hne : l₀ ≠ [])
    (N : α → α → Prop) (A B C : α → Finset α → Prop)
    (hCA : ∀ b X, C b X → A b X)
    (hglue : ∀ b R X, Disjoint R X → A b R → B b X → C b (R ∪ X)) :
    fullWordCount l₀ N A + fullWordCount l₀ N B ≤
      fullWordCount l₀ N (fun _ _ => True) + (permutationWords l₀).card + fullWordCount l₀ N C := by
  classical
  have hh : ∀ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (A b)).card +
        (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (B b)).card ≤
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (fun _ => True)).card +
        (permutationWords (l₀.erase b)).card +
        (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (C b)).card := by
    intro b hb
    have he := marked_word_gluing_count (permutationWords (l₀.erase b)) (l₀.length-1) (N b)
      (A b) (B b) (C b)
      (fun q hq => ((mem_permutationWords _ _).mp hq).length_eq.trans
        (List.length_erase_of_mem (List.mem_toFinset.mp hb)))
      (fun q hq => ((mem_permutationWords _ _).mp hq).nodup_iff.mpr (hl.erase b))
      (fun q hq q' hp => (mem_permutationWords _ _).mpr
        (hp.trans ((mem_permutationWords _ _).mp hq))) (hCA b) (hglue b)
    rw [allowedWordCuts_card] at he
    omega
  have hs := Finset.sum_le_sum hh
  simp only [Finset.sum_add_distrib] at hs
  rw [sum_outer_words_card l₀ hl hne] at hs
  simpa only [fullWordCount_eq_sum] using hs

end Erdos548

/- An involution on permutation words: reverse the initial block through a
cut and also reverse the remaining block. -/
namespace Erdos548

def reverseWordAt {α : Type*} (l : List α) (c : ℕ) : List α :=
  (l.take c).reverse ++ (l.drop c).reverse

set_option maxHeartbeats 2000000 in
lemma reverseWordAt_perm {α : Type*} (l : List α) (c : ℕ) : (reverseWordAt l c).Perm l := by
  have h := (List.reverse_perm (l.take c)).append (List.reverse_perm (l.drop c))
  simpa only [reverseWordAt,List.take_append_drop] using h

set_option maxHeartbeats 2000000 in
lemma reverseWordAt_involutive {α : Type*} (l : List α) (c : ℕ) :
    reverseWordAt (reverseWordAt l c) c=l := by
  by_cases hc : c ≤ l.length
  · have hrlen : (l.take c).reverse.length=c := by simp only [List.length_reverse,List.length_take]; omega
    have ht : (reverseWordAt l c).take c=(l.take c).reverse := by
      simpa only [reverseWordAt,hrlen] using
        (List.take_left (l₁:=(l.take c).reverse) (l₂:=(l.drop c).reverse))
    have hd : (reverseWordAt l c).drop c=(l.drop c).reverse := by
      simpa only [reverseWordAt,hrlen] using
        (List.drop_left (l₁:=(l.take c).reverse) (l₂:=(l.drop c).reverse))
    rw [reverseWordAt,ht,hd,List.reverse_reverse,List.reverse_reverse,List.take_append_drop]
  · have hlc : l.length ≤ c := by omega
    have he : reverseWordAt l c=l.reverse := by
      simp [reverseWordAt,List.take_of_length_le hlc,List.drop_eq_nil_of_le hlc]
    have hrc : l.reverse.length ≤ c := by simpa using hlc
    rw [he]
    simp [reverseWordAt,List.take_of_length_le hrc,List.drop_eq_nil_of_le hrc]

def reverseCutPair {α : Type*} (p : List α × ℕ) : List α × ℕ :=
  (reverseWordAt p.1 (p.2+1),p.2)

set_option maxHeartbeats 2000000 in
lemma reverseCutPair_involutive {α : Type*} : Function.Involutive (@reverseCutPair α) := by
  rintro ⟨l,k⟩
  exact Prod.ext (reverseWordAt_involutive l (k+1)) rfl

set_option maxHeartbeats 2000000 in
lemma reverseCutPair_injective {α : Type*} : Function.Injective (@reverseCutPair α) :=
  reverseCutPair_involutive.injective

set_option maxHeartbeats 2000000 in
lemma reverseWordAt_decomposition {α : Type*} (b w : α) (p q : List α) :
    reverseWordAt (b::(p++w::q)) (p.length+2) = w::(p.reverse++b::q.reverse) := by
  have he : b::(p++w::q) = (b::(p++[w]))++q := by simp only [List.cons_append,List.append_assoc,List.nil_append]
  have hlen : (b::(p++[w])).length=p.length+2 := by simp
  rw [he,← hlen,reverseWordAt,List.take_left,List.drop_left]
  simp only [List.reverse_cons,List.reverse_append,List.cons_append,
    List.nil_append,List.append_assoc,List.reverse_nil]

set_option maxHeartbeats 2000000 in
/-- A first-state loss of at most one per full word, followed by the cut
reversal involution. This is purely finite counting. -/
lemma full_word_transfer_count {α : Type*} [DecidableEq α]
    (l₀ : List α) (N N' : α → α → Prop) (A B : α → Finset α → Prop)
    (hstep : ∀ l, l.Perm l₀ → ∀ k, k<l₀.length → FullWordQualifies N A l k →
      ∀ j, j<k → FullWordQualifies N A l j →
        FullWordQualifies N' B (reverseWordAt l (k+1)) k) :
    fullWordCount l₀ N A ≤ fullWordCount l₀ N' B + (permutationWords l₀).card := by
  classical
  let D := fullGoodWordCuts l₀ N A
  let M := D.filter (fun p => ∃ j, j<p.2 ∧ FullWordQualifies N A p.1 j)
  have hMD : M ⊆ D := Finset.filter_subset _ _
  have hfirst : (D \ M).card ≤ (permutationWords l₀).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have hpD := (Finset.mem_sdiff.mp hp).1
      exact (mem_permutationWords _ _).mpr ((mem_fullGoodWordCuts l₀ N A p.1 p.2).mp hpD).1
    · intro p hp q hq he
      have hpD := (mem_fullGoodWordCuts l₀ N A p.1 p.2).mp (Finset.mem_sdiff.mp hp).1
      have hqD := (mem_fullGoodWordCuts l₀ N A q.1 q.2).mp (Finset.mem_sdiff.mp hq).1
      apply Prod.ext he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · apply (Finset.mem_sdiff.mp hq).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,
          p.2,h,he ▸ hpD.2.2⟩
      · apply (Finset.mem_sdiff.mp hp).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,
          q.2,h,he.symm ▸ hqD.2.2⟩
  have hmove : M.card ≤ (fullGoodWordCuts l₀ N' B).card := by
    apply Finset.card_le_card_of_injOn reverseCutPair
    · rintro ⟨l,k⟩ hp
      obtain ⟨hpD,j,hjk,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hk,hs⟩ := (mem_fullGoodWordCuts l₀ N A l k).mp hpD
      exact (mem_fullGoodWordCuts l₀ N' B _ _).mpr
        ⟨(reverseWordAt_perm l (k+1)).trans hl,hk,hstep l hl k hk hs j hjk hj⟩
    · exact fun _ _ _ _ h => reverseCutPair_injective h
  have he := Finset.card_sdiff_add_card_eq_card hMD
  change D.card ≤ (fullGoodWordCuts l₀ N' B).card + (permutationWords l₀).card
  omega

end Erdos548

namespace Erdos548

/-- Attach a set of new leaves to a fixed vertex. -/
def attachLeaves {V : Type*} (S : SimpleGraph V) (r : V) (s : ℕ) :
    SimpleGraph (V ⊕ Fin s) where
  Adj
    | .inl a, .inl b => S.Adj a b
    | .inl a, .inr _ => a = r
    | .inr _, .inl b => b = r
    | .inr _, .inr _ => False
  symm := by constructor; rintro (a | a) (b | b) h <;> first | exact h.symm | exact h
  loopless := by constructor; rintro (a | a) <;> simp

end Erdos548

namespace Erdos548

set_option maxHeartbeats 2000000 in
lemma attach_single_leaf_copy {U V : Type*} (S : SimpleGraph U) (G : SimpleGraph V)
    (r : U) (f : S.Copy G) (w : V) (hw : G.Adj (f r) w) (hfree : w ∉ Set.range f) :
    ∃ F : (attachLeaves S r 1).Copy G,
      (∀ x, F (Sum.inl x) = f x) ∧ F (Sum.inr 0) = w := by
  classical
  let F : U ⊕ Fin 1 → V := Sum.elim f (fun _ => w)
  have hadj : ∀ x y, (attachLeaves S r 1).Adj x y → G.Adj (F x) (F y) := by
    rintro (x | x) (y | y) h
    · exact f.toHom.map_adj h
    · have he : x = r := h
      subst x
      exact hw
    · have he : y = r := h
      subst y
      exact hw.symm
    · exact h.elim
  have hinj : Function.Injective F := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (hfree ⟨x,h⟩).elim
    · exact (hfree ⟨y,h.symm⟩).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  exact ⟨⟨⟨F,fun {x y} h => hadj x y h⟩,hinj⟩,fun _ => rfl,rfl⟩


end Erdos548

/- Rooted graph copies in permutation-word prefixes, and a verified leaf-root
extension by an involution on the full words. -/
open SimpleGraph
namespace Erdos548

/-- A rooted copy supported on the root image and the displayed outer set. -/
def RootedWordFamily {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (b : V) (X : Finset V) : Prop :=
  ∃ f : S.Copy G, f r=b ∧ ∀ x, f x ∈ insert b X

noncomputable def rootedWordCount {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (l₀ : List V) : ℕ :=
  fullWordCount l₀ G.Adj (RootedWordFamily S r G)

set_option maxHeartbeats 2000000 in
lemma rootedWordFamily_mono {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (b : V) {X Y : Finset V}
    (hXY : X ⊆ Y) : RootedWordFamily S r G b X → RootedWordFamily S r G b Y := by
  rintro ⟨f,hfr,hspan⟩
  exact ⟨f,hfr,fun x => (Finset.insert_subset_insert _ hXY) (hspan x)⟩

set_option maxHeartbeats 2000000 in
lemma rooted_word_leaf_move_step {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (l : List V) (hl : l.Nodup)
    (k : ℕ) (hk : k<l.length)
    (hs : FullWordQualifies G.Adj (RootedWordFamily S r G) l k)
    (j : ℕ) (hjk : j<k)
    (hj : FullWordQualifies G.Adj (RootedWordFamily S r G) l j) :
    FullWordQualifies G.Adj (RootedWordFamily (attachLeaves S r 1) (Sum.inr 0) G)
      (reverseWordAt l (k+1)) k := by
  classical
  obtain ⟨b,q,rfl,hm,_⟩ := hs
  have hkq : k ≤ q.length := by simpa only [List.length_cons,Nat.lt_add_one_iff] using hk
  have hj' := (fullWordQualifies_cons G.Adj (RootedWordFamily S r G) b q j).mp hj
  obtain ⟨f,hfr,hspan⟩ := hj'.2
  obtain ⟨w,hw,hbw⟩ := hm
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hw
  let z := q.drop k
  have hq : q=p++w::z := by
    have he := List.take_append_drop k q
    rw [hp] at he
    simpa only [List.append_assoc,List.singleton_append] using he.symm
  have hpk : p.length+1=k := by
    have he := congrArg List.length hp
    simp only [List.length_take,List.length_append,List.length_singleton] at he
    omega
  have hjp : j ≤ p.length := by omega
  have htakej : q.take j=p.take j := by
    rw [hq,List.take_append_of_le_length hjp]
  have hnq : q.Nodup := (List.nodup_cons.mp hl).2
  have hnd : (p++w::z).Nodup := hq ▸ hnq
  have hwP : w ∉ p := by
    intro hh
    exact (List.disjoint_left.mp hnd.disjoint) hh List.mem_cons_self
  have hfree : w ∉ Set.range f := by
    rintro ⟨x,hx⟩
    have hh := hspan x
    rw [hx] at hh
    rcases Finset.mem_insert.mp hh with he | he
    · exact hbw.ne he.symm
    · rw [htakej] at he
      exact hwP (List.mem_of_mem_take (List.mem_toFinset.mp he))
  obtain ⟨F,hF,hFw⟩ := attach_single_leaf_copy S G r f w (by rw [hfr]; exact hbw) hfree
  have hrev : reverseWordAt (b::q) (k+1)=w::(p.reverse++b::z.reverse) := by
    rw [hq,← hpk]
    simpa only [Nat.add_assoc] using reverseWordAt_decomposition b w p z
  have hnewtake : (p.reverse++b::z.reverse).take k=p.reverse++[b] := by
    have he : p.reverse++b::z.reverse=(p.reverse++[b])++z.reverse := by
      simp only [List.append_assoc,List.singleton_append]
    have hlen : (p.reverse++[b]).length=k := by
      simp only [List.length_append,List.length_reverse,List.length_singleton]
      exact hpk
    rw [he,← hlen,List.take_left]
  rw [hrev]
  apply (fullWordQualifies_cons G.Adj _ _ _ _).mpr
  constructor
  · rw [hnewtake]
    exact ⟨b,List.getLast?_concat,hbw.symm⟩
  · refine ⟨F,hFw,?_⟩
    rintro (x | x)
    · rw [hF x,hnewtake]
      apply Finset.mem_insert_of_mem
      have hh := hspan x
      rcases Finset.mem_insert.mp hh with hx | hx
      · rw [hx]
        exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _))
      · rw [htakej] at hx
        apply List.mem_toFinset.mpr
        apply List.mem_append_left
        exact List.mem_reverse.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    · have hx : x=0 := Subsingleton.elim _ _
      subst x
      rw [hFw]
      exact Finset.mem_insert_self _ _

set_option maxHeartbeats 2000000 in
lemma rooted_word_leaf_move_count {U V : Type*} [DecidableEq V]
    (S : SimpleGraph U) (r : U) (G : SimpleGraph V) (l₀ : List V) (hl : l₀.Nodup) :
    rootedWordCount S r G l₀ ≤
      rootedWordCount (attachLeaves S r 1) (Sum.inr 0) G l₀ + (permutationWords l₀).card := by
  apply full_word_transfer_count
  intro l hlp k hk hs j hjk hj
  exact rooted_word_leaf_move_step S r G l (hlp.nodup_iff.mpr hl) k
    (by rwa [hlp.length_eq]) hs j hjk hj

end Erdos548

/- Rooted copies on two branches meeting at one root, and the corresponding
exact permutation-word counting inequality. -/
open SimpleGraph
namespace Erdos548

set_option maxHeartbeats 2000000 in
lemma rootedWordFamily_iso_iff {U W V : Type*} [DecidableEq V]
    {S : SimpleGraph U} {T : SimpleGraph W} (e : S ≃g T) (r : U)
    (G : SimpleGraph V) (b : V) (X : Finset V) :
    RootedWordFamily T (e r) G b X ↔ RootedWordFamily S r G b X := by
  constructor
  · rintro ⟨f,hfr,hspan⟩
    exact ⟨f.comp e.toCopy,hfr,fun x => hspan (e x)⟩
  · rintro ⟨f,hfr,hspan⟩
    refine ⟨f.comp e.symm.toCopy,?_,fun x => hspan (e.symm x)⟩
    simpa using hfr

set_option maxHeartbeats 2000000 in
lemma rootedWordCount_iso {U W V : Type*} [DecidableEq V]
    {S : SimpleGraph U} {T : SimpleGraph W} (e : S ≃g T) (r : U)
    (G : SimpleGraph V) (l₀ : List V) :
    rootedWordCount T (e r) G l₀=rootedWordCount S r G l₀ := by
  have he : RootedWordFamily T (e r) G=RootedWordFamily S r G := by
    funext b X
    exact propext (rootedWordFamily_iso_iff e r G b X)
  unfold rootedWordCount
  rw [he]

set_option maxHeartbeats 2000000 in
lemma rootedWordFamily_restrict {U V : Type*} [DecidableEq V]
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (b : V) (X : Finset V) : RootedWordFamily T r G b X →
      RootedWordFamily (T.induce A) ⟨r,hr⟩ G b X := by
  rintro ⟨f,hfr,hspan⟩
  exact ⟨f.comp (Copy.induce T A),hfr,fun x => hspan x.val⟩

set_option maxHeartbeats 2000000 in
/-- Two copies agree at the root. Disjoint outer supporting sets ensure that
no other images collide. -/
lemma rootedWordFamily_glue {U V : Type*} [DecidableEq V]
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (b : V) (R X : Finset V) (hd : Disjoint R X)
    (hf : RootedWordFamily (T.induce A) ⟨r,hr⟩ G b R)
    (hg : RootedWordFamily (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ G b X) :
    RootedWordFamily T r G b (R ∪ X) := by
  classical
  obtain ⟨f,hfr,hfspan⟩ := hf
  obtain ⟨g,hgr,hgspan⟩ := hg
  let F : U → V := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else g ⟨x,Or.inl hx⟩
  have hcross : ∀ x : A, ∀ y : (Aᶜ ∪ {r} : Set U), y.val ∉ A → f x ≠ g y := by
    intro x y hy he
    have hgneq : g y ≠ b := by
      intro hb
      have hy' : y=⟨r,Or.inr rfl⟩ := g.injective (hb.trans hgr.symm)
      exact hy (by simpa only [hy'] using hr)
    have hfR : f x ∈ R := (Finset.mem_insert.mp (hfspan x)).resolve_left (fun hh => hgneq (he.symm.trans hh))
    have hgX : g y ∈ X := (Finset.mem_insert.mp (hgspan y)).resolve_left hgneq
    exact Finset.disjoint_left.mp hd hfR (he.symm ▸ hgX)
  have hmap : ∀ {x y}, T.Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa only [F,dif_pos hx,dif_pos hy] using
        (show G.Adj (f ⟨x,hx⟩) (f ⟨y,hy⟩) from f.toHom.map_adj hxy)
    · have hxr := hsep x hx y hy hxy
      subst x
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨r,Or.inr rfl⟩ ⟨y,Or.inl hy⟩ from hxy)
      change G.Adj (g ⟨r,Or.inr rfl⟩) (g ⟨y,Or.inl hy⟩) at he
      simpa only [F,dif_pos hr,dif_neg hy,hfr,hgr] using he
    · have hyr := hsep y hy x hx hxy.symm
      subst y
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨x,Or.inl hx⟩ ⟨r,Or.inr rfl⟩ from hxy)
      change G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨r,Or.inr rfl⟩) at he
      simpa only [F,dif_neg hx,dif_pos hr,hfr,hgr] using he
    · simpa only [F,dif_neg hx,dif_neg hy] using
        (show G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨y,Or.inl hy⟩) from g.toHom.map_adj hxy)
  have hinj : Function.Injective F := by
    intro x y he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have he' : f ⟨x,hx⟩=f ⟨y,hy⟩ := by simpa only [F,dif_pos hx,dif_pos hy] using he
      exact congrArg Subtype.val (f.injective he')
    · exact (hcross ⟨x,hx⟩ ⟨y,Or.inl hy⟩ hy (by simpa only [F,dif_pos hx,dif_neg hy] using he)).elim
    · exact (hcross ⟨y,hy⟩ ⟨x,Or.inl hx⟩ hx (by simpa only [F,dif_neg hx,dif_pos hy] using he.symm)).elim
    · have he' : g ⟨x,Or.inl hx⟩=g ⟨y,Or.inl hy⟩ := by simpa only [F,dif_neg hx,dif_neg hy] using he
      exact congrArg Subtype.val (g.injective he')
  refine ⟨⟨⟨F,hmap⟩,hinj⟩,?_,?_⟩
  · change F r = b
    simpa only [F,dif_pos hr] using hfr
  · intro x
    by_cases hx : x ∈ A
    · change F x ∈ _
      rw [show F x=f ⟨x,hx⟩ by simp only [F,dif_pos hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_left (hfspan ⟨x,hx⟩)
    · change F x ∈ _
      rw [show F x=g ⟨x,Or.inl hx⟩ by simp only [F,dif_neg hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_right (hgspan ⟨x,Or.inl hx⟩)

set_option maxHeartbeats 2000000 in
lemma rooted_word_branch_gluing_count {U V : Type*} [DecidableEq V]
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (l₀ : List V) (hl : l₀.Nodup) (hne : l₀ ≠ []) :
    rootedWordCount (T.induce A) ⟨r,hr⟩ G l₀ +
      rootedWordCount (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ G l₀ ≤
      fullWordCount l₀ G.Adj (fun _ _ => True)+(permutationWords l₀).card+rootedWordCount T r G l₀ := by
  apply full_word_gluing_count l₀ hl hne
  · exact rootedWordFamily_restrict T G A r hr
  · exact rootedWordFamily_glue T G A r hr hsep

end Erdos548

namespace Erdos548

set_option maxHeartbeats 2000000 in
lemma tree_edge_partition {U : Type} (T : SimpleGraph U) (hT : T.IsTree)
    (r s : U) (hrs : T.Adj r s) :
    ∃ A : Set U, r ∈ A ∧ s ∉ A ∧ (T.induce A).IsTree ∧ (T.induce Aᶜ).IsTree ∧
      ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r ∧ y=s := by
  classical
  let D := T \ fromEdgeSet {s(r,s)}
  have hno : ¬D.Reachable r s :=
    (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hrs))
  have hdeleted : ∀ {x y}, T.Adj x y → ¬D.Adj x y →
      (x=r ∧ y=s) ∨ (x=s ∧ y=r) := by
    intro x y hxy hn
    have he : s(x,y)=s(r,s) := by
      by_contra he
      apply hn
      exact ⟨hxy,by simp [fromEdgeSet_adj,he]⟩
    exact Sym2.eq_iff.mp he
  have hwalk : ∀ {x y} (p : T.Walk x y),
      (D.Reachable r y ∨ D.Reachable s y) → (D.Reachable r x ∨ D.Reachable s x) := by
    intro x y p
    induction p with
    | nil => exact fun h => h
    | @cons x y z hxy p ih =>
      intro h
      have hy := ih h
      by_cases he : D.Adj x y
      · exact hy.elim (fun h => Or.inl (h.trans he.symm.reachable))
          (fun h => Or.inr (h.trans he.symm.reachable))
      · rcases hdeleted hxy he with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact Or.inl Reachable.rfl
        · exact Or.inr Reachable.rfl
  have hcover : ∀ x, D.Reachable r x ∨ D.Reachable s x := by
    intro x
    obtain ⟨p⟩ := hT.connected.preconnected x r
    exact hwalk p (Or.inl Reachable.rfl)
  let A := (D.connectedComponentMk r).supp
  have hmem : ∀ x, x ∈ A ↔ D.Reachable r x := by
    intro x
    simp only [A,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq,D.reachable_comm]
  have hrA : r ∈ A := (hmem r).mpr Reachable.rfl
  have hsA : s ∉ A := fun h => hno ((hmem s).mp h)
  have hAc : Aᶜ=(D.connectedComponentMk s).supp := by
    ext x
    simp only [Set.mem_compl_iff,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
    constructor
    · intro hx
      exact ((hcover x).resolve_left (fun h => hx ((hmem x).mpr h))).symm
    · intro hx hxa
      exact hno (((hmem x).mp hxa).trans hx)
  have hAconn : (T.induce A).Connected :=
    Connected.mono (show D.induce A ≤ T.induce A from fun _ _ h => h.1)
      (D.connectedComponentMk r).connected_toSimpleGraph
  have hAcconn : (T.induce Aᶜ).Connected := by
    rw [hAc]
    exact Connected.mono (show D.induce (D.connectedComponentMk s).supp ≤
      T.induce (D.connectedComponentMk s).supp from fun _ _ h => h.1)
      (D.connectedComponentMk s).connected_toSimpleGraph
  refine ⟨A,hrA,hsA,⟨hAconn,hT.isAcyclic.induce A⟩,
    ⟨hAcconn,hT.isAcyclic.induce Aᶜ⟩,?_⟩
  intro x hx y hy hxy
  have hn : ¬D.Adj x y := by
    intro h
    exact hy ((hmem y).mpr (((hmem x).mp hx).trans h.reachable))
  rcases hdeleted hxy hn with h | ⟨rfl,rfl⟩
  · exact h
  · exact (hsA hx).elim

end Erdos548

/- A nonleaf root splits a finite tree into two smaller rooted trees. -/
open SimpleGraph
namespace Erdos548

set_option maxHeartbeats 2000000 in
lemma tree_root_partition {U : Type} [Finite U] (T : SimpleGraph U) (hT : T.IsTree)
    (r s z : U) (hrs : T.Adj r s) (hrz : T.Adj r z) (hsz : s ≠ z) :
    ∃ A : Set U, ∃ _hr : r ∈ A,
      (T.induce A).IsTree ∧ (T.induce (Aᶜ ∪ {r})).IsTree ∧
      2 ≤ Nat.card A ∧ 2 ≤ Nat.card (Aᶜ ∪ {r} : Set U) ∧
      Nat.card A < Nat.card U ∧ Nat.card (Aᶜ ∪ {r} : Set U) < Nat.card U ∧
      Nat.card A + Nat.card (Aᶜ ∪ {r} : Set U) = Nat.card U + 1 ∧
      ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r := by
  classical
  obtain ⟨A,hr,hs,hA,hAc,hcut⟩ := tree_edge_partition T hT r s hrs
  have hz : z ∈ A := by
    by_contra hz
    exact hsz (hcut r hr z hz hrz).2.symm
  have hB : (T.induce (Aᶜ ∪ {r})).IsTree := by
    exact ⟨connected_induce_union hAc.connected.preconnected
      Preconnected.of_subsingleton hs (Set.mem_singleton r) hrs.symm,
      hT.isAcyclic.induce _⟩
  have hA2 : 2 ≤ A.ncard := by
    have hh : ({r,z} : Set U) ⊆ A := by simpa only [Set.insert_subset_iff,Set.singleton_subset_iff] using And.intro hr hz
    simpa only [Set.ncard_pair hrz.ne] using Set.ncard_le_ncard hh
  have hB2 : 2 ≤ (Aᶜ ∪ {r}).ncard := by
    have hh : ({s,r} : Set U) ⊆ Aᶜ ∪ {r} := by
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,Set.mem_union,Set.mem_compl_iff,Set.mem_singleton_iff]
      exact ⟨Or.inl hs,Or.inr trivial⟩
    simpa only [Set.ncard_pair hrs.ne.symm] using Set.ncard_le_ncard hh
  have hAlt : A.ncard < Nat.card U := Set.ncard_lt_card (by
    intro he
    exact hs (he ▸ Set.mem_univ s))
  have hBlt : (Aᶜ ∪ {r}).ncard < Nat.card U := Set.ncard_lt_card (by
    intro he
    have hm : z ∈ Aᶜ ∪ {r} := he ▸ Set.mem_univ z
    exact hm.elim (fun hh => hh hz) hrz.ne.symm)
  have hcard : A.ncard + (Aᶜ ∪ {r}).ncard = Nat.card U+1 := by
    rw [Set.union_singleton,Set.ncard_insert_of_notMem (by simpa using hr)]
    rw [← Nat.add_assoc,Set.ncard_add_ncard_compl]
  exact ⟨A,hr,hA,hB,hA2,hB2,hAlt,hBlt,hcard,fun x hx y hy hxy => (hcut x hx y hy hxy).1⟩

end Erdos548

/- Every marked word cut supports any rooted graph of order two. -/
open SimpleGraph
namespace Erdos548

set_option maxHeartbeats 2000000 in
lemma rootedWordFamily_of_card_two {U V : Type*} [Fintype U] [DecidableEq V]
    (T : SimpleGraph U) (r : U) (ht : Fintype.card U = 2)
    (G : SimpleGraph V) (b w : V) (hbw : G.Adj b w) (X : Finset V) (hw : w ∈ X) :
    RootedWordFamily T r G b X := by
  classical
  have hc : Fintype.card ({r}ᶜ : Set U) ≤ 1 := by
    rw [Fintype.card_compl_set,ht]
    simp
  have : Subsingleton ({r}ᶜ : Set U) := Fintype.card_le_one_iff_subsingleton.mp hc
  have hnonroot : ∀ x y : U, x ≠ r → y ≠ r → x=y := by
    intro x y hx hy
    exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : ({r}ᶜ : Set U)) ⟨y,hy⟩)
  let F : U → V := fun x => if x=r then b else w
  have hinj : Function.Injective F := by
    intro x y he
    by_cases hx : x=r <;> by_cases hy : y=r
    · exact hx.trans hy.symm
    · exact (hbw.ne (by simpa only [F,if_pos hx,if_neg hy] using he)).elim
    · exact (hbw.ne.symm (by simpa only [F,if_neg hx,if_pos hy] using he)).elim
    · exact hnonroot x y hx hy
  have hadj : ∀ {x y}, T.Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    by_cases hx : x=r <;> by_cases hy : y=r
    · exact (hxy.ne (hx.trans hy.symm)).elim
    · simpa only [F,if_pos hx,if_neg hy] using hbw
    · simpa only [F,if_neg hx,if_pos hy] using hbw.symm
    · exact (hxy.ne (hnonroot x y hx hy)).elim
  refine ⟨⟨⟨F,hadj⟩,hinj⟩,?_,?_⟩
  · change F r=b
    simp only [F,if_pos rfl]
  · intro x
    change F x ∈ _
    by_cases hx : x=r
    · simp only [F,if_pos hx,Finset.mem_insert_self]
    · simpa only [F,if_neg hx] using Finset.mem_insert_of_mem hw

set_option maxHeartbeats 2000000 in
lemma rooted_word_count_base {U V : Type*} [Fintype U] [DecidableEq V]
    (T : SimpleGraph U) (r : U) (ht : Fintype.card U = 2)
    (G : SimpleGraph V) (l₀ : List V) :
    fullWordCount l₀ G.Adj (fun _ _ => True) ≤ rootedWordCount T r G l₀ := by
  classical
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hl,hk,b,q,he,hm,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
  obtain ⟨w,hw,hbw⟩ := hm
  refine (mem_fullGoodWordCuts _ _ _ _ _).mpr ⟨hl,hk,b,q,he,⟨w,hw,hbw⟩,?_⟩
  apply rootedWordFamily_of_card_two T r ht G b w hbw
  exact List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by simpa only [hw] using (show w ∈ some w from rfl)))

end Erdos548

namespace Erdos548

noncomputable def leafRestoreIso {U : Type} (T : SimpleGraph U) (l p : U)
    (hlp : T.Adj l p) (honly : ∀ x, T.Adj l x → x = p) :
    attachLeaves (T.induce {l}ᶜ) ⟨p,hlp.ne.symm⟩ 1 ≃g T := by
  classical
  let f : ({l}ᶜ : Set U) ⊕ Fin 1 → U := Sum.elim Subtype.val (fun _ => l)
  let g : U → ({l}ᶜ : Set U) ⊕ Fin 1 := fun x => if hx : x = l then Sum.inr 0 else Sum.inl ⟨x,hx⟩
  have hfg : Function.RightInverse g f := by
    intro x
    by_cases hx : x = l <;> simp [f,g,hx]
  have hgf : Function.LeftInverse g f := by
    rintro (x | x)
    · have hx : x.val ≠ l := x.property
      simp only [f,Sum.elim_inl,g,dif_neg hx]
    · have hx : x = 0 := Subsingleton.elim _ _
      subst x
      simp only [f,Sum.elim_inr,g,dif_pos rfl]
  refine ⟨⟨f,g,hgf,hfg⟩,?_⟩
  rintro (x | x) (y | y)
  · rfl
  · change T.Adj x.val l ↔ x = ⟨p,hlp.ne.symm⟩
    constructor
    · exact fun h => Subtype.ext (honly x.val h.symm)
    · intro h
      rw [h]
      exact hlp.symm
  · change T.Adj l y.val ↔ y = ⟨p,hlp.ne.symm⟩
    constructor
    · exact fun h => Subtype.ext (honly y.val h)
    · intro h
      rw [h]
      exact hlp
  · change T.Adj l l ↔ False
    simp

@[simp] lemma leafRestoreIso_inl {U : Type} (T : SimpleGraph U) (l p : U)
    (hlp : T.Adj l p) (honly : ∀ x, T.Adj l x → x = p) (x : ({l}ᶜ : Set U)) :
    leafRestoreIso T l p hlp honly (Sum.inl x) = x.val := rfl

@[simp] lemma leafRestoreIso_inr {U : Type} (T : SimpleGraph U) (l p : U)
    (hlp : T.Adj l p) (honly : ∀ x, T.Adj l x → x = p) :
    leafRestoreIso T l p hlp honly (Sum.inr 0) = l := rfl

end Erdos548

/-!
# Lists for the two colors in the permutation proof
LKS-16 by @rafajero with Codex. Adapted from Erdos548.lean,
github.com/tadamcz/erdos548, blob 393c2e60a872d00f4a9df6b40fbb2a518eff18dc.
Proof of the unrestricted case by GPT-6 Astra in the FrontierMath
Erdős benchmark. Apache 2.0. See ES-NOTICE.md and ES-LICENSE.
-/
open SimpleGraph Erdos548 Finset
namespace LKS.Lists
open Classical
variable {U V : Type} [DecidableEq V]

def mark (G : SimpleGraph V) (L : Bool → Finset V) (i : Bool) (x y : V) :=
  x ∈ L i ∧ y ∈ L (!i) ∧ G.Adj x y

def family (T : SimpleGraph U) (r : U) (c : U → Bool)
    (G : SimpleGraph V) (L : Bool → Finset V) (b : V) (X : Finset V) :=
  ∃ f : T.Copy G, f r = b ∧ (∀ x, f x ∈ L (c x)) ∧ ∀ x, f x ∈ insert b X

noncomputable def count (T : SimpleGraph U) (r : U) (c : U → Bool)
    (G : SimpleGraph V) (L : Bool → Finset V) (l : List V) :=
  fullWordCount l (mark G L (c r)) (family T r c G L)

set_option maxHeartbeats 2000000 in
lemma glueCount {α : Type*} [DecidableEq α]
    (l₀ : List α) (hl : l₀.Nodup) (X : Finset α)
    (N : α → α → Prop) (A B C : α → Finset α → Prop)
    (root : ∀ b R, B b R → b ∈ X)
    (hCA : ∀ b X, C b X → A b X)
    (hglue : ∀ b R X, Disjoint R X → A b R → B b X → C b (R ∪ X)) :
    fullWordCount l₀ N A + fullWordCount l₀ N B ≤
      fullWordCount l₀ N (fun _ _ => True) + X.card * (l₀.length-1).factorial + fullWordCount l₀ N C := by
  classical
  have hh : ∀ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (A b)).card +
        (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (B b)).card ≤
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (fun _ => True)).card +
        (if b ∈ X then (l₀.length-1).factorial else 0) +
        (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (C b)).card := by
    intro b hb
    have he := marked_word_gluing_count (permutationWords (l₀.erase b)) (l₀.length-1) (N b)
      (A b) (B b) (C b)
      (fun q hq => ((mem_permutationWords _ _).mp hq).length_eq.trans
        (List.length_erase_of_mem (List.mem_toFinset.mp hb)))
      (fun q hq => ((mem_permutationWords _ _).mp hq).nodup_iff.mpr (hl.erase b))
      (fun q hq q' hp => (mem_permutationWords _ _).mpr
        (hp.trans ((mem_permutationWords _ _).mp hq))) (hCA b) (hglue b)
    rw [allowedWordCuts_card] at he
    by_cases bx : b ∈ X
    · rw [if_pos bx]
      rw [permutationWords_card _ (hl.erase b),List.length_erase_of_mem (List.mem_toFinset.mp hb)] at he
      omega
    have empty (q : Finset α) (h : B b q) : False := bx (root _ _ h)
    have zero : (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (B b)).card = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun p h => empty _ (mem_filter.mp h).2.2
    have small := card_le_card (goodWordCuts_mono (permutationWords (l₀.erase b)) (l₀.length-1) (N b) (fun _ => True) (A b) (fun _ _ => trivial))
    omega
  have hs := Finset.sum_le_sum hh
  simp only [Finset.sum_add_distrib] at hs
  rw [← sum_filter, sum_const, nsmul_eq_mul,Nat.cast_id] at hs
  simp only [fullWordCount_eq_sum]
  have le := Nat.mul_le_mul_right (l₀.length-1).factorial (card_le_card
    (show l₀.toFinset.filter (fun b => b ∈ X) ⊆ X from fun _ h => (mem_filter.mp h).2))
  omega

set_option maxHeartbeats 2000000 in
lemma transfer {α : Type*} [DecidableEq α]
    (l₀ : List α) (N N' : α → α → Prop) (A B : α → Finset α → Prop)
    (X : Finset α) (hl : l₀.Nodup) (hall : ∀ b, b ∈ l₀) (root : ∀ b R, A b R → b ∈ X)
    (hstep : ∀ l, l.Perm l₀ → ∀ k, k<l₀.length → FullWordQualifies N A l k →
      ∀ j, j<k → FullWordQualifies N A l j →
        FullWordQualifies N' B (reverseWordAt l (k+1)) k) :
    fullWordCount l₀ N A ≤ fullWordCount l₀ N' B + X.card * (l₀.length-1).factorial := by
  classical
  let D := fullGoodWordCuts l₀ N A
  let M := D.filter (fun p => ∃ j, j<p.2 ∧ FullWordQualifies N A p.1 j)
  have hMD : M ⊆ D := Finset.filter_subset _ _
  have hfirst : (D \ M).card ≤ X.card * (l₀.length-1).factorial := by
    let F := fun b => (permutationWords (l₀.erase b)).image (List.cons b)
    have bound : (X.biUnion F).card ≤ X.card * (l₀.length-1).factorial := by
      apply card_biUnion_le_card_mul
      intro b hb
      by_cases h : b ∈ l₀
      · apply card_image_le.trans
        rw [permutationWords_card _ (hl.erase b),List.length_erase_of_mem h]
      -- Restrict heads to those occurring in the word.
      exact False.elim (h (hall b))
    refine le_trans ?_ bound
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      have hpD := (Finset.mem_sdiff.mp hp).1
      obtain ⟨perm,_,b,q,eq,_,ok⟩ := (mem_fullGoodWordCuts l₀ N A p.1 p.2).mp hpD
      rw [eq] at perm
      exact mem_biUnion.mpr ⟨b,root _ _ ok,mem_image.mpr
        ⟨q,(mem_permutationWords _ _).mpr (List.cons_perm_iff_perm_erase.mp perm).2,eq.symm⟩⟩
    · intro p hp q hq he
      have hpD := (mem_fullGoodWordCuts l₀ N A p.1 p.2).mp (Finset.mem_sdiff.mp hp).1
      have hqD := (mem_fullGoodWordCuts l₀ N A q.1 q.2).mp (Finset.mem_sdiff.mp hq).1
      apply Prod.ext he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · apply (Finset.mem_sdiff.mp hq).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,
          p.2,h,he ▸ hpD.2.2⟩
      · apply (Finset.mem_sdiff.mp hp).2
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,
          q.2,h,he.symm ▸ hqD.2.2⟩
  have hmove : M.card ≤ (fullGoodWordCuts l₀ N' B).card := by
    apply Finset.card_le_card_of_injOn reverseCutPair
    · rintro ⟨l,k⟩ hp
      obtain ⟨hpD,j,hjk,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hk,hs⟩ := (mem_fullGoodWordCuts l₀ N A l k).mp hpD
      exact (mem_fullGoodWordCuts l₀ N' B _ _).mpr
        ⟨(reverseWordAt_perm l (k+1)).trans hl,hk,hstep l hl k hk hs j hjk hj⟩
    · exact fun _ _ _ _ h => reverseCutPair_injective h
  have he := Finset.card_sdiff_add_card_eq_card hMD
  change D.card ≤ (fullGoodWordCuts l₀ N' B).card + X.card * (l₀.length-1).factorial
  omega


set_option maxHeartbeats 2000000 in
lemma leafStep (T : SimpleGraph U) (r s : U) (hrs : T.Adj r s)
    (leaf : ∀ x, T.Adj r x → x=s) (c : U → Bool) (flip : c r = !c s)
    (G : SimpleGraph V) (L : Bool → Finset V) (l : List V) (hl : l.Nodup)
    (k : ℕ) (hk : k<l.length)
    (hs : FullWordQualifies (mark G L (c s))
      (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) G L) l k)
    (j : ℕ) (hjk : j<k)
    (hj : FullWordQualifies (mark G L (c s))
      (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) G L) l j) :
    FullWordQualifies (mark G L (c r)) (family T r c G L) (reverseWordAt l (k+1)) k := by
  classical
  obtain ⟨b,q,rfl,hm,_⟩ := hs
  have hkq : k ≤ q.length := by simpa only [List.length_cons,Nat.lt_add_one_iff] using hk
  have hj' := (fullWordQualifies_cons (mark G L (c s)) (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) G L) b q j).mp hj
  obtain ⟨f,hfr,fc,hspan⟩ := hj'.2
  obtain ⟨w,hw,bok,wok,hbw⟩ := hm
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hw
  let z := q.drop k
  have hq : q=p++w::z := by
    have he := List.take_append_drop k q
    rw [hp] at he
    simpa only [List.append_assoc,List.singleton_append] using he.symm
  have hpk : p.length+1=k := by
    have he := congrArg List.length hp
    simp only [List.length_take,List.length_append,List.length_singleton] at he
    omega
  have hjp : j ≤ p.length := by omega
  have htakej : q.take j=p.take j := by
    rw [hq,List.take_append_of_le_length hjp]
  have hnq : q.Nodup := (List.nodup_cons.mp hl).2
  have hnd : (p++w::z).Nodup := hq ▸ hnq
  have hwP : w ∉ p := by
    intro hh
    exact (List.disjoint_left.mp hnd.disjoint) hh List.mem_cons_self
  have hfree : w ∉ Set.range f := by
    rintro ⟨x,hx⟩
    have hh := hspan x
    rw [hx] at hh
    rcases Finset.mem_insert.mp hh with he | he
    · exact hbw.ne he.symm
    · rw [htakej] at he
      exact hwP (List.mem_of_mem_take (List.mem_toFinset.mp he))
  obtain ⟨F,hF,hFw⟩ := attach_single_leaf_copy (T.induce {r}ᶜ) G ⟨s,hrs.ne.symm⟩ f w (by rw [hfr]; exact hbw) hfree
  have hrev : reverseWordAt (b::q) (k+1)=w::(p.reverse++b::z.reverse) := by
    rw [hq,← hpk]
    simpa only [Nat.add_assoc] using reverseWordAt_decomposition b w p z
  have hnewtake : (p.reverse++b::z.reverse).take k=p.reverse++[b] := by
    have he : p.reverse++b::z.reverse=(p.reverse++[b])++z.reverse := by
      simp only [List.append_assoc,List.singleton_append]
    have hlen : (p.reverse++[b]).length=k := by
      simp only [List.length_append,List.length_reverse,List.length_singleton]
      exact hpk
    rw [he,← hlen,List.take_left]
  rw [hrev]
  apply (fullWordQualifies_cons (mark G L (c r)) _ _ _ _).mpr
  constructor
  · rw [hnewtake]
    exact ⟨b,List.getLast?_concat,by rw [flip]; exact wok,by rw [flip,Bool.not_not]; exact bok,hbw.symm⟩
  · let e := leafRestoreIso T r s hrs leaf
    refine ⟨F.comp e.symm.toCopy,?_,?_,?_⟩
    · change F (e.symm r) = w
      have er : e.symm r = Sum.inr 0 := e.symm_apply_eq.mpr rfl
      rw [er,hFw]
    · intro i
      change F (e.symm i) ∈ L (c i)
      obtain ⟨x,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      cases x with
      | inl x => rw [hF]; exact fc x
      | inr x =>
        have hx : x=0 := Subsingleton.elim _ _
        subst x
        rw [hFw]
        change w ∈ L (c r)
        rw [flip]; exact wok
    intro i
    change F (e.symm i) ∈ _
    generalize e.symm i = a
    rcases a with x|x
    · rw [hF x,hnewtake]
      apply Finset.mem_insert_of_mem
      have hh := hspan x
      rcases Finset.mem_insert.mp hh with hx | hx
      · rw [hx]
        exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _))
      · rw [htakej] at hx
        apply List.mem_toFinset.mpr
        apply List.mem_append_left
        exact List.mem_reverse.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    · have hx : x=0 := Subsingleton.elim _ _
      subst x
      rw [hFw]
      exact Finset.mem_insert_self _ _


set_option maxHeartbeats 2000000 in
lemma glue (c : U → Bool) (L : Bool → Finset V)
    (T : SimpleGraph U) (G : SimpleGraph V) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (b : V) (R X : Finset V) (hd : Disjoint R X)
    (hf : family (T.induce A) ⟨r,hr⟩ (fun x => c x.val) G L b R)
    (hg : family (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ (fun x => c x.val) G L b X) :
    family T r c G L b (R ∪ X) := by
  classical
  obtain ⟨f,hfr,fc,hfspan⟩ := hf
  obtain ⟨g,hgr,gc,hgspan⟩ := hg
  let F : U → V := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else g ⟨x,Or.inl hx⟩
  have hcross : ∀ x : A, ∀ y : (Aᶜ ∪ {r} : Set U), y.val ∉ A → f x ≠ g y := by
    intro x y hy he
    have hgneq : g y ≠ b := by
      intro hb
      have hy' : y=⟨r,Or.inr rfl⟩ := g.injective (hb.trans hgr.symm)
      exact hy (by simpa only [hy'] using hr)
    have hfR : f x ∈ R := (Finset.mem_insert.mp (hfspan x)).resolve_left (fun hh => hgneq (he.symm.trans hh))
    have hgX : g y ∈ X := (Finset.mem_insert.mp (hgspan y)).resolve_left hgneq
    exact Finset.disjoint_left.mp hd hfR (he.symm ▸ hgX)
  have hmap : ∀ {x y}, T.Adj x y → G.Adj (F x) (F y) := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa only [F,dif_pos hx,dif_pos hy] using
        (show G.Adj (f ⟨x,hx⟩) (f ⟨y,hy⟩) from f.toHom.map_adj hxy)
    · have hxr := hsep x hx y hy hxy
      subst x
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨r,Or.inr rfl⟩ ⟨y,Or.inl hy⟩ from hxy)
      change G.Adj (g ⟨r,Or.inr rfl⟩) (g ⟨y,Or.inl hy⟩) at he
      simpa only [F,dif_pos hr,dif_neg hy,hfr,hgr] using he
    · have hyr := hsep y hy x hx hxy.symm
      subst y
      have he := g.toHom.map_adj (show (T.induce (Aᶜ ∪ {r})).Adj
        ⟨x,Or.inl hx⟩ ⟨r,Or.inr rfl⟩ from hxy)
      change G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨r,Or.inr rfl⟩) at he
      simpa only [F,dif_neg hx,dif_pos hr,hfr,hgr] using he
    · simpa only [F,dif_neg hx,dif_neg hy] using
        (show G.Adj (g ⟨x,Or.inl hx⟩) (g ⟨y,Or.inl hy⟩) from g.toHom.map_adj hxy)
  have hinj : Function.Injective F := by
    intro x y he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have he' : f ⟨x,hx⟩=f ⟨y,hy⟩ := by simpa only [F,dif_pos hx,dif_pos hy] using he
      exact congrArg Subtype.val (f.injective he')
    · exact (hcross ⟨x,hx⟩ ⟨y,Or.inl hy⟩ hy (by simpa only [F,dif_pos hx,dif_neg hy] using he)).elim
    · exact (hcross ⟨y,hy⟩ ⟨x,Or.inl hx⟩ hx (by simpa only [F,dif_neg hx,dif_pos hy] using he.symm)).elim
    · have he' : g ⟨x,Or.inl hx⟩=g ⟨y,Or.inl hy⟩ := by simpa only [F,dif_neg hx,dif_neg hy] using he
      exact congrArg Subtype.val (g.injective he')
  refine ⟨⟨⟨F,hmap⟩,hinj⟩,?_,?_,?_⟩
  · change F r = b
    simpa only [F,dif_pos hr] using hfr
  · intro x
    change F x ∈ L (c x)
    by_cases hx : x ∈ A
    · simpa only [F,dif_pos hx] using fc ⟨x,hx⟩
    · simpa only [F,dif_neg hx] using gc ⟨x,Or.inl hx⟩
  · intro x
    by_cases hx : x ∈ A
    · change F x ∈ _
      rw [show F x=f ⟨x,hx⟩ by simp only [F,dif_pos hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_left (hfspan ⟨x,hx⟩)
    · change F x ∈ _
      rw [show F x=g ⟨x,Or.inl hx⟩ by simp only [F,dif_neg hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_right (hgspan ⟨x,Or.inl hx⟩)


set_option maxHeartbeats 2000000 in
lemma initial [Fintype V] (L : Bool → Finset V) (i : Bool)
    (G : SimpleGraph V) (l₀ : List V) (hl : l₀.Nodup) (hall : ∀ b, b ∈ l₀) :
    fullWordCount l₀ (mark G L i) (fun _ _ => True) =
      (l₀.length-1).factorial * (∑ b ∈ L i, ((L (!i)).filter (G.Adj b)).card) := by
  classical
  have hset : l₀.toFinset=Finset.univ := by
    ext b
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact hall b
  have hfiber : ∀ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (mark G L i b) (fun _ => True)).card =
        (l₀.length-1).factorial * (if b ∈ L i then ((L (!i)).filter (G.Adj b)).card else 0) := by
    intro b hb
    have hlen : ∀ q ∈ permutationWords (l₀.erase b), q.length=l₀.length-1 := by
      intro q hq
      rw [((mem_permutationWords _ _).mp hq).length_eq,List.length_erase_of_mem (hall b)]
    have hnodup : ∀ q ∈ permutationWords (l₀.erase b), q.Nodup := by
      intro q hq
      exact ((mem_permutationWords _ _).mp hq).nodup_iff.mpr (hl.erase b)
    rw [goodWordCuts_true_card _ _ _ hlen hnodup]
    have hterm : ∀ q ∈ permutationWords (l₀.erase b), (q.toFinset.filter (mark G L i b)).card=(if b ∈ L i then ((L (!i)).filter (G.Adj b)).card else 0) := by
      intro q hq
      have hp : (b::q).Perm l₀ := List.cons_perm_iff_perm_erase.mpr
        ⟨hall b,(mem_permutationWords _ _).mp hq⟩
      by_cases hb : b ∈ L i
      · rw [if_pos hb]
        congr 1
        ext v
        simp only [Finset.mem_filter,List.mem_toFinset,mark,hb,true_and]
        refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
        have hm : v ∈ b::q := hp.mem_iff.mpr (hall v)
        exact (List.mem_cons.mp hm).resolve_left (fun hh => hv.2.ne hh.symm)
      rw [if_neg hb]
      simp [mark,hb]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_const,nsmul_eq_mul,permutationWords_card _ (hl.erase b),
      List.length_erase_of_mem (hall b),Nat.cast_id]
  rw [fullWordCount_eq_sum,Finset.sum_congr rfl hfiber,← Finset.mul_sum,hset,← sum_filter]
  simp

set_option maxHeartbeats 2000000 in
lemma reverseBase [Fintype V] (L : Bool → Finset V) (i : Bool)
    (G : SimpleGraph V) (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    fullWordCount l (mark G L (!i)) (fun _ _ => True) =
    fullWordCount l (mark G L i) (fun _ _ => True) := by
  rw [initial _ _ _ l hl hall,initial _ _ _ l hl hall,Bool.not_not]
  congr 1
  have eq (X : Finset V) (b : V) : (X.filter (G.Adj b)).card = ∑ v ∈ X, if G.Adj b v then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]


set_option maxHeartbeats 2000000 in
lemma two [Fintype U] (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (flip : c s = !c r)
    (G : SimpleGraph V) (L : Bool → Finset V) (l : List V) :
    fullWordCount l (mark G L (c r)) (fun _ _ => True) ≤ count T r c G L l ∧
      (∑ x, (L (!c x)).card) = (L false).card + (L true).card := by
  classical
  have all : (univ : Finset U) = {r,s} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ht,card_pair e.ne]
  constructor
  · apply card_le_card
    intro p hp
    obtain ⟨hl,hk,b,q,he,hm,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
    obtain ⟨w,hw,ok⟩ := hm
    refine (mem_fullGoodWordCuts _ _ _ _ _).mpr ⟨hl,hk,b,q,he,⟨w,hw,ok⟩,?_⟩
    obtain ⟨hb,hc,bw⟩ := ok
    have hq : w ∈ (q.take p.2).toFinset :=
      List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by simpa only [hw] using (show w ∈ some w from rfl)))
    obtain ⟨f,fr,span⟩ := rootedWordFamily_of_card_two T r ht G b w bw {w} (mem_singleton_self _)
    refine ⟨f,fr,?_,fun i => insert_subset_insert b (singleton_subset_iff.mpr hq) (span i)⟩
    intro i
    have hi := mem_univ i
    rw [all,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [fr]; exact hb
    have fs := (mem_insert.mp (span i)).resolve_left (fun h => e.ne (f.injective (fr.trans h.symm)))
    rw [flip,mem_singleton.mp fs]; exact hc
  rw [all,sum_pair e.ne,flip,Bool.not_not]
  cases c r <;> simp [Nat.add_comm]


set_option maxHeartbeats 2000000 in
lemma splitWeight [Fintype U] (f : U → ℕ) (A B : Set U) [Fintype A] [Fintype B]
    (r : U) (uni : A ∪ B = Set.univ) (inter : A ∩ B = {r}) :
    (∑ x : A, f x.val) + (∑ x : B, f x.val) = (∑ x, f x) + f r := by
  classical
  let X := univ.filter fun x => x ∈ A
  let Y := univ.filter fun x => x ∈ B
  have union : X ∪ Y = univ := by
    ext x
    have h : x ∈ A ∪ B := uni.symm ▸ Set.mem_univ x
    simpa [X,Y] using h
  have both : X ∩ Y = {r} := by
    ext x
    have h : x ∈ A ∩ B ↔ x ∈ ({r} : Set U) := by rw [inter]
    simpa [X,Y] using h
  rw [← sum_subtype X (fun x => by simp [X]) f,← sum_subtype Y (fun x => by simp [Y]) f,
    ← sum_union_inter,union,both,sum_singleton]

set_option maxHeartbeats 2000000 in
lemma dropWeight [Fintype U] (f : U → ℕ) (r : U) [Fintype ({r}ᶜ : Set U)] :
    (∑ x : ({r}ᶜ : Set U), f x.val) + f r = ∑ x, f x := by
  classical
  rw [← sum_subtype (univ.erase r) (fun x => by simp) f, sum_erase_add _ _ (mem_univ r)]

end LKS.Lists


/-!
# Antidirected trees with two allowed lists

LKS-19, @rafajero with Codex. The directed tree problem is due to
Addario-Berry, Havet, Linhares Sales, Reed and Thomassé. For the
unrestricted lists see Bryce Frederickson, Erdős–Sós via random cyclic
orderings (2026), https://arxiv.org/abs/2609.21159.
We prove the arc threshold in Owners.md, Lemma 2, by a rooted count
that also permits two overlapping vertex lists. A host relation may
contain both directions of a pair. Its only restriction is the absence
of loops.

Adapted from Lists.lean and the permutation proof of Erdős–Sós by
GPT-6 Astra in the FrontierMath Erdős benchmark (Tom Adamczewski,
Thomas Bloom, Epoch AI). Source github.com/tadamcz/erdos548, Git blob
393c2e60a872d00f4a9df6b40fbb2a518eff18dc. Apache 2.0, see
ES-NOTICE.md and ES-LICENSE.
-/

open SimpleGraph Erdos548 Finset
namespace LKS.Anti
open Classical
variable {U V : Type} [DecidableEq V]

/-- Read a host arc at its source or at its sink. -/
def arc (D : V → V → Prop) (i : Bool) (x y : V) : Prop :=
  if i then D x y else D y x

omit [DecidableEq V] in
set_option maxHeartbeats 2000000 in
lemma reverseArc (D : V → V → Prop) (i : Bool) (x y : V) :
    arc D (!i) x y = arc D i y x := by cases i <;> rfl

omit [DecidableEq V] in
set_option maxHeartbeats 2000000 in
lemma ne (D : V → V → Prop) (hD : ∀ x, ¬D x x) (i : Bool) {x y : V}
    (h : arc D i x y) : x ≠ y := by
  rintro rfl
  cases i <;> exact hD _ h

def mark (D : V → V → Prop) (L : Bool → Finset V) (i : Bool) (x y : V) :=
  x ∈ L i ∧ y ∈ L (!i) ∧ arc D i x y

set_option maxHeartbeats 2000000 in
/-- The color at the first endpoint determines the direction of every arc. -/
def family (T : SimpleGraph U) (r : U) (c : U → Bool)
    (D : V → V → Prop) (L : Bool → Finset V) (b : V) (X : Finset V) :=
  ∃ f : U ↪ V, f r = b ∧ (∀ i, f i ∈ L (c i)) ∧
    (∀ x y, T.Adj x y → arc D (c x) (f x) (f y)) ∧ ∀ i, f i ∈ insert b X

noncomputable def count (T : SimpleGraph U) (r : U) (c : U → Bool)
    (D : V → V → Prop) (L : Bool → Finset V) (l : List V) :=
  fullWordCount l (mark D L (c r)) (family T r c D L)

/-- A later mark at the former root supplies the new tip and exchanges
the direction used to mark letters. -/
lemma leafStep (T : SimpleGraph U) (r s : U) (hrs : T.Adj r s)
    (leaf : ∀ x, T.Adj r x → x=s) (c : U → Bool) (flip : c r = !c s)
    (D : V → V → Prop) (hD : ∀ x, ¬D x x) (L : Bool → Finset V) (l : List V) (hl : l.Nodup)
    (k : ℕ) (hk : k<l.length)
    (hs : FullWordQualifies (mark D L (c s))
      (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) D L) l k)
    (j : ℕ) (hjk : j<k)
    (hj : FullWordQualifies (mark D L (c s))
      (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) D L) l j) :
    FullWordQualifies (mark D L (c r)) (family T r c D L) (reverseWordAt l (k+1)) k := by
  classical
  obtain ⟨b,q,rfl,hm,_⟩ := hs
  have hkq : k ≤ q.length := by simpa only [List.length_cons,Nat.lt_add_one_iff] using hk
  have hj' := (fullWordQualifies_cons (mark D L (c s)) (family (T.induce {r}ᶜ) ⟨s,hrs.ne.symm⟩ (fun i => c i.val) D L) b q j).mp hj
  obtain ⟨f,hfr,fc,fa,hspan⟩ := hj'.2
  obtain ⟨w,hw,bok,wok,hbw⟩ := hm
  obtain ⟨p,hp⟩ := List.getLast?_eq_some_iff.mp hw
  let z := q.drop k
  have hq : q=p++w::z := by
    have he := List.take_append_drop k q
    rw [hp] at he
    simpa only [List.append_assoc,List.singleton_append] using he.symm
  have hpk : p.length+1=k := by
    have he := congrArg List.length hp
    simp only [List.length_take,List.length_append,List.length_singleton] at he
    omega
  have hjp : j ≤ p.length := by omega
  have htakej : q.take j=p.take j := by
    rw [hq,List.take_append_of_le_length hjp]
  have hnq : q.Nodup := (List.nodup_cons.mp hl).2
  have hnd : (p++w::z).Nodup := hq ▸ hnq
  have hwP : w ∉ p := by
    intro hh
    exact (List.disjoint_left.mp hnd.disjoint) hh List.mem_cons_self
  have hfree : w ∉ Set.range f := by
    rintro ⟨x,hx⟩
    have hh := hspan x
    rw [hx] at hh
    rcases Finset.mem_insert.mp hh with he | he
    · exact ne D hD _ hbw he.symm
    · rw [htakej] at he
      exact hwP (List.mem_of_mem_take (List.mem_toFinset.mp he))
  have hrev : reverseWordAt (b::q) (k+1)=w::(p.reverse++b::z.reverse) := by
    rw [hq,← hpk]
    simpa only [Nat.add_assoc] using reverseWordAt_decomposition b w p z
  have hnewtake : (p.reverse++b::z.reverse).take k=p.reverse++[b] := by
    have he : p.reverse++b::z.reverse=(p.reverse++[b])++z.reverse := by
      simp only [List.append_assoc,List.singleton_append]
    have hlen : (p.reverse++[b]).length=k := by
      simp only [List.length_append,List.length_reverse,List.length_singleton]
      exact hpk
    rw [he,← hlen,List.take_left]
  rw [hrev]
  apply (fullWordQualifies_cons (mark D L (c r)) _ _ _ _).mpr
  constructor
  · rw [hnewtake]
    exact ⟨b,List.getLast?_concat,by rw [flip]; exact wok,by rw [flip,Bool.not_not]; exact bok,by rw [flip,reverseArc]; exact hbw⟩
  let F := fun i => if h : i = r then w else f ⟨i,h⟩
  have fr : F r = w := by simp [F]
  have fi (i) (h : i ≠ r) : F i = f ⟨i,h⟩ := by simp [F,h]
  have fs : F s = b := (fi s hrs.ne.symm).trans hfr
  have inj : Function.Injective F := by
    intro x y eq
    by_cases hx : x = r <;> by_cases hy : y = r
    · exact hx.trans hy.symm
    · rw [hx,fr,fi _ hy] at eq
      exact (hfree ⟨_,eq.symm⟩).elim
    · rw [hy,fr,fi _ hx] at eq
      exact (hfree ⟨_,eq⟩).elim
    rw [fi _ hx,fi _ hy] at eq
    exact congrArg Subtype.val (f.injective eq)
  refine ⟨⟨F,inj⟩,fr,?_,?_,?_⟩
  · intro i
    change F i ∈ L (c i)
    by_cases h : i = r
    · rw [h,fr,flip]; exact wok
    rw [fi _ h]; exact fc ⟨i,h⟩
  · intro x y xy
    change arc D (c x) (F x) (F y)
    by_cases hx : x = r
    · subst x
      rw [leaf y xy,fr,fs,flip,reverseArc]; exact hbw
    by_cases hy : y = r
    · subst y
      rw [leaf x xy.symm,fs,fr]; exact hbw
    rw [fi _ hx,fi _ hy]; exact fa ⟨x,hx⟩ ⟨y,hy⟩ xy
  intro i
  change F i ∈ _
  by_cases h : i = r
  · rw [h,fr]; exact mem_insert_self _ _
  rw [fi _ h,hnewtake]
  apply mem_insert_of_mem
  rcases mem_insert.mp (hspan ⟨i,h⟩) with eq | hp'
  · simp [eq]
  rw [htakej] at hp'
  have := List.mem_of_mem_take (List.mem_toFinset.mp hp')
  simp [this]

set_option maxHeartbeats 2000000 in
lemma glue (c : U → Bool) (L : Bool → Finset V)
    (T : SimpleGraph U) (D : V → V → Prop) (A : Set U) (r : U) (hr : r ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, T.Adj x y → x=r)
    (b : V) (R X : Finset V) (hd : Disjoint R X)
    (hf : family (T.induce A) ⟨r,hr⟩ (fun x => c x.val) D L b R)
    (hg : family (T.induce (Aᶜ ∪ {r})) ⟨r,Or.inr rfl⟩ (fun x => c x.val) D L b X) :
    family T r c D L b (R ∪ X) := by
  classical
  obtain ⟨f,hfr,fc,fa,hfspan⟩ := hf
  obtain ⟨g,hgr,gc,ga,hgspan⟩ := hg
  let F : U → V := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else g ⟨x,Or.inl hx⟩
  have hcross : ∀ x : A, ∀ y : (Aᶜ ∪ {r} : Set U), y.val ∉ A → f x ≠ g y := by
    intro x y hy he
    have hgneq : g y ≠ b := by
      intro hb
      have hy' : y=⟨r,Or.inr rfl⟩ := g.injective (hb.trans hgr.symm)
      exact hy (by simpa only [hy'] using hr)
    have hfR : f x ∈ R := (Finset.mem_insert.mp (hfspan x)).resolve_left (fun hh => hgneq (he.symm.trans hh))
    have hgX : g y ∈ X := (Finset.mem_insert.mp (hgspan y)).resolve_left hgneq
    exact Finset.disjoint_left.mp hd hfR (he.symm ▸ hgX)
  have hmap : ∀ x y, T.Adj x y → arc D (c x) (F x) (F y) := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simpa only [F,dif_pos hx,dif_pos hy] using fa ⟨x,hx⟩ ⟨y,hy⟩ hxy
    · have hxr := hsep x hx y hy hxy
      subst x
      have he := ga ⟨r,Or.inr rfl⟩ ⟨y,Or.inl hy⟩ hxy
      simpa only [F,dif_pos hr,dif_neg hy,hfr,hgr] using he
    · have hyr := hsep y hy x hx hxy.symm
      subst y
      have he := ga ⟨x,Or.inl hx⟩ ⟨r,Or.inr rfl⟩ hxy
      simpa only [F,dif_neg hx,dif_pos hr,hfr,hgr] using he
    simpa only [F,dif_neg hx,dif_neg hy] using ga ⟨x,Or.inl hx⟩ ⟨y,Or.inl hy⟩ hxy
  have hinj : Function.Injective F := by
    intro x y he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have he' : f ⟨x,hx⟩=f ⟨y,hy⟩ := by simpa only [F,dif_pos hx,dif_pos hy] using he
      exact congrArg Subtype.val (f.injective he')
    · exact (hcross ⟨x,hx⟩ ⟨y,Or.inl hy⟩ hy (by simpa only [F,dif_pos hx,dif_neg hy] using he)).elim
    · exact (hcross ⟨y,hy⟩ ⟨x,Or.inl hx⟩ hx (by simpa only [F,dif_neg hx,dif_pos hy] using he.symm)).elim
    · have he' : g ⟨x,Or.inl hx⟩=g ⟨y,Or.inl hy⟩ := by simpa only [F,dif_neg hx,dif_neg hy] using he
      exact congrArg Subtype.val (g.injective he')
  refine ⟨⟨F,hinj⟩,?_,?_,hmap,?_⟩
  · change F r = b
    simpa only [F,dif_pos hr] using hfr
  · intro x
    change F x ∈ L (c x)
    by_cases hx : x ∈ A
    · simpa only [F,dif_pos hx] using fc ⟨x,hx⟩
    · simpa only [F,dif_neg hx] using gc ⟨x,Or.inl hx⟩
  · intro x
    by_cases hx : x ∈ A
    · change F x ∈ _
      rw [show F x=f ⟨x,hx⟩ by simp only [F,dif_pos hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_left (hfspan ⟨x,hx⟩)
    · change F x ∈ _
      rw [show F x=g ⟨x,Or.inl hx⟩ by simp only [F,dif_neg hx]]
      exact Finset.insert_subset_insert b Finset.subset_union_right (hgspan ⟨x,Or.inl hx⟩)


set_option maxHeartbeats 2000000 in
lemma initial [Fintype V] (L : Bool → Finset V) (i : Bool)
    (D : V → V → Prop) (hD : ∀ x, ¬D x x) (l₀ : List V) (hl : l₀.Nodup) (hall : ∀ b, b ∈ l₀) :
    fullWordCount l₀ (mark D L i) (fun _ _ => True) =
      (l₀.length-1).factorial * (∑ b ∈ L i, ((L (!i)).filter (arc D i b)).card) := by
  classical
  have hset : l₀.toFinset=Finset.univ := by
    ext b
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact hall b
  have hfiber : ∀ b ∈ l₀.toFinset,
      (goodWordCuts (permutationWords (l₀.erase b)) (l₀.length-1) (mark D L i b) (fun _ => True)).card =
        (l₀.length-1).factorial * (if b ∈ L i then ((L (!i)).filter (arc D i b)).card else 0) := by
    intro b hb
    have hlen : ∀ q ∈ permutationWords (l₀.erase b), q.length=l₀.length-1 := by
      intro q hq
      rw [((mem_permutationWords _ _).mp hq).length_eq,List.length_erase_of_mem (hall b)]
    have hnodup : ∀ q ∈ permutationWords (l₀.erase b), q.Nodup := by
      intro q hq
      exact ((mem_permutationWords _ _).mp hq).nodup_iff.mpr (hl.erase b)
    rw [goodWordCuts_true_card _ _ _ hlen hnodup]
    have hterm : ∀ q ∈ permutationWords (l₀.erase b), (q.toFinset.filter (mark D L i b)).card=(if b ∈ L i then ((L (!i)).filter (arc D i b)).card else 0) := by
      intro q hq
      have hp : (b::q).Perm l₀ := List.cons_perm_iff_perm_erase.mpr
        ⟨hall b,(mem_permutationWords _ _).mp hq⟩
      by_cases hb : b ∈ L i
      · rw [if_pos hb]
        congr 1
        ext v
        simp only [Finset.mem_filter,List.mem_toFinset,mark,hb,true_and]
        refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
        have hm : v ∈ b::q := hp.mem_iff.mpr (hall v)
        exact (List.mem_cons.mp hm).resolve_left (fun hh => ne D hD i hv.2 hh.symm)
      rw [if_neg hb]
      simp [mark,hb]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_const,nsmul_eq_mul,permutationWords_card _ (hl.erase b),
      List.length_erase_of_mem (hall b),Nat.cast_id]
  rw [fullWordCount_eq_sum,Finset.sum_congr rfl hfiber,← Finset.mul_sum,hset,← sum_filter]
  simp

set_option maxHeartbeats 2000000 in
lemma reverseBase [Fintype V] (L : Bool → Finset V) (i : Bool)
    (D : V → V → Prop) (hD : ∀ x, ¬D x x) (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    fullWordCount l (mark D L (!i)) (fun _ _ => True) =
    fullWordCount l (mark D L i) (fun _ _ => True) := by
  rw [initial _ _ D hD l hl hall,initial _ _ D hD l hl hall,Bool.not_not]
  congr 1
  have eq (X : Finset V) (j : Bool) (b : V) :
      (X.filter (arc D j b)).card = ∑ v ∈ X, if arc D j b v then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [reverseArc]

set_option maxHeartbeats 2000000 in
lemma two [Fintype U] (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (flip : c s = !c r)
    (D : V → V → Prop) (hD : ∀ x, ¬D x x) (L : Bool → Finset V) (l : List V) :
    fullWordCount l (mark D L (c r)) (fun _ _ => True) ≤ count T r c D L l ∧
      (∑ x, (L (!c x)).card) = (L false).card + (L true).card := by
  classical
  have all : (univ : Finset U) = {r,s} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ht,card_pair e.ne]
  constructor
  · apply card_le_card
    intro p hp
    obtain ⟨hl,hk,b,q,he,hm,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
    obtain ⟨w,hw,ok⟩ := hm
    refine (mem_fullGoodWordCuts _ _ _ _ _).mpr ⟨hl,hk,b,q,he,⟨w,hw,ok⟩,?_⟩
    obtain ⟨hb,hc,bw⟩ := ok
    have hq : w ∈ (q.take p.2).toFinset :=
      List.mem_toFinset.mpr (List.mem_of_mem_getLast? (by simpa only [hw] using (show w ∈ some w from rfl)))
    have cases' (i) : i = r ∨ i = s := by
      have hi := mem_univ i
      rwa [all,mem_insert,mem_singleton] at hi
    let F := fun i => if i = r then b else w
    have fr : F r = b := by simp [F]
    have fs : F s = w := by simp [F,e.ne.symm]
    have ne' := ne D hD _ bw
    have inj : Function.Injective F := by
      intro x y eq
      rcases cases' x with rfl|rfl <;> rcases cases' y with rfl|rfl
      · rfl
      · rw [fr,fs] at eq; exact (ne' eq).elim
      · rw [fs,fr] at eq; exact (ne' eq.symm).elim
      rfl
    refine ⟨⟨F,inj⟩,fr,?_,?_,?_⟩
    · intro i
      change F i ∈ L (c i)
      rcases cases' i with rfl|rfl
      · rw [fr]; exact hb
      rw [fs,flip]; exact hc
    · intro x y hxy
      change arc D (c x) (F x) (F y)
      rcases cases' x with rfl|rfl <;> rcases cases' y with rfl|rfl
      · exact (hxy.ne rfl).elim
      · rw [fr,fs]; exact bw
      · rw [flip,reverseArc,fs,fr]; exact bw
      exact (hxy.ne rfl).elim
    intro i
    change F i ∈ _
    rcases cases' i with rfl|rfl
    · rw [fr]; exact mem_insert_self _ _
    rw [fs]; exact mem_insert_of_mem hq
  rw [all,sum_pair e.ne,flip,Bool.not_not]
  cases c r <;> simp [Nat.add_comm]

set_option maxHeartbeats 2000000 in
/-- Rooted permutation inequality. The two extra terms on the left pay
for one vertex of each color in the initial edge. -/
lemma aux [Fintype V] (D : V → V → Prop) (hD : ∀ x, ¬D x x) (L : Bool → Finset V)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) (t : ℕ) :
    ∀ (U : Type) [Fintype U] (T : SimpleGraph U) (r : U) (_hT : T.IsTree)
      (_ht : Fintype.card U=t) (_ht2 : 2 ≤ t) (c : U → Bool)
      (_part : ∀ x y, T.Adj x y → c y = !c x),
      fullWordCount l (mark D L (c r)) (fun _ _ => True) +
        ((L false).card + (L true).card) * (l.length-1).factorial ≤
      count T r c D L l + ∑ x, (L (!c x)).card * (l.length-1).factorial := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro U _ T r hT ht ht2 c part
    classical
    have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨s,hrs⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    by_cases htbase : t=2
    · obtain ⟨ok,cost⟩ := two T r s hrs (ht.trans htbase) c (part r s hrs) D hD L l
      rw [← sum_mul,cost]
      exact Nat.add_le_add_right ok _
    have ht3 : 3 ≤ t := by omega
    by_cases hleaf : ∀ z, T.Adj r z → z=s
    · have hdeg : T.degree r=1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨s,hrs,hleaf⟩
      let A : Set U := {r}ᶜ
      let a : A := ⟨s,hrs.ne.symm⟩
      have hTA : (T.induce A).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,hT.isAcyclic.induce A⟩
      have hcard : Fintype.card A=t-1 := by
        simp only [A,Fintype.card_compl_set,Fintype.card_unique,ht]
      let d : A → Bool := fun i => c i.val
      have bound := ih (Fintype.card A) (by omega) A (T.induce A) a hTA rfl
        (by omega) d (fun i j e => part i.val j.val e)
      have flip : c r = !c s := part s r hrs.symm
      have move : count (T.induce A) a d D L l ≤
          count T r c D L l + (L (c s)).card * (l.length-1).factorial := by
        apply Lists.transfer _ _ _ _ _ _ hl hall
        · rintro b R ⟨f,fr,fc,_⟩
          exact fr ▸ fc a
        intro q hq k hk hs j hjk hj
        exact leafStep T r s hrs hleaf c flip D hD L q (hq.nodup_iff.mpr hl)
          k (by rwa [hq.length_eq]) hs j hjk hj
      have rev : fullWordCount l (mark D L (c r)) (fun _ _ => True) =
          fullWordCount l (mark D L (d a)) (fun _ _ => True) := by
        rw [flip]
        exact reverseBase L (c s) D hD l hl hall
      have cost : (∑ i : A, (L (!d i)).card * (l.length-1).factorial) +
          (L (c s)).card * (l.length-1).factorial =
          ∑ i, (L (!c i)).card * (l.length-1).factorial := by
        have h := Lists.dropWeight (fun i => (L (!c i)).card * (l.length-1).factorial) r
        rw [flip,Bool.not_not] at h
        exact h
      rw [rev,← cost]
      omega
    · push Not at hleaf
      obtain ⟨z,hrz,hzs⟩ := hleaf
      obtain ⟨A,hr,hA,hB,hA2,hB2,hAlt,hBlt,hcard,hsep⟩ :=
        tree_root_partition T hT r s z hrs hrz hzs.symm
      simp only [Nat.card_eq_fintype_card,ht] at hAlt hBlt hcard
      simp only [Nat.card_eq_fintype_card] at hA2 hB2
      let B : Set U := Aᶜ ∪ {r}
      let a : A := ⟨r,hr⟩
      let b : B := ⟨r,Or.inr rfl⟩
      let d : A → Bool := fun x => c x.val
      let e : B → Bool := fun x => c x.val
      have boundA := ih (Fintype.card A) hAlt A (T.induce A) a hA rfl hA2 d
        (fun i j h => part i.val j.val h)
      have boundB := ih (Fintype.card B) hBlt B (T.induce B) b hB rfl hB2 e
        (fun i j h => part i.val j.val h)
      have step : count (T.induce A) a d D L l + count (T.induce B) b e D L l ≤
          fullWordCount l (mark D L (c r)) (fun _ _ => True) +
          (L (c r)).card * (l.length-1).factorial + count T r c D L l := by
        unfold count
        change fullWordCount l (mark D L (c r)) _ + fullWordCount l (mark D L (c r)) _ ≤ _
        apply Lists.glueCount l hl
        · rintro x R ⟨g,gr,gc,_⟩
          exact gr ▸ gc b
        · rintro x R ⟨f,fr,fc,fa,span⟩
          exact ⟨⟨fun i => f i.val,fun i j h => Subtype.ext (f.injective h)⟩,
            fr,fun i => fc i.val,fun i j e => fa i.val j.val e,fun i => span i.val⟩
        exact glue c L T D A r hr hsep
      have cost : (∑ i : A, (L (!d i)).card * (l.length-1).factorial) +
          (∑ i : B, (L (!e i)).card * (l.length-1).factorial) =
          (∑ i, (L (!c i)).card * (l.length-1).factorial) +
          (L (!c r)).card * (l.length-1).factorial := by
        apply Lists.splitWeight (fun i => (L (!c i)).card * (l.length-1).factorial) A B r
        · ext x
          simp [B]
        · ext x
          by_cases h : x = r
          · subst x; simp [B,hr]
          by_cases j : x ∈ A <;> simp [B,h,j]
      have cancel : ((L false).card + (L true).card) * (l.length-1).factorial =
          (L (!c r)).card * (l.length-1).factorial + (L (c r)).card * (l.length-1).factorial := by
        cases c r <;> simp [Nat.add_mul,Nat.add_comm]
      have ra : d a = c r := rfl
      have rb : e b = c r := rfl
      rw [ra] at boundA
      rw [rb] at boundB
      omega

variable [Fintype U] [Fintype V]
section Lists
variable [DecidableEq U]

set_option maxHeartbeats 2000000 in
/-- Rooted inequality for two possibly overlapping lists. Each ordered
arc from X to Y is counted once, including when its reverse also exists. -/
theorem rooted (T : SimpleGraph U) (hT : T.IsTree) (two : 2 ≤ Fintype.card U)
    (r : U) (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (D : V → V → Prop) [DecidableRel D] (hD : ∀ x, ¬D x x) (X Y : Finset V)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    (∑ x ∈ X, (Y.filter (D x)).card) * (l.length-1).factorial ≤
      count T r (fun i => decide (i ∈ A)) D (fun b => if b then X else Y) l +
        ((Aᶜ.card-1)*X.card + (A.card-1)*Y.card)*(l.length-1).factorial := by
  classical
  let c : U → Bool := fun i => decide (i ∈ A)
  let L : Bool → Finset V := fun b => if b then X else Y
  have flip (x y) (e : T.Adj x y) : c y = !c x := by
    by_cases h : y ∈ A
    · have j : x ∉ A := fun a => (part x y e).mp a h
      simp [c,h,j]
    have j := (part x y e).mpr h
    simp [c,h,j]
  have h := aux D hD L l hl hall _ U T r hT rfl two c flip
  have rev : fullWordCount l (mark D L (c r)) (fun _ _ => True) =
      fullWordCount l (mark D L true) (fun _ _ => True) := by
    cases c r
    · exact reverseBase L true D hD l hl hall
    rfl
  have ini : fullWordCount l (mark D L true) (fun _ _ => True) =
      (l.length-1).factorial * (∑ x ∈ X, (Y.filter (D x)).card) := by
    rw [initial L true D hD l hl hall]
    congr 1
    apply sum_congr (show L true = X from rfl)
    intro x _
    congr 1
    ext z
    simp [L,arc]
  have cost : (∑ i, (L (!c i)).card) = A.card*Y.card + Aᶜ.card*X.card := by
    rw [← sum_add_sum_compl A]
    congr 1
    · rw [sum_congr rfl (show ∀ i ∈ A, (L (!c i)).card = Y.card from
        fun i hi => by simp [L,c,hi])]
      simp
    rw [sum_congr rfl (show ∀ i ∈ Aᶜ, (L (!c i)).card = X.card from
      fun i hi => by simp [L,c,mem_compl.mp hi])]
    simp
  rw [rev,ini,← sum_mul,cost,mul_comm (l.length-1).factorial] at h
  have le : A.card*Y.card + Aᶜ.card*X.card ≤
      ((Aᶜ.card-1)*X.card + (A.card-1)*Y.card) + (Y.card+X.card) := by
    have ha := Nat.mul_le_mul_right Y.card (show A.card ≤ A.card-1+1 by omega)
    have hb := Nat.mul_le_mul_right X.card (show Aᶜ.card ≤ Aᶜ.card-1+1 by omega)
    rw [Nat.add_mul, one_mul] at ha hb
    omega
  have le' := Nat.mul_le_mul_right (l.length-1).factorial le
  rw [Nat.add_mul _ (Y.card + X.card)] at le'
  change _ + (Y.card + X.card)*(l.length-1).factorial ≤ count T r c D L l + _ at h
  change _ ≤ count T r c D L l + _
  omega

set_option maxHeartbeats 2000000 in
/-- A missing copy with prescribed, possibly overlapping lists on the
two colors forces an upper bound on the number of admissible arcs. -/
theorem bound (T : SimpleGraph U) (hT : T.IsTree) (two : 2 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (D : V → V → Prop) [DecidableRel D] (hD : ∀ x, ¬D x x) (X Y : Finset V)
    (fail : ¬ ∃ f : U ↪ V, (∀ i ∈ A, f i ∈ X) ∧ (∀ i ∈ Aᶜ, f i ∈ Y) ∧
      ∀ x y, T.Adj x y → x ∈ A → D (f x) (f y)) :
    (∑ x ∈ X, (Y.filter (D x)).card) ≤ (Aᶜ.card-1)*X.card + (A.card-1)*Y.card := by
  classical
  let l : List V := univ.toList
  have hl : l.Nodup := nodup_toList _
  have hall (x : V) : x ∈ l := by simp [l]
  obtain ⟨r⟩ := hT.connected.nonempty
  have hb := rooted T hT two r A part D hD X Y l hl hall
  have zero : count T r (fun i => decide (i ∈ A)) D (fun b => if b then X else Y) l = 0 := by
    unfold count fullWordCount
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨q,k⟩ hp
    obtain ⟨_,_,b,z,_,_,f,_,fc,fa,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
    apply fail
    refine ⟨f,fun i hi => by simpa [hi] using fc i,
      fun i hi => by simpa [mem_compl.mp hi] using fc i,?_⟩
    intro x y e hx
    simpa [arc,hx] using fa x y e
  rw [zero,zero_add] at hb
  exact Nat.le_of_mul_le_mul_right hb (Nat.factorial_pos _)

end Lists
end LKS.Anti

namespace BurrAnti
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open Finset SimpleGraph

section Density

variable {V : Type} {p : ℕ}

private theorem greedy (G : SimpleGraph V) [DecidableRel G.Adj] (hp : 0 < p)
    (small : ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, (U.filter (G.Adj u)).card < p)
    (S : Finset V) :
    ∃ c : V → Fin p, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨u, hu, hd⟩ := small S hs
      obtain ⟨f, hf⟩ := ih _ (erase_ssubset hu)
      obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
        (show ((S.filter (G.Adj u)).image f).card < (univ : Finset (Fin p)).card by
          rw [card_univ, Fintype.card_fin]
          exact card_image_le.trans_lt hd)
      have avoid (y : V) (hy : y ∈ S) (h : G.Adj u y) : a ≠ f y :=
        fun e => ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,h⟩, e.symm⟩)
      refine ⟨fun y => if y = u then a else f y, ?_⟩
      intro x hx y hy h
      by_cases ex : x = u
      · subst x
        simpa [h.ne.symm] using avoid y hy h
      by_cases ey : y = u
      · subst y
        simpa [ex] using (avoid x hx h.symm).symm
      simpa [ex,ey] using hf x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) h
    · exact ⟨fun _ => ⟨0,hp⟩, fun x hx => (hs ⟨x,hx⟩).elim⟩

end Density

section Peeling

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

private def mass (A B : Finset V) : ℕ := ∑ x ∈ A, (B.filter (R x)).card

omit [DecidableEq V] in
private theorem transpose_mass (A B : Finset V) :
    mass R A B = ∑ y ∈ B, (A.filter (fun x => R x y)).card := by
  have cnt (S : Finset V) (p : V → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
    simp
  simp only [mass, cnt]
  rw [Finset.sum_comm]

end Peeling
private def arc {V : Type} (D : Digraph V) (x y : V) : Prop := x ≠ y ∧ D.Adj x y

open Classical in
theorem fromDensity {k : ℕ} (hk : 4 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (ht : IsOrientedTree T) (c : Fin k → Bool)
    (hs₀ : ∃ x, c x = true) (ht₀ : ∃ x, c x = false)
    (col : ∀ x y, T.Adj x y → c x = true ∧ c y = false) :
    ContainsSubdigraph D T := by
  classical
  by_contra fail
  let G := fromRel D.Adj
  let p := 2*k-3
  obtain ⟨U,hU,hmin⟩ : ∃ U : Finset V, U.Nonempty ∧
      ∀ u ∈ U, p ≤ (U.filter (G.Adj u)).card := by
    by_contra! h
    obtain ⟨c,hc'⟩ := greedy G (by unfold p; omega : 0 < p) h univ
    have low : G.chromaticNumber ≤ (p : ℕ∞) :=
      chromaticNumber_le_iff_colorable.mpr
        ⟨Coloring.mk c (fun {x y} => hc' x (mem_univ _) y (mem_univ _))⟩
    have bad : 2*k-2 ≤ p := by exact_mod_cast hc.trans low
    unfold p at bad
    omega
  have deg : p * U.card ≤ mass (arc D) U U + mass (arc D) U U := by
    conv_rhs => rhs; rw [transpose_mass]
    unfold mass
    have eq : p * U.card = ∑ _x ∈ U, p := by simp [mul_comm]
    rw [← sum_add_distrib, eq]
    apply sum_le_sum
    intro x hx
    refine (hmin x hx).trans ?_
    have sub : U.filter (G.Adj x) ⊆ U.filter (arc D x) ∪ U.filter (fun y => arc D y x) := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      obtain ⟨ne,h|h⟩ := (fromRel_adj _ _ _).mp e
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,ne,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,ne.symm,h⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have ge : mass (arc D) U U ≤ (k-2)*U.card := by
    let A := univ.filter fun x => c x = true
    have mem (x : Fin k) : x ∈ A ↔ c x = true := by simp [A]
    have part (x y : Fin k) (e : (fromRel T.Adj).Adj x y) :
        x ∈ A ↔ y ∉ A := by
      rcases ((fromRel_adj _ _ _).mp e).2 with h|h
      · obtain ⟨hx,hy⟩ := col x y h
        simp [mem, hx, hy]
      · obtain ⟨hy,hx⟩ := col y x h
        simp [mem, hx, hy]
    obtain ⟨s, hs⟩ := hs₀
    obtain ⟨t, ht'⟩ := ht₀
    have ha : 0 < A.card := card_pos.mpr ⟨s, (mem _).mpr hs⟩
    have hb : 0 < Aᶜ.card := card_pos.mpr ⟨t, mem_compl.mpr (by simp [mem, ht'])⟩
    have total : Aᶜ.card - 1 + (A.card - 1) = k - 2 := by
      have := card_add_card_compl A
      rw [Fintype.card_fin] at this
      omega
    have count := LKS.Anti.bound (fromRel T.Adj) ht.2 (by rw [Fintype.card_fin]; omega)
        A part (arc D) (fun x h => h.1 rfl) U U (by
          rintro ⟨f, _, _, h⟩
          apply fail
          refine ⟨f, f.injective, fun x y hxy => ?_⟩
          have he : (fromRel T.Adj).Adj x y := by
            refine (fromRel_adj _ _ _).mpr ⟨?_,Or.inl hxy⟩
            rintro rfl
            exact ht.1 x x hxy hxy
          exact (h x y he ((mem x).mpr (col x y hxy).1)).2)
    rw [← Nat.add_mul, total] at count
    exact count
  have eq : p = (k-2)+(k-2)+1 := by unfold p; omega
  rw [eq, Nat.add_mul, Nat.one_mul, Nat.add_mul] at deg
  have := hU.card_pos
  omega

end BurrAnti





/-
# Burr's bound for all orientations of double stars

For an arc x → y covering the edges of the tree, distinguish four kinds of leaves.
A coloring argument on the two parts of a high-minimum-degree subgraph finds an
arc with the required neighborhood sizes. Hall's theorem assigns all leaves
simultaneously. When w → x → y → z occurs, the opposite neighborhoods at the
second center give the extra point in Hall's last case, saving one color.

Prior work in this project:
* The four coloring and minimum-degree lemmas below are adapted from zxcipo753,
  opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R1, lines 32–321
  (wiki 2581838–2581841).
* The tie breaker for opposite arcs is from Air-crypto's R1.H2.R1, which treats
  double stars whose leaf arcs point the same way relative to their centers.
* Tree and containment definitions by LAPRAI. Parent reduction by bigdegenenergy.
-/

-- Reduction opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R3 of step opg-oriented-trees-in-n-chromatic-digraphs.R2.H2
-- Credit: @Falcury

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open SimpleGraph Finset
namespace TwoCentres


/-- If every nonempty subset `S ⊆ A` has a vertex with at most `d` neighbours in `S`, then `G`
admits a proper `(d + 1)`-colouring on `A`. -/
lemma coloring_on_of_degen {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A : Finset V)
    (h : ∀ S : Finset V, S ⊆ A → S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ d) :
    ∃ c : V → Fin (d + 1), ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w := by
  have key : ∀ S : Finset V, S ⊆ A →
      ∃ c : V → Fin (d + 1), ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSA
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => ⟨0, Nat.succ_pos d⟩, by simp⟩
      obtain ⟨v, hv, hdeg⟩ := h S hSA hne
      have hsub : S.erase v ⊆ A := (Finset.erase_subset v S).trans hSA
      obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hsub
      have hex : ∃ k : Fin (d + 1), k ∉ (S.filter (fun w => G.Adj v w)).image c := by
        by_contra hk
        push Not at hk
        have h1 : (Finset.univ : Finset (Fin (d + 1))) ⊆ (S.filter (fun w => G.Adj v w)).image c :=
          fun k _ => hk k
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_image_le (s := S.filter (fun w => G.Adj v w)) (f := c)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨Function.update c v k, ?_⟩
      intro u hu w hw huw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := (G.ne_of_adj huw).symm
        rw [Function.update_self, Function.update_of_ne hwv]
        intro hkc
        exact hk (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, hkc.symm⟩)
      · by_cases hwv : w = v
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv]
          intro hkc
          exact hk (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, hkc⟩)
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
  exact key A Finset.Subset.rfl

/-- If `G` admits a proper `m`-colouring on `A` and every vertex outside `A` has strictly fewer
than `m` neighbours in `G`, then `G` is `m`-colourable. -/
lemma colorable_of_coloring_on_low_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V)
    (hcA : ∃ c : V → Fin m, ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → c u ≠ c w)
    (hlow : ∀ v ∉ A, (Finset.univ.filter (fun w => G.Adj v w)).card < m) :
    G.Colorable m := by
  have key : ∀ B : Finset V, A ⊆ B →
      ∃ c : V → Fin m, ∀ u ∈ B, ∀ w ∈ B, G.Adj u w → c u ≠ c w := by
    intro B hAB
    have hstep : ∀ n : ℕ, ∀ B : Finset V, A ⊆ B → (B \ A).card = n →
        ∃ c : V → Fin m, ∀ u ∈ B, ∀ w ∈ B, G.Adj u w → c u ≠ c w := by
      intro n
      induction n with
      | zero =>
        intro B hAB hcard
        have hBA : B = A := by
          ext x
          constructor
          · intro hx
            by_contra hxA
            have hmem : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
            have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
            omega
          · exact fun hx => hAB hx
        rwa [hBA]
      | succ n ih =>
        intro B hAB hcard
        have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hne
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hAB' : A ⊆ B.erase v := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxv => hvA (hxv ▸ hx), hAB hx⟩
        have hsdiff : (B.erase v) \ A = (B \ A).erase v := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          tauto
        have hcard' : ((B.erase v) \ A).card = n := by
          rw [hsdiff, Finset.card_erase_of_mem hv]
          omega
        obtain ⟨c, hc⟩ := ih (B.erase v) hAB' hcard'
        have hdeg : (B.filter (fun w => G.Adj v w)).card < m := by
          calc (B.filter (fun w => G.Adj v w)).card
              ≤ (Finset.univ.filter (fun w => G.Adj v w)).card :=
                Finset.card_le_card (fun w hw =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩)
            _ < m := hlow v hvA
        have hex : ∃ col : Fin m, col ∉ (B.filter (fun w => G.Adj v w)).image c := by
          by_contra hcol
          push Not at hcol
          have h1 : (Finset.univ : Finset (Fin m)) ⊆ (B.filter (fun w => G.Adj v w)).image c :=
            fun col _ => hcol col
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_image_le (s := B.filter (fun w => G.Adj v w)) (f := c)
          simp only [Finset.card_univ, Fintype.card_fin] at h2
          omega
        obtain ⟨col, hcol⟩ := hex
        refine ⟨Function.update c v col, ?_⟩
        intro u hu w hw huw
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := (G.ne_of_adj huw).symm
          rw [Function.update_self, Function.update_of_ne hwv]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, huw⟩, heq.symm⟩)
        · by_cases hwv : w = v
          · subst hwv
            rw [Function.update_self, Function.update_of_ne huv]
            intro heq
            exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huw.symm⟩, heq⟩)
          · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
            exact hc u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw
    exact hstep (B \ A).card B hAB rfl
  obtain ⟨c, hc⟩ := key Finset.univ (Finset.subset_univ A)
  exact ⟨SimpleGraph.Coloring.mk c
    (fun {u w} huw => hc u (Finset.mem_univ _) w (Finset.mem_univ _) huw)⟩

/-- If every vertex in `A` has out-degree at most `d` in `D`, then `SimpleGraph.fromRel D.Adj`
admits a proper `(2 * d + 1)`-colouring on `A`. -/
lemma coloring_on_of_outdeg_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (d : ℕ) (A : Finset V)
    (hout : ∀ v ∈ A, (A.filter (fun w => v ≠ w ∧ R v w)).card ≤ d) :
    ∃ c : V → Fin (2 * d + 1),
      ∀ u ∈ A, ∀ w ∈ A, (SimpleGraph.fromRel R).Adj u w → c u ≠ c w := by
  classical
  apply coloring_on_of_degen (SimpleGraph.fromRel R) (2 * d) A
  intro S hSA hS
  by_contra hall
  push Not at hall
  have hsplit : ∀ v, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      (S.filter (fun w => v ≠ w ∧ R v w)).card + (S.filter (fun w => w ≠ v ∧ R w v)).card := by
    intro v
    calc _ ≤ ((S.filter (fun w => v ≠ w ∧ R v w)) ∪ (S.filter (fun w => w ≠ v ∧ R w v))).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.fromRel_adj] at hw
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hw with ⟨hwS, hne, hr | hr⟩
          · exact Or.inl ⟨hwS, hne, hr⟩
          · exact Or.inr ⟨hwS, Ne.symm hne, hr⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hin : ∑ v ∈ S, (S.filter (fun w => w ≠ v ∧ R w v)).card =
      ∑ w ∈ S, (S.filter (fun v => w ≠ v ∧ R w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_out : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ S.card * d := by
    have hle : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ R v w)).card ≤ d := by
      intro v hv
      calc (S.filter (fun w => v ≠ w ∧ R v w)).card
          ≤ (A.filter (fun w => v ≠ w ∧ R v w)).card :=
            Finset.card_le_card (fun w hw =>
              Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩)
        _ ≤ d := hout v (hSA hv)
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul S (fun v => (S.filter (fun w => v ≠ w ∧ R v w)).card) d hle
  have hsum_le : ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card ≤
      2 * (S.card * d) := by
    calc _ ≤ ∑ v ∈ S, ((S.filter (fun w => v ≠ w ∧ R v w)).card +
            (S.filter (fun w => w ≠ v ∧ R w v)).card) := Finset.sum_le_sum (fun v _ => hsplit v)
      _ = _ := Finset.sum_add_distrib
      _ ≤ S.card * d + S.card * d := by rw [hin]; exact add_le_add hsum_out hsum_out
      _ = 2 * (S.card * d) := by ring
  have hsum_ge : S.card * (2 * d + 1) ≤
      ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum S
        (fun v => (S.filter (fun w => (SimpleGraph.fromRel R).Adj v w)).card)
        (2 * d + 1) (fun v hv => hall v hv)
  have hpos := hS.card_pos
  nlinarith

/-- Any finite digraph `D` with chromatic number at least `m` (`1 ≤ m`) admits an induced
subdigraph `D'` on a subtype `U` with chromatic number at least `m` and minimum undirected degree
at least `m - 1`. -/
lemma exists_minDegree_subdigraph {V : Type} [Fintype V] (D : Digraph V) (m : ℕ)
    (hm : 1 ≤ m)
    (hχ : ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber) :
    ∃ (U : Finset V),
      let D' : Digraph ↥U := ⟨fun a b => D.Adj a.1 b.1⟩
      ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D'.Adj).chromaticNumber ∧
      ∀ v : ↥U, m - 1 ≤ ((SimpleGraph.fromRel D'.Adj).neighborSet v).ncard := by
  classical
  let G := SimpleGraph.fromRel D.Adj
  have ind_step : ∀ U : Finset V,
      ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1)).chromaticNumber →
      ∃ U' : Finset V, U' ⊆ U ∧
        ((m : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel (fun a b : ↥U' => D.Adj a.1 b.1)).chromaticNumber ∧
        ∀ v : ↥U', m - 1 ≤
          ((SimpleGraph.fromRel (fun a b : ↥U' => D.Adj a.1 b.1)).neighborSet v).ncard := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hχU
      let GU : SimpleGraph ↥U := SimpleGraph.fromRel (fun a b : ↥U => D.Adj a.1 b.1)
      by_cases hall : ∀ v : ↥U, m - 1 ≤ (GU.neighborSet v).ncard
      · exact ⟨U, Finset.Subset.rfl, hχU, hall⟩
      · push Not at hall
        obtain ⟨v0, hv0⟩ := hall
        let U1 := U.erase v0.1
        let GU1 : SimpleGraph ↥U1 := SimpleGraph.fromRel (fun a b : ↥U1 => D.Adj a.1 b.1)
        have hχU1 : ((m : ℕ) : ℕ∞) ≤ GU1.chromaticNumber := by
          by_contra hlt
          push Not at hlt
          have hle : GU1.chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := by
            cases hcn : GU1.chromaticNumber with
            | top => rw [hcn] at hlt; exact absurd hlt (not_lt.mpr le_top)
            | coe c =>
              rw [hcn] at hlt
              have hc : c < m := by exact_mod_cast hlt
              exact_mod_cast (show c ≤ m - 1 by omega)
          have hcol1 : GU1.Colorable (m - 1) := by
            have hle' : GU1.chromaticNumber ≤ ((m - 1 : ℕ) : ℕ∞) := hle
            exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle'
          obtain ⟨c1⟩ := hcol1
          -- Extend `c1` to `v0` using the fact that `v0` has `< m - 1` neighbours in `GU`.
          let N0 : Finset ↥U := GU.neighborFinset v0
          have hN0_card : N0.card < m - 1 := by
            rw [← Set.ncard_coe_finset, coe_neighborFinset]
            exact hv0
          let c_ext : ↥U → Fin (m - 1) := fun w =>
            if hw : w.1 = v0.1 then ⟨0, by omega⟩
            else c1 ⟨w.1, Finset.mem_erase.mpr ⟨hw, w.2⟩⟩
          have hex : ∃ col : Fin (m - 1), col ∉ N0.image c_ext := by
            by_contra hno
            push Not at hno
            have h1 : (Finset.univ : Finset (Fin (m - 1))) ⊆ N0.image c_ext := fun k _ => hno k
            have h2 := Finset.card_le_card h1
            have h3 := Finset.card_image_le (s := N0) (f := c_ext)
            simp only [Finset.card_univ, Fintype.card_fin] at h2
            omega
          obtain ⟨col, hcol⟩ := hex
          have hcolU : GU.Colorable (m - 1) := by
            refine ⟨SimpleGraph.Coloring.mk (Function.update c_ext v0 col) ?_⟩
            intro a b hab
            by_cases ha : a = v0
            · subst ha
              have hba : b ≠ a := (GU.ne_of_adj hab).symm
              rw [Function.update_self, Function.update_of_ne hba]
              intro heq
              exact hcol (Finset.mem_image.mpr ⟨b, (mem_neighborFinset GU a b).mpr hab, heq.symm⟩)
            · by_cases hb : b = v0
              · subst hb
                rw [Function.update_self, Function.update_of_ne ha]
                intro heq
                exact hcol (Finset.mem_image.mpr ⟨a, (mem_neighborFinset GU b a).mpr hab.symm, heq⟩)
              · rw [Function.update_of_ne ha, Function.update_of_ne hb]
                have ha1 : a.1 ≠ v0.1 := fun h => ha (Subtype.ext h)
                have hb1 : b.1 ≠ v0.1 := fun h => hb (Subtype.ext h)
                dsimp [c_ext]
                rw [dif_neg ha1, dif_neg hb1]
                apply c1.valid
                rcases hab with ⟨hne, hadj⟩
                refine ⟨fun h => hne (Subtype.ext (congrArg (fun z : ↥U1 => z.1) h)), hadj⟩
          have hleU := le_trans hχU hcolU.chromaticNumber_le
          have hnat : m ≤ m - 1 := by exact_mod_cast hleU
          omega
        obtain ⟨U', hU'sub, hχ', hdeg'⟩ := ih U1 (Finset.erase_ssubset v0.2) hχU1
        exact ⟨U', hU'sub.trans (Finset.erase_subset v0.1 U), hχ', hdeg'⟩
  -- Transfer `hχ` from `V` to `Finset.univ : Finset V`.
  have hχ_univ : ((m : ℕ) : ℕ∞) ≤
      (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber := by
    by_contra hlt
    push Not at hlt
    have hle : (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber ≤
        ((m - 1 : ℕ) : ℕ∞) := by
      cases hcn : (SimpleGraph.fromRel (fun a b : ↥(Finset.univ : Finset V) => D.Adj a.1 b.1)).chromaticNumber with
      | top => rw [hcn] at hlt; exact absurd hlt (not_lt.mpr le_top)
      | coe c =>
        rw [hcn] at hlt
        have hc : c < m := by exact_mod_cast hlt
        exact_mod_cast (show c ≤ m - 1 by omega)
    obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    have hcolG : (SimpleGraph.fromRel D.Adj).Colorable (m - 1) := by
      refine ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) ?_⟩
      intro a b hab
      apply c.valid
      rcases hab with ⟨hne, h⟩
      exact ⟨fun h' => hne (congrArg Subtype.val h'), h⟩
    have hnat : m ≤ m - 1 := by exact_mod_cast le_trans hχ hcolG.chromaticNumber_le
    omega
  obtain ⟨U', -, hχ', hdeg'⟩ := ind_step Finset.univ hχ_univ
  exact ⟨U', hχ', hdeg'⟩

/-- In a part where the incoming degrees are large, either a suitable arc
exists or few colours suffice. The second centre needs q-a outgoing leaves. -/
lemma part {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (asym : ∀ x y, R x y → ¬ R y x)
    (A : Finset V) (q a : ℕ) (aq : a ≤ q)
    (avoid : ∀ x ∈ A, ∀ y ∈ A, R x y →
      a+1 ≤ (univ.filter (R x)).card → (a < q → q ≤ (univ.filter (R y)).card) → False) :
    ∃ c : V → ℕ, (∀ x ∈ A, c x < 2*q + if a < q then 0 else 1) ∧
      ∀ x ∈ A, ∀ y ∈ A, R x y → c x ≠ c y := by
  classical
  by_cases lt : a < q
  · let B := A.filter (fun x => (univ.filter (R x)).card < q)
    have low : ∀ x ∈ B, (B.filter (fun y => x ≠ y ∧ R x y)).card ≤ q - 1 := by
      intro x hx
      have z := (mem_filter.mp hx).2
      have e : B.filter (fun y => x ≠ y ∧ R x y) ⊆ univ.filter (R x) := by
        intro y h
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
      exact (card_le_card e).trans (by omega)
    obtain ⟨c,hc⟩ := coloring_on_of_outdeg_le R _ _ low
    refine ⟨fun x => if x ∈ B then (c x).val else 2*q-1,?_,?_⟩
    · intro x _
      have := (c x).isLt
      simp only [if_pos lt]
      split <;> omega
    intro x hx y hy r
    have xi := (c x).isLt
    have yi := (c y).isLt
    by_cases bx : x ∈ B <;> by_cases by' : y ∈ B
    · simp only [if_pos bx,if_pos by']
      exact fun he => hc x bx y by' ⟨by rintro rfl; exact asym x x r r,Or.inl r⟩ (Fin.ext he)
    · simp only [if_pos bx,if_neg by']
      omega
    · simp only [if_neg bx,if_pos by']
      omega
    · have h1 : q ≤ (univ.filter (R x)).card := le_of_not_gt (fun z => bx (mem_filter.mpr ⟨hx,z⟩))
      have h2 : q ≤ (univ.filter (R y)).card := le_of_not_gt (fun z => by' (mem_filter.mpr ⟨hy,z⟩))
      exact (avoid x hx y hy r (by omega) (fun _ => h2)).elim
  have low : ∀ x ∈ A, (A.filter (fun y => x ≠ y ∧ R x y)).card ≤ q := by
    intro x hx
    by_contra! h
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (A.filter (fun y => x ≠ y ∧ R x y)).card)
    have e : A.filter (fun y => x ≠ y ∧ R x y) ⊆ univ.filter (R x) := by
      intro y h'
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h').2.2⟩
    have := card_le_card e
    exact avoid x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2.2 (by omega) (fun t => (lt t).elim)
  obtain ⟨c,hc⟩ := coloring_on_of_outdeg_le R _ _ low
  refine ⟨fun x => (c x).val,fun x _ => by simpa [lt] using (c x).isLt,?_⟩
  intro x hx y hy r e
  exact hc x hx y hy ⟨by rintro rfl; exact asym x x r r,Or.inl r⟩ (Fin.ext e)


lemma closed_empty {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (H : Finset V) (r : ℕ)
    (out : ∀ x ∈ H, r+1 ≤ (univ.filter (R x)).card)
    (closed : ∀ x ∈ H, ∀ y, R x y → y ∈ H)
    (bounded : ∀ x ∈ H, ∀ y ∈ H, R x y → (univ.filter fun z => R z y).card ≤ r) :
    H = ∅ := by
  by_contra e
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have nout : ∀ x ∈ H, r+1 ≤ (H.filter (R x)).card := by
    intro x hx
    apply (out x hx).trans
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨closed x hx y (mem_filter.mp hy).2, (mem_filter.mp hy).2⟩
  have nin : ∀ y ∈ H, (H.filter fun x => R x y).card ≤ r := by
    intro y hy
    by_cases h : (H.filter fun x => R x y).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hxx,rxy⟩ := mem_filter.mp hx
      exact (card_le_card (filter_subset_filter _ (subset_univ H))).trans (bounded x hxx y hy rxy)
    simp [not_nonempty_iff_eq_empty.mp h]
  have low : H.card * (r+1) ≤ ∑ x ∈ H, (H.filter (R x)).card := by
    simpa using card_nsmul_le_sum H (fun x => (H.filter (R x)).card) (r+1) nout
  have hi : ∑ y ∈ H, (H.filter fun x => R x y).card ≤ H.card*r := by
    simpa using sum_le_card_nsmul H (fun y => (H.filter fun x => R x y).card) r nin
  have counts : ∑ x ∈ H, (H.filter (R x)).card = ∑ y ∈ H, (H.filter fun x => R x y).card := by
    simp only [card_filter]
    exact sum_comm
  rw [counts] at low
  nlinarith


set_option maxHeartbeats 1500000 in
lemma arc {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (asym : ∀ x y, R x y → ¬ R y x)
    (s q r a d : ℕ) (sq : q+r = s) (aq : a ≤ q) (dr : d ≤ r)
    (j : ℕ) (save1 : j = 0 ∨ (j = 1 ∧ a < q ∧ d < r))
    (chi : ((2*s+2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber)
    (deg : ∀ x, 2*s+1-j ≤ ((fromRel R).neighborSet x).ncard) :
    let O (x : V) := (univ.filter (R x)).card
    let I (x : V) := (univ.filter fun z => R z x).card
    ∃ x y, R x y ∧
      ((s+1 ≤ I x + j ∧ s+1 ≤ I y + j ∧ a+1 ≤ O x ∧ (a < q → q ≤ O y)) ∨
       (s+1 ≤ O x ∧ s+1 ≤ O y ∧ d+1 ≤ I y ∧ (d < r → r ≤ I x)) ∨
       (a = q ∧ d = r ∧ s+1 ≤ O x ∧ s+1 ≤ I y)) := by
  classical
  intro O I
  by_contra no
  let H := univ.filter (fun x => s+1 ≤ O x)
  let L := univ.filter (fun x => x ∉ H)
  have lh : ∀ x, x ∈ L ↔ x ∉ H := by simp [L]
  have high : ∀ x ∈ H, s+1 ≤ O x := fun _ h => (mem_filter.mp h).2
  have low : ∀ x ∈ L, s+1 ≤ I x + j := by
    intro x hx
    have z : ¬s+1 ≤ O x := fun h => (lh x).mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h : ((fromRel R).neighborSet x).ncard ≤ O x + I x := by
      let S := univ.filter (R x) ∪ univ.filter (fun z => R z x)
      have e : (fromRel R).neighborSet x ⊆ (S : Set V) := by
        intro y hy
        have hxy : (fromRel R).Adj x y := hy
        simpa [S] using hxy.2
      exact (Set.ncard_le_ncard e).trans (by rw [Set.ncard_coe_finset]; exact card_union_le _ _)
    have := deg x
    omega
  have badL : ∀ x ∈ L, ∀ y ∈ L, R x y → a+1 ≤ O x → (a < q → q ≤ O y) → False :=
    fun x hx y hy e p t => no ⟨x,y,e,Or.inl ⟨low x hx,low y hy,p,t⟩⟩
  have badH : ∀ y ∈ H, ∀ x ∈ H, R x y → d+1 ≤ I y → (d < r → r ≤ I x) → False :=
    fun y hy x hx e p t => no ⟨x,y,e,Or.inr (Or.inl ⟨high x hx,high y hy,p,t⟩)⟩
  have save : a < q ∨ d < r ∨ H = ∅ := by
    by_cases h : a < q
    · exact Or.inl h
    by_cases dj : d < r
    · exact Or.inr (Or.inl dj)
    right; right
    apply closed_empty R H r
    · intro x hx
      exact le_trans (by omega) (high x hx)
    · intro x hx y e
      by_contra hy
      exact no ⟨x,y,e,Or.inr (Or.inr ⟨by omega,by omega,high x hx,by have := low y ((lh y).mpr hy); omega⟩)⟩
    · intro x hx y hy e
      by_contra! p
      exact badH y hy x hx e (le_trans (Nat.succ_le_succ dr) p) (fun v => (dj v).elim)
  obtain ⟨f,fb,fc⟩ := part R asym L q a aq badL
  obtain ⟨g,gb,gc⟩ := part (fun x y => R y x) (fun x y => asym y x) H r d dr badH
  let t := 2*q + if a < q then 0 else 1
  let c (x : V) := if x ∈ H then t + g x else f x
  have lt : ∀ x, c x < 2*s+1-j := by
    intro x
    unfold c t
    split
    · rename_i hx
      have z := gb x hx
      have ne : H ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,hx⟩
      have either : a < q ∨ d < r := save.imp_right (fun w => w.resolve_right ne)
      split_ifs at * <;> omega
    · rename_i hx
      have := fb x ((lh _).mpr hx)
      split_ifs at * <;> omega
  have valid : ∀ x y, R x y → c x ≠ c y := by
    intro x y e
    unfold c
    split <;> split
    · rename_i hx hy
      exact fun he => gc y hy x hx e (Nat.add_left_cancel he.symm)
    · rename_i hx hy
      have : f y < t := fb y ((lh _).mpr hy)
      omega
    · rename_i hx hy
      have : f x < t := fb x ((lh _).mpr hx)
      omega
    · rename_i hx hy
      exact fc x ((lh _).mpr hx) y ((lh _).mpr hy) e
  have color : (fromRel R).Colorable (2*s+1-j) := by
    refine ⟨Coloring.mk (fun v => ⟨c v,lt v⟩) ?_⟩
    intro x y h e
    rcases h.2 with z|z
    · exact valid x y z (congrArg Fin.val e)
    · exact valid y x z (congrArg Fin.val e.symm)
  have impossible : 2*s+2-j ≤ 2*s+1-j := by exact_mod_cast chi.trans color.chromaticNumber_le
  omega


lemma tier {L V : Type} [DecidableEq V] (F : L → Finset V)
    (O A S : Finset L) (_ao : A ⊆ O) (so : S ⊆ O) (ne : S.Nonempty)
    (first : ∀ i ∈ A, A.card ≤ (F i).card)
    (second : ∀ i ∈ O, i ∉ A → O.card ≤ (F i).card) :
    S.card ≤ (S.biUnion F).card := by
  classical
  have sub (i : L) (hi : i ∈ S) : (F i).card ≤ (S.biUnion F).card :=
    card_le_card (fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)
  by_cases sa : S ⊆ A
  · obtain ⟨i,hi⟩ := ne
    exact (card_le_card sa).trans ((first i (sa hi)).trans (sub i hi))
  obtain ⟨i,hi,na⟩ := not_subset.mp sa
  exact (card_le_card so).trans ((second i (so hi) na).trans (sub i hi))

lemma large {L V : Type} [Fintype L] [DecidableEq V] (F : L → Finset V)
    {S : Finset L} {i : L} (hi : i ∈ S) (h : Fintype.card L ≤ (F i).card) :
    S.card ≤ (S.biUnion F).card :=
  (card_le_univ _).trans (h.trans (card_le_card fun _ h' => mem_biUnion.mpr ⟨i,hi,h'⟩))

lemma remove {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P]
    (x y : V) (h : ¬ P x) :
    (univ.filter P).card ≤ ((univ.filter P).erase x |>.erase y).card + 1 := by
  rw [erase_eq_of_notMem (show x ∉ univ.filter P by simp [h])]
  by_cases e : y ∈ univ.filter P
  · rw [card_erase_add_one e]
  rw [erase_eq_of_notMem e]
  omega


set_option maxHeartbeats 1400000 in
lemma matching {L V : Type} [Fintype L] [Fintype V] [DecidableEq L] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (asym : ∀ x y, R x y → ¬ R y x)
    (O I A D : Finset L) (ao : A ⊆ O) (di : D ⊆ I) (parts : ∀ i, i ∈ I ↔ i ∉ O)
    (j : ℕ) (save1 : j = 0 ∨ (j = 1 ∧ A.card < O.card ∧ D.card < I.card))
    (chi : ((2*Fintype.card L+2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber)
    (deg : ∀ x, 2*Fintype.card L+1-j ≤ ((fromRel R).neighborSet x).ncard) :
    ∃ (x y : V) (f : L → V), R x y ∧ Function.Injective f ∧
      ∀ i, f i ≠ x ∧ f i ≠ y ∧ (i ∈ A → R x (f i)) ∧ (i ∈ O → i ∉ A → R y (f i)) ∧
        (i ∈ D → R (f i) y) ∧ (i ∈ I → i ∉ D → R (f i) x) := by
  classical
  have split : O.card + I.card = Fintype.card L := by
    have e : I = Oᶜ := by ext i; simp [parts]
    rw [e,add_comm,card_compl_add_card]
  obtain ⟨x,y,r,cap⟩ := arc R asym _ _ _ _ _ split (card_le_card ao) (card_le_card di) j save1 chi deg
  dsimp only at cap
  let X := ((univ.filter (R x)).erase x).erase y
  let Y := ((univ.filter (R y)).erase y).erase x
  let U := ((univ.filter (fun z => R z x)).erase x).erase y
  let W := ((univ.filter (fun z => R z y)).erase y).erase x
  let F (i : L) := if i ∈ O then (if i ∈ A then X else Y) else (if i ∈ D then W else U)
  have nx : ¬R x x := fun e => asym x x e e
  have ny : ¬R y y := fun e => asym y y e e
  have yx := asym x y r
  have hx : (univ.filter (R x)).card ≤ X.card+1 := remove _ _ _ nx
  have hy : (univ.filter (R y)).card = Y.card := by simp [Y,ny,yx]
  have hu : (univ.filter (fun z => R z x)).card = U.card := by simp [U,nx,yx]
  have hw : (univ.filter (fun z => R z y)).card ≤ W.card+1 := remove _ _ _ ny
  have hall : ∀ S : Finset L, S.card ≤ (S.biUnion F).card := by
    intro S
    rcases S.eq_empty_or_nonempty with h|ne
    · simp [h]
    rcases cap with ⟨u,w,a,c⟩ | ⟨z,t,d,b⟩ | ⟨e,g,z,w⟩
    · by_cases so : S ⊆ O
      · apply tier F O A S ao so ne
        · intro i hi
          simp only [F,if_pos (ao hi),if_pos hi]
          omega
        · intro i hi no
          have lt := card_lt_card (show A ⊂ O from ⟨ao,fun h => no (h hi)⟩)
          have := c lt
          simp only [F,if_pos hi,if_neg no]
          omega
      obtain ⟨i,hi,ho⟩ := not_subset.mp so
      by_cases nd : i ∈ D
      · have fe : F i = W := by simp [F,ho,nd]
        have sub : W ⊆ S.biUnion F := by
          intro v hv
          exact mem_biUnion.mpr ⟨i,hi,by rwa [fe]⟩
        have le := card_le_card sub
        have un := card_le_univ S
        by_cases small : S.card ≤ W.card
        · exact small.trans le
        have full : S = univ := eq_univ_of_card S (by omega)
        have lt : A.card < O.card := by omega
        have ns : ¬O ⊆ A := fun bad => (not_le_of_gt lt) (card_le_card bad)
        obtain ⟨l,hl,nl⟩ := not_subset.mp ns
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by have := c lt; omega)
        have inc : v ∈ S.biUnion F := mem_biUnion.mpr
          ⟨l,by simp [full],by simpa [F,hl,nl] using hv⟩
        have exc : v ∉ W := by
          intro he
          exact asym y v (mem_filter.mp (mem_erase.mp (mem_erase.mp hv).2).2).2
            (mem_filter.mp (mem_erase.mp (mem_erase.mp he).2).2).2
        have bigger := card_lt_card (show W ⊂ S.biUnion F from ⟨sub,fun t => exc (t inc)⟩)
        omega
      apply large F hi
      simp only [F,if_neg ho,if_neg nd]
      omega
    · by_cases si : S ⊆ I
      · apply tier F I D S di si ne
        · intro i hi
          simp only [F,if_neg ((parts i).mp (di hi)),if_pos hi]
          omega
        · intro i hi no
          have lt := card_lt_card (show D ⊂ I from ⟨di,fun h => no (h hi)⟩)
          have := b lt
          simp only [F,if_neg ((parts i).mp hi),if_neg no]
          omega
      obtain ⟨i,hi,ii⟩ := not_subset.mp si
      have ho : i ∈ O := by by_contra h; exact ii ((parts _).mpr h)
      apply large F hi
      simp only [F,if_pos ho]
      split <;> omega
    · have eq1 : A = O := eq_of_subset_of_card_le ao e.ge
      have eq2 : D = I := eq_of_subset_of_card_le di g.ge
      obtain ⟨i,hi⟩ := ne
      apply large F hi
      by_cases ho : i ∈ O
      · simp only [F,eq1,if_pos ho]
        omega
      · simp only [F,eq2,if_neg ho,if_pos ((parts _).mpr ho)]
        omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  refine ⟨x,y,f,r,inj,?_⟩
  intro i
  have h := hf i
  have ia : i ∈ A → i ∈ O := fun p => ao p
  have id : i ∈ D → i ∈ I := fun p => di p
  have ip := parts i
  unfold F at h
  split_ifs at h <;> simp only [X,Y,U,W,mem_erase,mem_filter,mem_univ,true_and] at h <;> tauto


set_option maxHeartbeats 1300000 in
lemma core {k : ℕ} (_hk : 2 ≤ k) {V : Type} [Fintype V] (R : V → V → Prop)
    (asym : ∀ x y, R x y → ¬ R y x)
    (j : ℕ) (chi : ((2*k-2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber)
    (deg : ∀ x, 2*k-2-j-1 ≤ ((fromRel R).neighborSet x).ncard)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (x y : Fin k) (xy : T.Adj x y)
    (save1 : j = 0 ∨ (j = 1 ∧ ∃ w z, T.Adj w x ∧ T.Adj y z))
    (cov : ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) :
    ∃ g : Fin k → V, Function.Injective g ∧ ∀ a b, T.Adj a b → R (g a) (g b) := by
  classical
  have ne : x ≠ y := by rintro rfl; exact tree.1 x x xy xy
  let L : Finset (Fin k) := (univ.erase x).erase y
  have size : Fintype.card ↥L + 2 = k := by
    have e := card_erase_add_one (show y ∈ (univ : Finset (Fin k)).erase x by simp [ne.symm])
    have e' := card_erase_add_one (mem_univ x)
    simp only [card_univ,Fintype.card_fin] at e'
    rw [Fintype.card_coe]
    unfold L
    omega
  have leaf : ∀ i : ↥L, i.val ≠ x ∧ i.val ≠ y := by
    intro i
    exact ⟨(mem_erase.mp (mem_erase.mp i.property).2).1,(mem_erase.mp i.property).1⟩
  have exclusive (i : ↥L) : ¬((T.Adj x i ∨ T.Adj i x) ∧ (T.Adj y i ∨ T.Adj i y)) := by
    rintro ⟨p,q⟩
    exact tree.2.isAcyclic.cliqueFree (show 3 ≤ 3 by decide) {x,y,i.val}
      (is3Clique_triple_iff.mpr ⟨⟨ne,Or.inl xy⟩,⟨(leaf i).1.symm,p⟩,⟨(leaf i).2.symm,q⟩⟩)
  let O := univ.filter (fun i : ↥L => T.Adj x i ∨ T.Adj y i)
  let I := Oᶜ
  let A := univ.filter (fun i : ↥L => T.Adj x i)
  let D := univ.filter (fun i : ↥L => T.Adj i y)
  have ao : A ⊆ O := by intro i h; simp [A] at h; simp [O,h]
  have di : D ⊆ I := by
    intro i h
    simp [D] at h
    have ex := exclusive i
    have rev := tree.1 _ _ h
    simp [I,O]
    tauto
  have bonus : j = 0 ∨ (j = 1 ∧ A.card < O.card ∧ D.card < I.card) := by
    rcases save1 with z | ⟨h,w,z,wx,yz⟩
    · exact Or.inl z
    have wy : w ≠ y := by rintro rfl; exact tree.1 _ _ xy wx
    have ww : w ≠ x := by rintro rfl; exact tree.1 _ _ wx wx
    have zx : z ≠ x := by rintro rfl; exact tree.1 _ _ xy yz
    have zz : z ≠ y := by rintro rfl; exact tree.1 _ _ yz yz
    let i : ↥L := ⟨z,by simp [L,zx,zz]⟩
    let l : ↥L := ⟨w,by simp [L,ww,wy]⟩
    have n1 := exclusive i
    have n2 := exclusive l
    change ¬ ((T.Adj x z ∨ T.Adj z x) ∧ (T.Adj y z ∨ T.Adj z y)) at n1
    change ¬ ((T.Adj x w ∨ T.Adj w x) ∧ (T.Adj y w ∨ T.Adj w y)) at n2
    have io : i ∈ O := by simp [O,i,yz]
    have ia : i ∉ A := by simp [A,i]; tauto
    have li : l ∈ I := by
      have := tree.1 _ _ wx
      simp [I,O,l]
      tauto
    have ld : l ∉ D := by simp [D,l]; tauto
    exact Or.inr ⟨h,card_lt_card ⟨ao,fun h => ia (h io)⟩,card_lt_card ⟨di,fun h => ld (h li)⟩⟩
  have ch : ((2*Fintype.card ↥L+2-j : ℕ) : ℕ∞) ≤ (fromRel R).chromaticNumber := by
    rw [show 2*Fintype.card ↥L+2-j = 2*k-2-j by omega]
    exact chi
  have de : ∀ v, 2*Fintype.card ↥L+1-j ≤ ((fromRel R).neighborSet v).ncard := by
    rw [show 2*Fintype.card ↥L+1-j = 2*k-2-j-1 by omega]
    exact deg
  obtain ⟨u,v,f,e,inj,spec⟩ := matching R asym O I A D ao di (by simp [I]) j bonus ch de
  have uv : u ≠ v := by rintro rfl; exact asym u u e e
  have along (i : ↥L) : f i ≠ u ∧ f i ≠ v ∧ (T.Adj x i → R u (f i)) ∧
      (T.Adj y i → R v (f i)) ∧ (T.Adj i y → R (f i) v) ∧ (T.Adj i x → R (f i) u) := by
    have s := spec i
    simp only [I,O,A,D,mem_compl,mem_filter,mem_univ,true_and] at s
    have ex := exclusive i
    have rev := tree.1 i x
    tauto
  have inL (z : Fin k) (h : z ≠ x) (t : z ≠ y) : z ∈ L := by simp [L,h,t]
  let g (z : Fin k) := if h : z = x then u else if t : z = y then v else f ⟨z,inL z h t⟩
  have gx : g x = u := by simp [g]
  have gy : g y = v := by simp [g,ne.symm]
  have gl (i : ↥L) : g i = f i := by simp [g,(leaf i).1,(leaf i).2]
  have cases' (z : Fin k) : z = x ∨ z = y ∨ ∃ i : ↥L, z = i.val := by
    by_cases h : z = x
    · exact Or.inl h
    by_cases t : z = y
    · exact Or.inr (Or.inl t)
    exact Or.inr (Or.inr ⟨⟨z,inL z h t⟩,rfl⟩)
  refine ⟨g,?_,?_⟩
  · intro a b eq
    rcases cases' a with rfl|rfl|⟨i,rfl⟩ <;> rcases cases' b with rfl|rfl|⟨j,rfl⟩ <;>
      simp only [gx,gy,gl] at eq
    · rfl
    · exact (uv eq).elim
    · exact ((along j).1 eq.symm).elim
    · exact (uv eq.symm).elim
    · rfl
    · exact ((along j).2.1 eq.symm).elim
    · exact ((along i).1 eq).elim
    · exact ((along i).2.1 eq).elim
    exact congrArg Subtype.val (inj eq)
  intro a b h
  rcases cases' a with rfl|rfl|⟨i,rfl⟩ <;> rcases cases' b with rfl|rfl|⟨j,rfl⟩ <;>
    simp only [gx,gy,gl]
  · exact (tree.1 _ _ h h).elim
  · exact e
  · exact (along j).2.2.1 h
  · exact (tree.1 _ _ xy h).elim
  · exact (tree.1 _ _ h h).elim
  · exact (along j).2.2.2.1 h
  · exact (along i).2.2.2.2.2 h
  · exact (along i).2.2.2.2.1 h
  have := cov _ _ h
  have hi := leaf i
  have hj := leaf j
  tauto


/-- Every orientation of a double star embeds at Burr's proposed bound. -/
theorem doubleStarSharp {k : ℕ} (hk : 2 ≤ k) {W : Type} [Fintype W]
    (D : Digraph W) (j : ℕ) (chi : ((2*k-2-j : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (x y : Fin k) (xy : T.Adj x y)
    (save1 : j = 0 ∨ (j = 1 ∧ ∃ w z, T.Adj w x ∧ T.Adj y z))
    (cov : ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) :
    ContainsSubdigraph D T := by
  classical
  obtain ⟨S,hs⟩ := exists_minDegree_subdigraph D (2*k-2-j) (by omega) chi
  let V := ↥S
  let A (x y : V) := D.Adj x.val y.val
  have hc : ((2*k-2-j : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := hs.1
  have hd : ∀ v, 2*k-2-j-1 ≤ ((fromRel A).neighborSet v).ncard := hs.2
  let i := Fintype.equivFin V
  let A' (u v : V) := A u v ∧ u ≠ v ∧ (A v u → i u < i v)
  have oriented : ∀ u v, A' u v → ¬ A' v u := by
    intro u v hu hv
    exact (not_lt_of_ge (hu.2.2 hv.1).le) (hv.2.2 hu.1)
  have he : SimpleGraph.fromRel A' = SimpleGraph.fromRel A := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, A']
    constructor
    · rintro ⟨hne,h | h⟩
      · exact ⟨hne,Or.inl h.1⟩
      · exact ⟨hne,Or.inr h.1⟩
    · rintro ⟨hne,h⟩
      by_cases huv : A u v
      · by_cases hvu : A v u
        · rcases lt_or_gt_of_ne (fun he => hne (i.injective he)) with hlt | hgt
          · exact ⟨hne,Or.inl ⟨huv,hne,fun _ => hlt⟩⟩
          · exact ⟨hne,Or.inr ⟨hvu,hne.symm,fun _ => hgt⟩⟩
        · exact ⟨hne,Or.inl ⟨huv,hne,fun h => False.elim (hvu h)⟩⟩
      · exact ⟨hne,Or.inr ⟨h.resolve_left huv,hne.symm,fun h => False.elim (huv h)⟩⟩

  obtain ⟨f,inj,hf⟩ := core hk A' oriented j (he.symm ▸ hc) (by rw [he]; exact hd) T tree x y xy save1 cov
  exact ⟨fun z => (f z).val,fun _ _ h => inj (Subtype.ext h),fun a b e => (hf a b e).1⟩


lemma continuation {V : Type} {G : SimpleGraph V} (con : G.Connected)
    (x y : V) (miss : ∃ a b, G.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y) :
    ∃ a b, G.Adj a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ (G.Adj x a ∨ G.Adj y a) := by
  obtain ⟨a,b,e,ax,ay,bx,by'⟩ := miss
  by_contra no
  let P (v : V) := v = x ∨ v = y ∨ G.Adj x v ∨ G.Adj y v
  have step (u v : V) (pu : P u) (uv : G.Adj u v) : P v := by
    rcases pu with rfl|rfl|p
    · exact Or.inr (Or.inr (Or.inl uv))
    · exact Or.inr (Or.inr (Or.inr uv))
    by_contra h
    unfold P at h
    push Not at h
    rcases h with ⟨vx,vy,nx,ny⟩
    exact no ⟨u,v,uv,by rintro rfl; exact nx uv,by rintro rfl; exact ny uv,vx,vy,p⟩
  have move {u v : V} (w : G.Walk u v) : P u → P v := by
    induction w with
    | nil => exact id
    | cons h t ih => exact fun p => ih (step _ _ p h)
  obtain ⟨w⟩ := con x a
  exact no ⟨a,b,e,ax,ay,bx,by',((move w (Or.inl rfl)).resolve_left ax).resolve_left ay⟩

lemma four {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) :
    ∃ u v, ∃ w : G.Walk u v, w.IsPath ∧ w.length = 4 := by
  let p := Walk.cons ab (Walk.cons bc (Walk.cons cd (Walk.cons de Walk.nil)))
  refine ⟨a,e,p,?_,rfl⟩
  rw [tree.isAcyclic.isPath_iff_isChain]
  simp [p,List.isChain_cons_cons,ab.ne,bc.ne,cd.ne,ac,bd,ce]

lemma extend {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    (miss : ∀ u v, G.Adj u v → ∃ a b, G.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) :
    ∃ u v, ∃ w : G.Walk u v, w.IsPath ∧ w.length = 4 := by
  obtain ⟨p,q,pq,pb,pc,qb,qc,h|h⟩ := continuation tree.connected b c (miss b c bc)
  · exact four tree cd.symm bc.symm h pq bd.symm pc.symm qb.symm
  exact four tree ab bc h pq ac pb.symm qc.symm

lemma alternative {k : ℕ} (hk : 2 ≤ k) (T : Digraph (Fin k)) (tree : IsOrientedTree T) :
    (∃ x y, T.Adj x y ∧ ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) ∨
    (∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) := by
  let G := fromRel T.Adj
  by_cases h : ∃ x y, T.Adj x y ∧ ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y
  · exact Or.inl h
  right
  have miss : ∀ u v, G.Adj u v → ∃ a b, G.Adj a b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
    intro u v uv
    by_contra n
    push Not at n
    have e (a b) (ab : T.Adj a b) : G.Adj a b :=
      ⟨by rintro rfl; exact tree.1 _ _ ab ab,Or.inl ab⟩
    rcases uv.2 with z|z
    · exact h ⟨u,v,z,fun a b ab => by have := n a b (e a b ab); tauto⟩
    exact h ⟨v,u,z,fun a b ab => by have := n a b (e a b ab); tauto⟩
  have : Nontrivial (Fin k) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  let x : Fin k := ⟨0,by omega⟩
  obtain ⟨y,xy⟩ := tree.2.connected.preconnected.exists_adj_of_nontrivial x
  obtain ⟨a,b,e,ax,ay,bx,by',z|z⟩ := continuation tree.2.connected x y (miss x y xy)
  · exact extend tree.2 miss xy.symm z e ay.symm bx.symm
  exact extend tree.2 miss xy z e ax.symm by'.symm


/-- If the centre edge is the middle of a directed three-edge path, one colour can be saved. -/
theorem through {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (chi : ((2*k-3 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (w x y z : Fin k) (wx : T.Adj w x) (xy : T.Adj x y) (yz : T.Adj y z)
    (cov : ∀ a b, T.Adj a b → a = x ∨ a = y ∨ b = x ∨ b = y) :
    ContainsSubdigraph D T :=
  doubleStarSharp hk D 1 (by rwa [show 2*k-2-1 = 2*k-3 by omega]) T tree x y xy
    (Or.inr ⟨rfl,w,z,wx,yz⟩) cov

/-- Burr's conclusion for underlying trees of diameter at most three. -/
theorem short {k : ℕ} (hk : 2 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T)
    (no : ¬∃ u v, ∃ w : (fromRel T.Adj).Walk u v, w.IsPath ∧ w.length = 4) :
    ContainsSubdigraph D T := by
  obtain ⟨x,y,e,h⟩ := (alternative hk T tree).resolve_right no
  exact doubleStarSharp hk D 0 chi T tree x y e (Or.inl rfl) h

theorem order_four {V : Type} [Fintype V] (D : Digraph V)
    (chi : ((6 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin 4)) (tree : IsOrientedTree T) :
    ContainsSubdigraph D T := by
  apply short (by decide : 2 ≤ 4) D chi T tree
  rintro ⟨u,v,w,p,h⟩
  have := p.length_lt
  simp [h] at this

end TwoCentres
end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3


namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
def Paint (A : V → V → Prop) (B : Finset V) (p : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ B, f x < p) ∧ ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y

theorem splitColors {a b : ℕ} (h : Paint A C a) (j : Paint A (S \ C) b) :
    Paint A S (a+b) := by
  obtain ⟨f,u,p⟩ := h
  obtain ⟨g,v,q⟩ := j
  refine ⟨fun x => if x ∈ C then f x else a+g x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    next h => exact (u x h).trans_le (Nat.le_add_right _ _)
    next h => exact Nat.add_lt_add_left (v x (mem_sdiff.mpr ⟨hx,h⟩)) _
  intro x hx y hy e
  dsimp only
  split_ifs with i l l
  · exact p _ i _ l e
  · have := u _ i
    omega
  · have := u _ l
    omega
  · exact fun z => q _ (mem_sdiff.mpr ⟨hx,i⟩) _ (mem_sdiff.mpr ⟨hy,l⟩) e
      (Nat.add_left_cancel z)

theorem addColor {v : V} {f : V → ℕ} {a t : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x)
    (small : ∀ x ∈ C, f x < t)
    (good : ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y)
    (ha : a < t)
    (miss : ∀ y ∈ C, A v y ∨ A y v → f y ≠ a) :
    Paint A (insert v C) t := by
  refine ⟨fun x => if x = v then a else f x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact ha
    next ne => exact small _ ((mem_insert.mp hx).resolve_left ne)
  intro x hx y hy e
  dsimp only
  split_ifs with i j j
  · subst x y
    exact (ori _ _ e e).elim
  · subst x
    exact (miss _ ((mem_insert.mp hy).resolve_left j) (.inl e)).symm
  · subst y
    exact miss _ ((mem_insert.mp hx).resolve_left i) (.inr e)
  exact good _ ((mem_insert.mp hx).resolve_left i) _ ((mem_insert.mp hy).resolve_left j) e

theorem palette {v : V} {P : V → Prop} [DecidablePred P] {n : ℕ}
    (ori : ∀ x y, A x y → ¬ A y x) (col : Paint A C n)
    (blocked : ¬ Paint A (insert v C) n)
    (cover : ∀ y ∈ C, A v y ∨ A y v → P y) :
    n ≤ (C.filter P).card := by
  obtain ⟨f,b,d⟩ := col
  have h : range n ⊆ (C.filter P).image f := by
    intro a ha
    by_contra h
    exact blocked (addColor ori b d (mem_range.mp ha) fun y hy e eq =>
      h (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,cover y hy e⟩,eq⟩))
  simpa only [card_range] using (card_le_card h).trans card_image_le

def Asym (A : V → V → Prop) := ∀ x y, A x y → ¬ A y x

theorem Asym.ne (o : Asym A) {x y : V} (e : A x y) : x ≠ y := by
  rintro rfl
  exact o _ _ e e

theorem Paint.mono {a b : ℕ} (h : Paint A S a) (sub : C ⊆ S) (le : a ≤ b) :
    Paint A C b := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,fun x hx => (d x (sub hx)).trans_le le,fun x hx y hy => c x (sub hx) y (sub hy)⟩

theorem Paint.rev {a : ℕ} (h : Paint A S a) : Paint (flip A) S a := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,d,fun x hx y hy e => (c y hy x hx e).symm⟩

theorem clear {n : ℕ} : Paint A ∅ n := by
  exact ⟨fun _ => 0, by simp, by simp⟩

def Thin (A : V → V → Prop) (t : ℕ) (B : Finset V) :=
  ∀ U ⊆ B, U.Nonempty → ∃ x ∈ U, (U.filter (A x)).card < t

/-- Strict out-degeneracy alone would not suffice. We also bound the total outdegree. -/
theorem thinColors {t : ℕ} (o : Asym A) (thin : Thin A t K)
    (low : ∀ x ∈ K, (K.filter (A x)).card ≤ t) : Paint A K (2*t) := by
  by_cases ne : K.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp ne]; exact clear
  obtain ⟨_,_,dd⟩ := thin K Subset.rfl ne
  have pos : 0 < t := Nat.zero_lt_of_lt dd
  obtain ⟨c,hc⟩ := TwoCentres.coloring_on_of_degen (fromRel A) (2*t-1) K (by
    intro U sub non
    have out : (∑ x ∈ U, (U.filter (A x)).card) < ∑ _ ∈ U, t :=
      sum_lt_sum (fun x hx =>
        (card_le_card (filter_subset_filter _ sub)).trans (low x (sub hx))) (thin U sub non)
    have eq : (∑ x ∈ U, (U.filter fun y => A y x).card) = ∑ x ∈ U, (U.filter (A x)).card := by
      simp only [card_filter]
      exact sum_comm
    by_contra fail
    push Not at fail
    have cnt : (∑ _ ∈ U, 2*t) ≤
        ∑ x ∈ U, ((U.filter (A x)).card + (U.filter fun y => A y x).card) := by
      apply sum_le_sum
      intro x hx
      have e : U.filter ((fromRel A).Adj x) ⊆ U.filter (A x) ∪ U.filter fun y => A y x := by
        intro y hy
        obtain ⟨m,h⟩ := mem_filter.mp hy
        rcases ((fromRel_adj _ _ _).mp h).2 with a|a
        · exact mem_union_left _ (mem_filter.mpr ⟨m,a⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨m,a⟩)
      have f : 2*t-1 < (U.filter ((fromRel A).Adj x)).card := fail x hx
      exact le_trans (by omega) ((card_le_card e).trans (card_union_le _ _))
    rw [sum_add_distrib,eq] at cnt
    simp only [sum_const, smul_eq_mul] at cnt out
    rw [← Nat.mul_assoc, Nat.mul_comm U.card 2, Nat.mul_assoc] at cnt
    omega)
  refine ⟨fun x => c x, fun x _ => ?_, fun x hx y hy e he =>
    hc x hx y hy ((fromRel_adj _ _ _).mpr ⟨o.ne e,.inl e⟩) (Fin.ext he)⟩
  have := (c x).isLt
  dsimp
  omega

/-- A maximal thin subset blocks all low-outdegree vertices still sending an arc
to the complement. Every surviving low vertex sends exactly t arcs to the deleted set. -/
theorem screen (o : Asym A) (S : Finset V) (t : ℕ) :
    ∃ C ⊆ S, Paint A C (2*t) ∧ ∀ x ∈ S \ C,
      (S.filter (A x)).card ≤ t →
      S.filter (A x) ⊆ C ∧ (C.filter (A x)).card = t := by
  let L := S.filter fun x => (S.filter (A x)).card ≤ t
  let B := L.powerset.filter (Thin A t)
  have hb : ∅ ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
    intro U h ne
    obtain ⟨x,hx⟩ := ne
    exact (notMem_empty x (h hx)).elim⟩
  obtain ⟨C,hC,best⟩ := exists_max_image B Finset.card ⟨_,hb⟩
  obtain ⟨sub,thin⟩ := mem_filter.mp hC
  have cl := mem_powerset.mp sub
  have cs := cl.trans (filter_subset _ _ : L ⊆ S)
  refine ⟨C,cs,thinColors o thin (fun x hx =>
    (card_le_card (filter_subset_filter _ cs)).trans (mem_filter.mp (cl hx)).2),?_⟩
  intro x hx lo
  obtain ⟨xs,xc⟩ := mem_sdiff.mp hx
  have bad : ¬ Thin A t (insert x C) := by
    intro good
    have a := best (insert x C) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨xs,lo⟩ : x ∈ L) cl),good⟩)
    rw [card_insert_of_notMem xc] at a
    omega
  unfold Thin at bad
  push Not at bad
  obtain ⟨U,u,un,deg⟩ := bad
  have xu : x ∈ U := by
    by_contra no
    obtain ⟨z,hz,dz⟩ := thin U (fun y hy => (mem_insert.mp (u hy)).resolve_left
      (fun e => no (e ▸ hy))) un
    exact (deg z hz).not_gt dz
  have su : U.filter (A x) ⊆ C.filter (A x) := by
    intro y hy
    obtain ⟨yu,a⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_insert.mp (u yu)).resolve_left (o.ne a).symm,a⟩
  have d := (deg x xu).trans (card_le_card su)
  have sub' := filter_subset_filter (A x) cs
  have eq := eq_of_subset_of_card_le sub' (lo.trans d)
  exact ⟨eq ▸ (filter_subset (A x) C),le_antisymm ((card_le_card sub').trans lo) d⟩

theorem below (o : Asym A) (S : Finset V) (s : ℕ) :
    Paint A (S.filter fun x => (S.filter (A x)).card < s) (2*s-1) := by
  cases s with
  | zero => simp only [Nat.not_lt_zero, filter_false]; exact clear
  | succ s =>
    let L := S.filter fun x => (S.filter (A x)).card < s+1
    obtain ⟨f,h⟩ := TwoCentres.coloring_on_of_outdeg_le A s L (by
      intro x hx
      refine le_trans (card_le_card ?_) (Nat.le_of_lt_succ (mem_filter.mp hx).2)
      intro y hy
      obtain ⟨a,_,e⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp a).1,e⟩)
    refine ⟨fun x => f x, fun x _ => ?_,fun x hx y hy e he =>
      h x hx y hy ((fromRel_adj _ _ _).mpr ⟨o.ne e,.inl e⟩) (Fin.ext he)⟩
    dsimp
    have := (f x).isLt
    omega

theorem screens (o : Asym A) (S : Finset V) (t s : ℕ) :
    ∃ C ⊆ S, Paint A C (2*t+(2*s-1)) ∧ ∀ x ∈ S \ C, ∀ y ∈ S \ C, A x y →
      t < (S.filter (A x)).card ∧ s ≤ (S.filter (flip A x)).card := by
  obtain ⟨B,b,p,h⟩ := screen o S t
  let E := S.filter fun x => (S.filter (flip A x)).card < s
  have e : Paint A E (2*s-1) := (below (A := flip A) (fun x y => o y x) S s).rev
  refine ⟨B ∪ E, union_subset b (filter_subset _ _), splitColors p
    (e.mono (fun _ ha => (mem_union.mp (mem_sdiff.mp ha).1).resolve_left (mem_sdiff.mp ha).2) le_rfl), ?_⟩
  intro x hx y hy a
  simp only [mem_sdiff,mem_union,not_or] at hx hy
  exact ⟨lt_of_not_ge (fun l => hy.2.1 ((h x (mem_sdiff.mpr ⟨hx.1,hx.2.1⟩) l).1
    (mem_filter.mpr ⟨hy.1,a⟩))),le_of_not_gt (fun l => hx.2.2 (mem_filter.mpr ⟨hx.1,l⟩))⟩

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

def Turn (T : Digraph (Fin k)) : Prop := ∃ x y z, T.Adj x y ∧ T.Adj y z

def Split (T : Digraph (Fin k)) : Prop :=
  ∃ c : Fin k → Bool, (∃ x, c x = true) ∧ (∃ x, c x = false) ∧
    ∀ x y, T.Adj x y → c x = true ∧ c y = false

theorem turn_iff (hk : 2 ≤ k) (tree : IsOrientedTree T) : Turn T ↔ ¬ Split T := by
  constructor
  · rintro ⟨x,y,z,a,b⟩ ⟨c,_,_,d⟩
    have := (d _ _ a).2
    have := (d _ _ b).1
    grind
  intro no
  by_contra bad
  apply no
  let c (x : Fin k) := decide (∃ y, T.Adj x y)
  have col (x y) (e : T.Adj x y) : c x = true ∧ c y = false := by
    refine ⟨decide_eq_true ⟨y,e⟩,decide_eq_false ?_⟩
    rintro ⟨z,a⟩
    exact bad ⟨x,y,z,e,a⟩
  let x : Fin k := ⟨0,by omega⟩
  have : Nontrivial (Fin k) := ⟨x,⟨1,by omega⟩,fun e => by
    have := congrArg Fin.val e
    simp [x] at this⟩
  obtain ⟨y,a⟩ := tree.2.connected.preconnected.exists_adj_of_nontrivial x
  rcases ((fromRel_adj _ _ _).mp a).2 with e|e
  · exact ⟨c,⟨_,(col _ _ e).1⟩,⟨_,(col _ _ e).2⟩,col⟩
  exact ⟨c,⟨_,(col _ _ e).1⟩,⟨_,(col _ _ e).2⟩,col⟩

def Long (T : Digraph (Fin k)) : Prop :=
  ∃ x y, ∃ w : (fromRel T.Adj).Walk x y, w.IsPath ∧ w.length = 4

theorem residual (hk : 2 ≤ k) [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (tree : IsOrientedTree T) (bad : ¬ ContainsSubdigraph D T) :
    5 ≤ k ∧ Turn T ∧ Long T := by
  have l : Long T := by
    by_contra b
    exact bad (TwoCentres.short hk D hc T tree b)
  obtain ⟨_,_,w,hw,len⟩ := l
  have := hw.length_lt
  rw [Fintype.card_fin, len] at this
  refine ⟨by omega,(turn_iff hk tree).mpr ?_,_,_,w,hw,len⟩
  rintro ⟨c,s,t,d⟩
  exact bad (BurrAnti.fromDensity (by omega) D hc T tree c s t d)

theorem orient [Fintype V] (D : Digraph V) :
    ∃ A : V → V → Prop, Asym A ∧ fromRel A = fromRel D.Adj ∧
      ∀ x y, A x y → D.Adj x y := by
  let A := D.Adj
  let i := Fintype.equivFin V
  let A' (u v : V) := A u v ∧ u ≠ v ∧ (A v u → i u < i v)
  have oriented : ∀ u v, A' u v → ¬ A' v u := by
    intro u v hu hv
    exact (not_lt_of_ge (hu.2.2 hv.1).le) (hv.2.2 hu.1)
  have he : SimpleGraph.fromRel A' = SimpleGraph.fromRel A := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, A']
    constructor
    · rintro ⟨hne,h | h⟩
      · exact ⟨hne,Or.inl h.1⟩
      · exact ⟨hne,Or.inr h.1⟩
    · rintro ⟨hne,h⟩
      by_cases huv : A u v
      · by_cases hvu : A v u
        · rcases lt_or_gt_of_ne (fun he => hne (i.injective he)) with hlt | hgt
          · exact ⟨hne,Or.inl ⟨huv,hne,fun _ => hlt⟩⟩
          · exact ⟨hne,Or.inr ⟨hvu,hne.symm,fun _ => hgt⟩⟩
        · exact ⟨hne,Or.inl ⟨huv,hne,fun h => False.elim (hvu h)⟩⟩
      · exact ⟨hne,Or.inr ⟨h.resolve_left huv,hne.symm,fun h => False.elim (huv h)⟩⟩

  exact ⟨A',oriented,he,fun _ _ e => e.1⟩

structure Trim (T : Digraph (Fin k)) (p : Fin k) (J : Finset (Fin k)) : Prop where
  keep : p ∈ J
  drop : J.card < k
  two : 2 ≤ J.card
  leaf : ∀ z ∉ J, (fromRel T.Adj).Adj p z ∧
    ∀ y, (fromRel T.Adj).Adj z y → y = p

structure Tip (T : Digraph (Fin k)) (p h : Fin k) (J : Finset (Fin k)) : Prop extends
    Trim T p J where
  next : h ∈ J
  edge : (fromRel T.Adj).Adj p h
  only : ∀ y ∈ J, (fromRel T.Adj).Adj p y → y = h

theorem Trim.tree (b : Trim T p J) (tree : IsOrientedTree T) :
    ((fromRel T.Adj).induce (J : Set (Fin k))).IsTree := by
  have : Nonempty ↥J := ⟨⟨p,b.keep⟩⟩
  refine ⟨⟨tree.2.connected.preconnected.induce_of_degree_eq_one ?_⟩,tree.2.isAcyclic.induce _⟩
  intro x hx y hy z hz
  exact ((b.leaf x hx).2 y hy).trans ((b.leaf x hx).2 z hz).symm

/-- Any longest path of length at least two yields a whole terminal star.
Its center need not have degree two. -/
theorem longestTip (tree : IsOrientedTree T)
    {l v : Fin k} (e : (fromRel T.Adj).Adj l p) (w : (fromRel T.Adj).Walk p v)
    (path : (Walk.cons e w).IsPath) (non : ¬ w.Nil)
    (maxi : ∀ x y, ∀ u : (fromRel T.Adj).Walk x y, u.IsPath → u.length ≤ w.length+1) :
    ∃ I, Tip T p w.snd I ∧ l ∉ I := by
  let G := fromRel T.Adj
  let I := univ.filter fun y => y = w.snd ∨ ¬ G.Adj p y
  have mem (y) : y ∈ I ↔ y = w.snd ∨ ¬ G.Adj p y := by simp [I]
  have ip := (mem p).mpr (Or.inr (fun a => a.ne rfl))
  have ih := (mem _).mpr (Or.inl rfl)
  have ph := w.adj_snd non
  have il : l ∉ I := by
    intro a
    have f := ((mem l).mp a).resolve_right (not_not.mpr e.symm)
    exact ((Walk.cons_isPath_iff _ _).mp path).2 (f.symm ▸ List.mem_of_mem_tail (Walk.snd_mem_tail_support non))
  have two := card_le_card (show {p,w.snd} ⊆ I by
    exact insert_subset ip (singleton_subset_iff.mpr ih))
  rw [card_pair ph.ne] at two
  have small := card_lt_card (show I ⊂ univ from
    ⟨subset_univ _,fun sub => il (sub (mem_univ _))⟩)
  rw [card_univ,Fintype.card_fin] at small
  refine ⟨I,⟨⟨ip,small,two,?_⟩,ih,ph,fun y hy a =>
    ((mem y).mp hy).resolve_right (not_not.mpr a)⟩,il⟩
  intro z hz
  rw [mem,not_or,not_not] at hz
  refine ⟨hz.2,?_⟩
  have nz : z ∉ w.support := fun a =>
    hz.1 (tree.2.isAcyclic.eq_snd_of_adj_start path.of_cons hz.2 a)
  have ext : (Walk.cons hz.2.symm w).IsPath := path.of_cons.cons nz
  intro y a
  by_contra bad
  have ny : y ∉ (Walk.cons hz.2.symm w).support := fun b =>
    bad (by simpa only [Walk.snd_cons] using tree.2.isAcyclic.eq_snd_of_adj_start ext a b)
  have := maxi _ _ (Walk.cons a.symm (Walk.cons hz.2.symm w)) (ext.cons ny)
  simp only [Walk.length_cons] at this
  omega

theorem tip_exists (tree : IsOrientedTree T) (long : Long T) :
    ∃ p h I, Tip T p h I := by
  obtain ⟨x,y,w,hw,len⟩ := long
  have : Nonempty (Fin k) := ⟨x⟩
  obtain ⟨u,v,q,hq,best⟩ := Walk.exists_isPath_forall_isPath_length_le_length (fromRel T.Adj)
  have lb := best x y w hw
  cases q with
  | nil => simp [len] at lb
  | cons a r =>
    have non : ¬r.Nil := by grind [Walk.length_cons]
    obtain ⟨I,b,_⟩ := longestTip tree a r hq non (by simpa only [Walk.length_cons] using best)
    exact ⟨_,_,I,b⟩

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}
def Fits (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (S : Finset V) (f : Fin k → V) : Prop :=
  Set.MapsTo f J S ∧ Set.InjOn f J ∧
    ∀ i ∈ J, ∀ j ∈ J, T.Adj i j → A (f i) (f j)

noncomputable def Leaves (R : Fin k → Fin k → Prop) (p : Fin k) (J : Finset (Fin k)) :=
  Jᶜ.filter (R p)

theorem Trim.partition (b : Trim T p J) (tree : IsOrientedTree T) :
    (Leaves T.Adj p J).card + (Leaves (flip T.Adj) p J).card + J.card = k := by
  have eq : Leaves T.Adj p J ∪ Leaves (flip T.Adj) p J = Jᶜ := by
    ext z
    simp only [Leaves, mem_union,mem_filter,mem_compl,flip]
    by_cases a : z ∈ J
    · simp [a]
    have := ((fromRel_adj _ _ _).mp (b.leaf z a).1).2
    tauto
  have d : Disjoint (Leaves T.Adj p J) (Leaves (flip T.Adj) p J) :=
    disjoint_left.mpr fun z m n => tree.1 _ _ (mem_filter.mp m).2 (mem_filter.mp n).2
  rw [← card_union_of_disjoint d,eq,card_compl_add_card,Fintype.card_fin]

theorem alloc {I : Finset (Fin k)} {U : Finset V}
    (a : I.card ≤ U.card) (v : V) :
    ∃ f : Fin k → V, Set.MapsTo f I U ∧ Set.InjOn f I := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥I ≤ Fintype.card ↥U by simpa using a)
  let f := fun x => if h : x ∈ I then (g ⟨x,h⟩).val else v
  have eq (x) (hx : x ∈ I) : f x = (g ⟨x,hx⟩).val := dif_pos hx
  refine ⟨f,fun x hx => ?_,fun x hx y hy he => ?_⟩
  · rw [eq x hx]
    exact (g _).property
  rw [eq x hx,eq y hy] at he
  exact congrArg Subtype.val (g.injective (Subtype.ext he))

/-- Exact test for extending a fixed copy. The two reservoirs are disjoint. -/
theorem restore {f : Fin k → V} (o : Asym A) (tree : IsOrientedTree T) (b : Trim T p J)
    (fit : Fits A T J S f)
    (plus : (Leaves T.Adj p J).card ≤ ((S \ J.image f).filter (A (f p))).card)
    (minus : (Leaves (flip T.Adj) p J).card ≤
      ((S \ J.image f).filter (flip A (f p))).card) :
    ∃ g, Fits A T univ S g ∧ ∀ x ∈ J, g x = f x := by
  obtain ⟨u,um,ui⟩ := alloc plus (f p)
  obtain ⟨v,vm,vi⟩ := alloc minus (f p)
  let g := fun x => if x ∈ J then f x else if T.Adj p x then u x else v x
  have old (x) (hx : x ∈ J) : g x = f x := if_pos hx
  have pos (x) (hx : x ∉ J) (e : T.Adj p x) :
      g x = u x ∧ g x ∈ S \ J.image f ∧ A (f p) (g x) := by
    have eq : g x = u x := by simp [g,hx,e]
    exact ⟨eq,eq.symm ▸ mem_filter.mp (um (mem_filter.mpr ⟨mem_compl.mpr hx,e⟩))⟩
  have neg (x) (hx : x ∉ J) (e : ¬T.Adj p x) :
      g x = v x ∧ g x ∈ S \ J.image f ∧ A (g x) (f p) := by
    have eq : g x = v x := by simp [g,hx,e]
    have a := (((fromRel_adj _ _ _).mp (b.leaf x hx).1).2).resolve_left e
    exact ⟨eq,eq.symm ▸ mem_filter.mp (vm (mem_filter.mpr ⟨mem_compl.mpr hx,a⟩))⟩
  have new (x) (hx : x ∉ J) : g x ∈ S \ J.image f := by
    by_cases e : T.Adj p x
    · exact (pos x hx e).2.1
    exact (neg x hx e).2.1
  have diff (x y) (hx : x ∈ J) (hy : y ∉ J) (e : g x = g y) : False :=
    (mem_sdiff.mp (new y hy)).2 (mem_image.mpr ⟨x,hx,(old x hx).symm.trans e⟩)
  refine ⟨g,⟨?_,?_,?_⟩,old⟩
  · intro x _
    by_cases m : x ∈ J
    · rw [old x m]; exact fit.1 m
    exact (mem_sdiff.mp (new x m)).1
  · intro x _ y _ eq
    by_cases hx : x ∈ J
    · by_cases hy : y ∈ J
      · rw [old x hx, old y hy] at eq
        exact fit.2.1 hx hy eq
      exact (diff x y hx hy eq).elim
    by_cases hy : y ∈ J
    · exact (diff y x hy hx eq.symm).elim
    by_cases a : T.Adj p x <;> by_cases d : T.Adj p y
    · exact ui (mem_filter.mpr ⟨mem_compl.mpr hx,a⟩)
        (mem_filter.mpr ⟨mem_compl.mpr hy,d⟩)
        ((pos x hx a).1.symm.trans (eq.trans (pos y hy d).1))
    · exact (o _ _ (pos x hx a).2.2 (eq.symm ▸ (neg y hy d).2.2)).elim
    · exact (o _ _ (pos y hy d).2.2 (eq ▸ (neg x hx a).2.2)).elim
    have e := ((fromRel_adj _ _ _).mp (b.leaf x hx).1).2.resolve_left a
    have l := ((fromRel_adj _ _ _).mp (b.leaf y hy).1).2.resolve_left d
    exact vi (mem_filter.mpr ⟨mem_compl.mpr hx,e⟩) (mem_filter.mpr ⟨mem_compl.mpr hy,l⟩)
      ((neg x hx a).1.symm.trans (eq.trans (neg y hy d).1))
  intro x _ y _ e
  have ed := (fromRel_adj _ _ _).mpr ⟨Asym.ne tree.1 e,.inl e⟩
  by_cases hx : x ∈ J
  · by_cases hy : y ∈ J
    · rw [old x hx,old y hy]
      exact fit.2.2 x hx y hy e
    have := (b.leaf y hy).2 x ed.symm
    subst x
    rw [old p hx]
    exact (pos y hy e).2.2
  have := (b.leaf x hx).2 y ed
  subst y
  rw [old p b.keep]
  exact (neg x hx (tree.1 _ _ e)).2.2

noncomputable def Images (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (p : Fin k) (S C : Finset V) :=
  (S \ C).filter fun x => ∃ f, Fits A T J (S \ C) f ∧ f p = x

def Lower (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V) : Prop :=
  ∀ I : Finset (Fin k), 2 ≤ I.card → I.card < k →
    ((fromRel T.Adj).induce (I : Set (Fin k))).IsTree →
    ∀ U ⊆ S, (¬ Paint A U (2*I.card-3)) → ∃ f, Fits A T I U f

theorem pressure {a d : ℕ} (tree : IsOrientedTree T) (b : Trim T p J)
    (big : ¬ Paint A S (2*k-3)) (low : Lower A T S)
    (cost : Paint A C a) (cover : Paint A (Images A T J p S C) d) :
    2*(k-J.card)+1 ≤ a+d := by
  by_contra small
  let F := Images A T J p S C
  have n : ¬Paint A ((S \ C) \ F) (2*J.card-3) := by
    intro col
    have := b.two
    have := b.drop
    exact big ((splitColors cost (splitColors cover col)).mono Subset.rfl (by omega))
  obtain ⟨f,fit⟩ := low J b.two b.drop (b.tree tree) _ (sdiff_subset.trans sdiff_subset) n
  have m : f p ∈ (S \ C) \ F := fit.1 b.keep
  exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,f,
    ⟨fun _ hx => (mem_sdiff.mp (fit.1 hx)).1,fit.2⟩,rfl⟩)

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}
theorem asColor [Fintype V] {n : ℕ} (h : Paint A univ n) :
    (fromRel A).chromaticNumber ≤ (n : ℕ∞) := by
  obtain ⟨f,b,d⟩ := h
  apply chromaticNumber_le_iff_colorable.mpr
  refine ⟨Coloring.mk (fun i => (⟨f i,b _ (mem_univ _)⟩ : Fin n)) ?_⟩
  intro x y e eq
  have a : f x = f y := congrArg Fin.val eq
  rcases ((fromRel_adj _ _ _).mp e).2 with g|g
  · exact d x (mem_univ _) y (mem_univ _) g a
  exact d y (mem_univ _) x (mem_univ _) g a.symm

theorem high [Fintype V] (o : Asym A) (hk : 2 ≤ k) (big : ¬ Paint A univ (2*k-3)) :
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
  by_contra! lt
  have ub : (fromRel A).chromaticNumber ≤ ((2*k-3 : ℕ) : ℕ∞) := by
    by_contra! gt
    have e : 2*k-2 = 2*k-3+1 := by omega
    rw [e,Nat.cast_add,Nat.cast_one] at lt
    exact (Order.add_one_le_of_lt gt).not_gt lt
  obtain ⟨f⟩ := chromaticNumber_le_iff_colorable.mp ub
  exact big ⟨fun x => f x,fun x _ => (f x).isLt,fun x _ y _ e he =>
    f.valid ((fromRel_adj _ _ _).mpr ⟨o.ne e,.inl e⟩) (Fin.ext he)⟩

def Span (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ x y, ∀ w : G.Walk x y, w.IsPath → w.length ≤ n

/-- The underlying graph has no simple cycle of length at most n,
expressed by deleting one edge of a possible cycle. -/
def Separated (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ x y, ∀ w : G.Walk x y, w.IsPath → G.Adj x y → 2 ≤ w.length → n ≤ w.length

def Fails (n k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ (V : Type) (_ : Fintype V) (A : V → V → Prop) (T : Digraph (Fin k)),
    Asym A ∧ IsOrientedTree T ∧ (n = 0 ∨ Span (fromRel T.Adj) n) ∧
    Separated (fromRel A) n ∧ (¬ Paint A univ (2*k-3)) ∧ ¬∃ f, Fits A T univ univ f

theorem failed [Fintype V] {D : Digraph V} {n : ℕ} (hk : 2 ≤ k)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (tree : IsOrientedTree T) (bad : ¬ ContainsSubdigraph D T)
    (span : n = 0 ∨ Span (fromRel T.Adj) n) (sep : Separated (fromRel D.Adj) n) :
    Fails n k := by
  obtain ⟨R,o,eq,ar⟩ := orient D
  refine ⟨hk,V,inferInstance,R,T,o,tree,span,eq.symm ▸ sep,?_,?_⟩
  · intro col
    rw [← eq] at hc
    exact (ENat.natCast_lt_natCast.mpr (show 2*k-3 < 2*k-2 by omega)).not_ge
      (hc.trans (asColor col))
  rintro ⟨f,_,inj,a⟩
  exact bad ⟨f,fun x y => inj (mem_univ x) (mem_univ y),
    fun x y e => ar _ _ (a x (mem_univ _) y (mem_univ _) e)⟩

theorem lower_of_min {n : ℕ} (o : Asym A) (tree : IsOrientedTree T)
    (span : n = 0 ∨ Span (fromRel T.Adj) n) (sep : Separated (fromRel A) n)
    (least : ∀ r, r < k → ¬ Fails n r) (S : Finset V) :
    Lower A T S := by
  intro I two lt ti U _ big
  let e := I.equivFin.symm
  let i := fun x => (e x).val
  have ii : Function.Injective i := fun _ _ a => e.injective (Subtype.ext a)
  let R : Digraph (Fin I.card) := ⟨fun x y => T.Adj (i x) (i y)⟩
  let iso : (fromRel R.Adj) ≃g ((fromRel T.Adj).induce (I : Set (Fin k))) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change (fromRel T.Adj).Adj (i x) (i y) ↔ (fromRel R.Adj).Adj x y
        simp only [fromRel_adj,ii.ne_iff]
        rfl }
  let B (x y : ↥U) := A x.val y.val
  have rtree : IsOrientedTree R :=
    ⟨fun x y => tree.1 (i x) (i y),iso.isTree_iff.mpr ti⟩
  have bound : n = 0 ∨ Span (fromRel R.Adj) n := by
    apply span.imp_right
    intro h x y w hw
    let g : fromRel R.Adj →g fromRel T.Adj := ⟨i,fun {_ _} a => iso.map_rel_iff.mpr a⟩
    simpa only [Walk.length_map] using h _ _ (w.map g) (hw.map ii)
  have sparse : Separated (fromRel B) n := by
    let g : fromRel B →g fromRel A := ⟨Subtype.val,by
      intro x y a
      exact (fromRel_adj _ _ _).mpr ⟨fun h => a.ne (Subtype.ext h),((fromRel_adj _ _ _).mp a).2⟩⟩
    intro x y w hw a len
    have l : 2 ≤ (w.map g).length := by simpa only [Walk.length_map]
    simpa only [Walk.length_map] using
      sep _ _ (w.map g) (hw.map Subtype.val_injective) (g.map_adj a) l
  have col : ¬Paint B univ (2*I.card-3) := by
    rintro ⟨c,d,a⟩
    let f := fun x => if h : x ∈ U then c ⟨x,h⟩ else 0
    apply big
    refine ⟨f,fun x hx => ?_,fun x hx y hy z => ?_⟩
    · simpa only [f,dif_pos hx] using d ⟨x,hx⟩ (mem_univ _)
    simpa only [f,dif_pos hx,dif_pos hy] using
      a ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (mem_univ _) z
  have small : ∃ f, Fits B R univ univ f := by
    by_contra no
    exact least _ lt ⟨two,↥U,inferInstance,B,R,fun _ _ => o _ _,rtree,bound,sparse,col,no⟩
  obtain ⟨f,_,inj,ar⟩ := small
  let g := fun x => if h : x ∈ I then (f (e.symm ⟨x,h⟩)).val else (f ⟨0,by omega⟩).val
  have val (x) (hx : x ∈ I) : g x = (f (e.symm ⟨x,hx⟩)).val := dif_pos hx
  refine ⟨g,fun x hx => ?_,fun x hx y hy he => ?_,fun x hx y hy a => ?_⟩
  · rw [val x hx]; exact (f _).property
  · rw [val x hx,val y hy] at he
    exact congrArg Subtype.val (e.symm.injective (inj (mem_univ _) (mem_univ _) (Subtype.ext he)))
  rw [val x hx,val y hy]
  apply ar _ (mem_univ _) _ (mem_univ _)
  simpa only [R,i,e.apply_symm_apply]

structure Critical (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V) : Prop where
  ori : Asym A
  tree : IsOrientedTree T
  size : 5 ≤ k
  mixed : Turn T
  long : Long T
  big : ¬Paint A S (2*k-3)
  del : ∀ x ∈ S, Paint A (S.erase x) (2*k-3)
  low : Lower A T S
  fail : ¬∃ f, Fits A T univ S f

theorem critical {n : ℕ} (bad : ∃ j, Fails n j) :
    ∃ (j : ℕ) (W : Type) (_ : Fintype W) (R : W → W → Prop)
      (U : Digraph (Fin j)) (B : Finset W), Critical R U B ∧
      (n = 0 ∨ Span (fromRel U.Adj) n) ∧ Separated (fromRel R) n := by
  let j := Nat.find bad
  obtain ⟨two,W,inst,R,U,o,tree,span,sep,big,no⟩ := Nat.find_spec bad
  let D : Digraph W := ⟨R⟩
  have notin : ¬ ContainsSubdigraph D U := by
    rintro ⟨f,inj,a⟩
    exact no ⟨f,fun _ _ => mem_univ _,inj.injOn,fun x _ y _ => a x y⟩
  obtain ⟨size,mix,long⟩ := residual two D (high o two big) tree notin
  let F := univ.powerset.filter fun B => ¬Paint R B (2*j-3)
  have mem : univ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),big⟩
  obtain ⟨B,ok,minim⟩ := exists_min_image F Finset.card ⟨_,mem⟩
  refine ⟨j,W,inst,R,U,B,⟨o,tree,size,mix,long,(mem_filter.mp ok).2,?_,
    lower_of_min o tree span sep (fun _ => Nat.find_min bad) B,?_⟩,span,sep⟩
  · intro x hx
    by_contra h
    exact (card_lt_card (erase_ssubset hx)).not_ge (minim _
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩))
  rintro ⟨f,_,a⟩
  exact no ⟨f,fun _ _ => mem_univ _,a⟩

theorem Critical.minDegree (c : Critical A T S) (x : V) (h : x ∈ S) :
    2*k-3 ≤ (S.filter (A x)).card + (S.filter (flip A x)).card := by
  have b : ¬Paint A (insert x (S.erase x)) (2*k-3) := by rw [insert_erase h]; exact c.big
  have d := palette (P := fun y => A x y ∨ A y x) c.ori (c.del x h) b (fun _ _ => id)
  refine d.trans ((card_le_card ?_).trans (card_union_le _ _))
  intro y hy
  obtain ⟨m,a|a⟩ := mem_filter.mp hy
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp m).2,a⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp m).2,a⟩)

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

def Reserve (A : V → V → Prop) (S : Finset V) (t s : ℕ) (x y : V) : Prop :=
  t ≤ ((S.erase y).filter (A x)).card ∧ s ≤ ((S.erase y).filter (flip A x)).card

theorem reserve_out (o : Asym A) (S : Finset V) (t s : ℕ) :
    ∃ C ⊆ S, Paint A C (2*t+(2*s-1)) ∧
      ∀ x ∈ S \ C, ∀ y ∈ S \ C, A x y → Reserve A S t s x y := by
  obtain ⟨C,sub,col,ok⟩ := screens o S t s
  refine ⟨C,sub,col,?_⟩
  intro x hx y hy a
  obtain ⟨b,c⟩ := ok x hx y hy a
  constructor
  · have e : (S.filter (A x)).erase y ⊆ (S.erase y).filter (A x) := by
      intro z hz
      simp only [mem_erase,mem_filter] at hz ⊢
      tauto
    have d := card_le_card e
    rw [card_erase_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,a⟩)] at d
    omega
  refine c.trans (card_le_card ?_)
  intro z hz
  obtain ⟨m,e⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => o _ _ a (h ▸ e),m⟩,e⟩

def Both (T : Digraph (Fin k)) (p : Fin k) := ∃ i j, T.Adj i p ∧ T.Adj p j

theorem reserve_tip (o : Asym A) (tree : IsOrientedTree T) (b : Tip T p h J)
    (S : Finset V) :
    ∃ C ⊆ S, ∃ a, Paint A C a ∧ a ≤ 2*(k-J.card) ∧
      (Both T p → a < 2*(k-J.card)) ∧ ∀ f : Fin k → V, Set.MapsTo f J (S \ C : Finset V) →
        (∀ x ∈ J, ∀ y ∈ J, T.Adj x y → A (f x) (f y)) →
        Reserve A S (Leaves T.Adj p J).card (Leaves (flip T.Adj) p J).card (f p) (f h) := by
  have count := b.toTrim.partition tree
  have ph := ((fromRel_adj _ _ _).mp b.edge).2
  rcases ph with ar|ar
  · obtain ⟨C,sub,d,r⟩ := reserve_out o S (Leaves T.Adj p J).card (Leaves (flip T.Adj) p J).card
    refine ⟨C,sub,_,d,by omega,?_,fun f subf af =>
      r _ (subf b.keep) _ (subf b.next) (af p b.keep h b.next ar)⟩
    rintro ⟨i,j,u,_⟩
    have m : i ∉ J := fun z =>
      tree.1 _ _ ar ((b.only i z ((fromRel_adj _ _ _).mpr
        ⟨(Asym.ne tree.1 u).symm,.inr u⟩)) ▸ u)
    have pos := card_pos.mpr (show (Leaves (flip T.Adj) p J).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_compl.mpr m,u⟩⟩)
    omega
  obtain ⟨C,sub,d,r⟩ := reserve_out (A := flip A) (fun x y => o y x)
    S (Leaves (flip T.Adj) p J).card (Leaves T.Adj p J).card
  refine ⟨C,sub,_,d.rev,by omega,?_,fun f subf af =>
    (r _ (subf b.keep) _ (subf b.next) (af h b.next p b.keep ar)).symm⟩
  rintro ⟨i,j,_,u⟩
  have m : j ∉ J := fun z =>
    tree.1 _ _ ar ((b.only j z ((fromRel_adj _ _ _).mpr
      ⟨Asym.ne tree.1 u,.inl u⟩)) ▸ u)
  have pos := card_pos.mpr (show (Leaves T.Adj p J).Nonempty from
    ⟨j,mem_filter.mpr ⟨mem_compl.mpr m,u⟩⟩)
  omega

theorem outside {f : Fin k → V} {t : ℕ}
    (budget : t ≤ ((S.erase (f h)).filter (A (f p))).card)
    (blocked : ((S \ J.image f).filter (A (f p))).card < t) :
    ∃ z ∈ J, z ≠ h ∧ A (f p) (f z) := by
  obtain ⟨y,m,n⟩ := exists_mem_notMem_of_card_lt_card (blocked.trans_le budget)
  obtain ⟨e,ar⟩ := mem_filter.mp m
  obtain ⟨ny,ys⟩ := mem_erase.mp e
  have im : y ∈ J.image f := by
    by_contra bad
    exact n (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,bad⟩,ar⟩)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp im
  exact ⟨z,hz,fun e => ny (congrArg f e),ar⟩

def Chord (A : V → V → Prop) (T : Digraph (Fin k)) (p : Fin k) (J : Finset (Fin k))
    (f : Fin k → V) : Prop :=
  ∃ z ∈ J, z ≠ p ∧ ¬(fromRel T.Adj).Adj p z ∧
    ((A (f p) (f z) ∧ (Leaves T.Adj p J).Nonempty) ∨
      (A (f z) (f p) ∧ (Leaves (flip T.Adj) p J).Nonempty))

theorem collision (o : Asym A) (tree : IsOrientedTree T)
    (fail : ¬∃ f, Fits A T univ S f) (b : Tip T p h J) {f : Fin k → V}
    (fit : Fits A T J S f)
    (budget : Reserve A S (Leaves T.Adj p J).card (Leaves (flip T.Adj) p J).card (f p) (f h)) :
    Chord A T p J f := by
  by_cases u : (Leaves T.Adj p J).card ≤ ((S \ J.image f).filter (A (f p))).card
  · have v : ((S \ J.image f).filter (flip A (f p))).card < (Leaves (flip T.Adj) p J).card := by
      by_contra! w
      obtain ⟨g,a,_⟩ := restore o tree b.toTrim fit u w
      exact fail ⟨g,a⟩
    obtain ⟨z,hz,ne,r⟩ := outside (A := flip A) budget.2 v
    exact ⟨z,hz,fun e => o.ne r (congrArg f e),fun a => ne (b.only z hz a),
      .inr ⟨r,card_pos.mp (Nat.zero_lt_of_lt v)⟩⟩
  obtain ⟨z,hz,ne,r⟩ := outside budget.1 (lt_of_not_ge u)
  exact ⟨z,hz,fun e => o.ne r (congrArg f e.symm),fun a => ne (b.only z hz a),
    .inl ⟨r,card_pos.mp (Nat.zero_lt_of_lt (lt_of_not_ge u))⟩⟩

theorem Critical.chord (c : Critical A T S) (b : Tip T p h J) {f : Fin k → V}
    (fit : Fits A T J S f)
    (budget : Reserve A S (Leaves T.Adj p J).card (Leaves (flip T.Adj) p J).card (f p) (f h)) :
    Chord A T p J f := by
  exact collision c.ori c.tree c.fail b fit budget

theorem Critical.forced (c : Critical A T S) (b : Tip T p h J) :
    ∃ C ⊆ S, Paint A C (2*(k-J.card)) ∧ (Images A T J p S C).Nonempty ∧
      (Both T p → ¬ Paint A (Images A T J p S C) 1) ∧
      ∀ f, Fits A T J (S \ C) f → Chord A T p J f := by
  obtain ⟨B,sub,a,col,le,strict,r⟩ := reserve_tip c.ori c.tree b S
  have lb {d : ℕ} := pressure (d := d) c.tree b.toTrim c.big c.low col
  refine ⟨B,sub,col.mono Subset.rfl le,?_,?_,fun f fit =>
    c.chord b ⟨fun _ hx => (mem_sdiff.mp (fit.1 hx)).1,fit.2⟩ (r f fit.1 fit.2.2)⟩
  · by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty] at lb
    have := lb (d := 0) clear
    omega
  intro both paint
  have := lb paint
  have := strict both
  omega

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

theorem Chord.cycle {f : Fin k → V} (ch : Chord A T p J f)
    (tree : IsOrientedTree T) (b : Trim T p J) (fit : Fits A T J S f) :
    ∃ y, ∃ w : (fromRel A).Walk (f p) y, w.IsPath ∧ (fromRel A).Adj (f p) y ∧
      2 ≤ w.length ∧ ∃ a z, ∃ r : (fromRel T.Adj).Walk a z, r.IsPath ∧ r.length = w.length+1 := by
  obtain ⟨z,hz,zp,na,alt⟩ := ch
  let G := fromRel T.Adj
  let I := G.induce (J : Set (Fin k))
  let x : ↥J := ⟨p,b.keep⟩
  let y : ↥J := ⟨z,hz⟩
  obtain ⟨q,hq⟩ := (b.tree tree).connected.exists_isPath x y
  have len : 2 ≤ q.length := by
    have a : q.length ≠ 0 := fun e => zp (congrArg Subtype.val
      (Walk.length_eq_zero_iff.mp e).eq.symm)
    have d : q.length ≠ 1 := fun e => na (show I.Adj x y from q.adj_of_length_eq_one e)
    omega
  let i : I →g G := ⟨Subtype.val,fun {_ _} e => e⟩
  have ii : Function.Injective ⇑i := Subtype.val_injective
  have inj : Function.Injective (fun v : ↥J => f v.val) :=
    fun a u e => Subtype.ext (fit.2.1 a.property u.property e)
  let g : I →g fromRel A := ⟨fun v => f v.val,by
    intro u v d
    have ed : G.Adj u.val v.val := d
    refine (fromRel_adj _ _ _).mpr ⟨inj.ne d.ne,?_⟩
    rcases ((fromRel_adj _ _ _).mp ed).2 with a|a
    · exact .inl (fit.2.2 _ u.property _ v.property a)
    exact .inr (fit.2.2 _ v.property _ u.property a)⟩
  have arc : A (f p) (f z) ∨ A (f z) (f p) := alt.imp And.left And.left
  have edge : (fromRel A).Adj (f p) (f z) :=
    (fromRel_adj _ _ _).mpr ⟨fun e => zp (fit.2.1 hz b.keep e.symm),arc⟩
  refine ⟨f z,q.map g,hq.map inj,edge,by simpa only [Walk.length_map],?_⟩
  obtain ⟨l,hl⟩ : ∃ l, l ∉ J := by
    by_contra! a
    have m := card_le_card (show univ ⊆ J from fun v _ => a v)
    rw [card_univ,Fintype.card_fin] at m
    exact b.drop.not_ge m
  have fresh : l ∉ (q.map i).support := by
    rw [Walk.support_map]
    intro m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact hl v.property
  exact ⟨l,z,Walk.cons (b.leaf l hl).1.symm (q.map i),(hq.map ii).cons fresh,
    by simp only [Walk.length_cons,Walk.length_map]⟩

theorem readImage {x : V} (hx : x ∈ Images A T J p S C) :
    ∃ f, Fits A T J (S \ C) f ∧ f p = x := (mem_filter.mp hx).2

/-- At Burr's original threshold a host of girth greater than the tree
diameter contains every orientation. The order and degrees are unrestricted. -/
theorem girth {n : ℕ} (hk : 2 ≤ k) [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (tree : IsOrientedTree T) (span : Span (fromRel T.Adj) n)
    (sep : Separated (fromRel D.Adj) n) : ContainsSubdigraph D T := by
  by_contra bad
  obtain ⟨j,W,inst,R,U,B,c,bound,sparse⟩ :=
    critical (n := n) ⟨k,failed hk hc tree bad (Or.inr span) sep⟩
  obtain ⟨u,v,I,t⟩ := tip_exists c.tree c.long
  obtain ⟨C,_,_,⟨x,hx⟩,_,all⟩ := c.forced t
  obtain ⟨f,fit,_⟩ := readImage hx
  obtain ⟨y,w,hw,a,d,l,z,q,hq,e⟩ := (all f fit).cycle c.tree t.toTrim fit
  have pos : n ≠ 0 := by
    intro eq
    subst n
    obtain ⟨_,_,r',hr',len'⟩ : Long T := (residual hk D hc tree bad).2.2
    have := span _ _ r' hr'
    omega
  have := bound.resolve_left pos _ _ q hq
  have := sparse _ _ w hw a d
  omega

theorem noCritical_iff :
    OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2.H1 ↔
      ∀ (j : ℕ) (W : Type) [Fintype W] (R : W → W → Prop)
        (U : Digraph (Fin j)) (B : Finset W), ¬Critical R U B := by
  constructor
  · intro sol j W inst R U B c
    let D : Digraph ↥B := ⟨fun x y => R x.val y.val⟩
    have hb : ¬ Paint D.Adj univ (2*j-3) := by
      rintro ⟨f,d,a⟩
      apply c.big
      refine ⟨fun x => if h : x ∈ B then f ⟨x,h⟩ else 0,fun x hx => ?_,fun x hx y hy e => ?_⟩
      · simpa only [dif_pos hx] using d ⟨x,hx⟩ (mem_univ _)
      simpa only [dif_pos hx,dif_pos hy] using
        a ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (mem_univ _) e
    have sz := c.size
    have hd := high (A := D.Adj) (fun _ _ => c.ori _ _) (by omega) hb
    obtain ⟨f,inj,ar⟩ := sol j (by omega) _ D hd U c.tree ((turn_iff (by omega) c.tree).mp c.mixed)
    exact c.fail ⟨fun v => (f v).val,fun x _ => (f x).property,
      fun _ _ _ _ e => inj (Subtype.ext e),fun x _ y _ => ar x y⟩
  intro no j hj W inst D hc U tree _mix
  by_contra bad
  obtain ⟨r,X,t,R,P,B,c,_⟩ := critical (n := 0)
    ⟨j,failed (by omega) hc tree bad (.inl rfl) (fun _ _ _ _ _ _ => Nat.zero_le _)⟩
  exact no r X R P B c

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

noncomputable def Mixed (T : Digraph (Fin k)) : Finset (Fin k) := univ.filter (Both T)

def Enough (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V) : Prop :=
  ∀ d, Paint A S d → 2*k-2 ≤ d + (Mixed T).card

theorem weighted_tip (hk : 2 ≤ k) (o : Asym A) (tree : IsOrientedTree T)
    (big : Enough A T S) (no : ¬∃ f, Fits A T univ S f) : ∃ p h I, Tip T p h I := by
  have turn : Turn T := by
    by_contra nt
    have clearMix : Mixed T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,j,a,b⟩ := (mem_filter.mp hx).2
      exact nt ⟨i,x,j,a,b⟩
    let D : Digraph ↥S := ⟨fun x y => A x.val y.val⟩
    have hb : ¬Paint D.Adj univ (2*k-3) := by
      rintro ⟨f,d,a⟩
      have e : Paint A S (2*k-3) := by
        refine ⟨fun x => if h : x ∈ S then f ⟨x,h⟩ else 0,fun x hx => ?_,fun x hx y hy z => ?_⟩
        · simpa only [dif_pos hx] using d ⟨x,hx⟩ (mem_univ _)
        simpa only [dif_pos hx,dif_pos hy] using
          a ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (mem_univ _) z
      have u := big _ e
      rw [clearMix,card_empty] at u
      omega
    apply nt
    refine (residual hk D (high (fun _ _ => o _ _) hk hb) tree ?_).2.1
    rintro ⟨f,inj,ar⟩
    exact no ⟨fun v => (f v).val,fun x _ => (f x).property,
      fun _ _ _ _ e => inj (Subtype.ext e),fun x _ y _ => ar x y⟩
  obtain ⟨x,y,z,a,d⟩ := turn
  have e := (fromRel_adj _ _ _).mpr ⟨Asym.ne tree.1 a,.inl a⟩
  have l := (fromRel_adj _ _ _).mpr ⟨Asym.ne tree.1 d,.inl d⟩
  have xz : x ≠ z := fun h => tree.1 _ _ a (h.symm ▸ d)
  have two : (Walk.cons e (Walk.cons l Walk.nil)).IsPath := by
    simp [Walk.cons_isPath_iff,e.ne,l.ne,xz]
  have : Nonempty (Fin k) := ⟨x⟩
  obtain ⟨u,v,q,hq,best⟩ := Walk.exists_isPath_forall_isPath_length_le_length (fromRel T.Adj)
  have lb := best x z _ two
  cases q with
  | nil => simp at lb
  | cons ar r =>
    have non : ¬r.Nil := by grind [Walk.length_cons,Walk.length_nil]
    obtain ⟨I,b,_⟩ := longestTip tree ar r hq non (by simpa only [Walk.length_cons] using best)
    exact ⟨_,_,I,b⟩

theorem Trim.retain (b : Trim T p J) (tree : IsOrientedTree T)
    {x : Fin k} (m : x ∈ (Mixed T).erase p) :
    x ∈ J ∧ ∃ i ∈ J, ∃ j ∈ J, T.Adj i x ∧ T.Adj x j := by
  obtain ⟨ne,hx⟩ := mem_erase.mp m
  obtain ⟨i,j,a,d⟩ := (mem_filter.mp hx).2
  have e := (fromRel_adj _ _ _).mpr ⟨Asym.ne tree.1 a,.inl a⟩
  have l := (fromRel_adj _ _ _).mpr ⟨Asym.ne tree.1 d,.inl d⟩
  have ix : i ≠ j := fun h => tree.1 _ _ a (h.symm ▸ d)
  have ok : x ∈ J := by
    by_contra n
    exact ix (((b.leaf x n).2 i e.symm).trans ((b.leaf x n).2 j l).symm)
  refine ⟨ok,i,?_,j,?_,a,d⟩
  · by_contra n
    exact ne ((b.leaf i n).2 x e)
  by_contra n
  exact ne ((b.leaf j n).2 x l.symm)

theorem shift {a : ℕ} (big : Enough A T S) (b : Trim T p J)
    (col : Paint A C a) (le : a ≤ 2*(k-J.card)) (strict : Both T p → a < 2*(k-J.card))
    {r : ℕ} {R : Digraph (Fin r)} (eq : r = J.card)
    (survive : ((Mixed T).erase p).card ≤ (Mixed R).card) : Enough A R (S \ C) := by
  intro d paint
  have m := big _ (splitColors col paint)
  have := b.two
  have := b.drop
  by_cases h : p ∈ Mixed T
  · have := strict (mem_filter.mp h).2
    have := card_erase_add_one h
    omega
  rw [erase_eq_of_notMem h] at survive
  omega

theorem reindex (tree : IsOrientedTree T) (b : Trim T p J) :
    ∃ R : Digraph (Fin J.card), IsOrientedTree R ∧
      (∃ i : Fin J.card → Fin k, Function.Injective i ∧ ∀ x y, T.Adj (i x) (i y) ↔ R.Adj x y) ∧
      ((Mixed T).erase p).card ≤ (Mixed R).card ∧
      (∀ B : Finset V, (∃ f, Fits A R univ B f) → ∃ g, Fits A T J B g) := by
  let e := J.equivFin.symm
  let i := fun x => (e x).val
  have ii : Function.Injective i := fun _ _ a => e.injective (Subtype.ext a)
  let R : Digraph (Fin J.card) := ⟨fun x y => T.Adj (i x) (i y)⟩
  let iso : (fromRel R.Adj) ≃g ((fromRel T.Adj).induce (J : Set (Fin k))) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change (fromRel T.Adj).Adj (i x) (i y) ↔ (fromRel R.Adj).Adj x y
        simp only [fromRel_adj,ii.ne_iff]
        rfl }
  refine ⟨R,⟨fun x y => tree.1 (i x) (i y),iso.isTree_iff.mpr (b.tree tree)⟩,
    ⟨i,ii,fun _ _ => Iff.rfl⟩,?_,?_⟩
  · let u := fun x => if h : x ∈ J then e.symm ⟨x,h⟩ else e.symm ⟨p,b.keep⟩
    have ui (x) (hx : x ∈ J) : i (u x) = x := by simp [i,u,hx]
    refine card_le_card_of_injOn u (fun x hx => ?_) (fun x hx y hy a => ?_)
    · obtain ⟨mx,v,mv,w,mw,c,d⟩ := b.retain tree hx
      refine mem_filter.mpr ⟨mem_univ _,u v,u w,?_,?_⟩
      · change T.Adj (i (u v)) (i (u x))
        rwa [ui v mv,ui x mx]
      change T.Adj (i (u x)) (i (u w))
      rwa [ui x mx,ui w mw]
    exact (ui x (b.retain tree hx).1).symm.trans
      ((congrArg i a).trans (ui y (b.retain tree hy).1))
  rintro B ⟨f,sub,inj,ar⟩
  let g := fun x => if h : x ∈ J then f (e.symm ⟨x,h⟩) else f (e.symm ⟨p,b.keep⟩)
  have val (x) (hx : x ∈ J) : g x = f (e.symm ⟨x,hx⟩) := dif_pos hx
  refine ⟨g,fun x hx => ?_,fun x hx y hy he => ?_,fun x hx y hy a => ?_⟩
  · rw [val x hx]; exact sub (mem_univ _)
  · rw [val x hx,val y hy] at he
    exact congrArg Subtype.val (e.symm.injective (inj (mem_univ _) (mem_univ _) he))
  rw [val x hx,val y hy]
  apply ar _ (mem_univ _) _ (mem_univ _)
  simpa only [R,i,e.apply_symm_apply]

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

/-- A path of at least three edges in the tree folds onto a simple cycle in the host.
The support of the path after the first edge maps injectively. The first vertex
uses the image of the last, with the actual direction of the first arc. -/
def Fold (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V) : Prop :=
  ∃ l p z, ∃ w : (fromRel T.Adj).Walk p z, w.IsPath ∧ 2 ≤ w.length ∧ l ∉ w.support ∧
    ∃ f : Fin k → V, (∀ x ∈ w.support, f x ∈ S) ∧
      (∀ x ∈ w.support, ∀ y ∈ w.support, f x = f y → x = y) ∧
      (∀ x ∈ w.support, ∀ y ∈ w.support, T.Adj x y → A (f x) (f y)) ∧
      ((T.Adj p l ∧ A (f p) (f z)) ∨ (T.Adj l p ∧ A (f z) (f p)))

theorem Fold.raise {r : ℕ} {R : Digraph (Fin r)} {i : Fin r → Fin k}
    (bad : Fold A R C) (inj : Function.Injective i)
    (eq : ∀ x y, T.Adj (i x) (i y) ↔ R.Adj x y) (sub : C ⊆ S) : Fold A T S := by
  obtain ⟨l,u,z,w,hw,d,miss,f,fs,fi,fa,a⟩ := bad
  have : Nonempty (Fin r) := ⟨u⟩
  let g : fromRel R.Adj →g fromRel T.Adj := ⟨i,by
    intro x y e
    simpa only [fromRel_adj,inj.ne_iff,eq] using e⟩
  let h := fun x => f (Function.invFun i x)
  have hi (x) : h (i x) = f x := congrArg f (Function.leftInverse_invFun inj x)
  have pre (x) (hx : x ∈ (w.map g).support) : ∃ v ∈ w.support, i v = x := by
    rw [Walk.support_map] at hx
    exact List.mem_map.mp hx
  refine ⟨i l,i u,i z,w.map g,hw.map inj,by simpa only [Walk.length_map],?_,h,?_,?_,?_,?_⟩
  · intro m
    obtain ⟨v,hv,e⟩ := pre _ m
    exact miss (inj e ▸ hv)
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := pre x hx
    rw [hi]
    exact sub (fs _ hv)
  · intro x hx y hy e
    obtain ⟨v,hv,rfl⟩ := pre x hx
    obtain ⟨b,hb,rfl⟩ := pre y hy
    rw [hi,hi] at e
    exact congrArg i (fi _ hv _ hb e)
  · intro x hx y hy e
    obtain ⟨v,hv,rfl⟩ := pre x hx
    obtain ⟨b,hb,rfl⟩ := pre y hy
    rw [hi,hi]
    exact fa _ hv _ hb ((eq _ _).mp e)
  simpa only [eq,hi]

theorem Chord.fold {f : Fin k → V} (ch : Chord A T p J f)
    (tree : IsOrientedTree T) (b : Trim T p J) (fit : Fits A T J S f) : Fold A T S := by
  obtain ⟨z,hz,zp,na,alt⟩ := ch
  let I := (fromRel T.Adj).induce (J : Set (Fin k))
  let x : ↥J := ⟨p,b.keep⟩
  let y : ↥J := ⟨z,hz⟩
  obtain ⟨q,hq⟩ := (b.tree tree).connected.exists_isPath x y
  have len : 2 ≤ q.length := by
    have a : q.length ≠ 0 := fun e => zp (congrArg Subtype.val (Walk.length_eq_zero_iff.mp e).eq.symm)
    have d : q.length ≠ 1 := fun e => na (show I.Adj x y from q.adj_of_length_eq_one e)
    omega
  let i : I →g fromRel T.Adj := ⟨Subtype.val,fun {_ _} e => e⟩
  have sub (u) (m : u ∈ (q.map i).support) : u ∈ J := by
    rw [Walk.support_map] at m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact v.property
  obtain ⟨l,m,sign⟩ : ∃ l ∉ J, (T.Adj p l ∧ A (f p) (f z)) ∨ (T.Adj l p ∧ A (f z) (f p)) := by
    rcases alt with ⟨a,l,h⟩|⟨a,l,h⟩
    · exact ⟨l,mem_compl.mp (mem_filter.mp h).1,.inl ⟨(mem_filter.mp h).2,a⟩⟩
    exact ⟨l,mem_compl.mp (mem_filter.mp h).1,.inr ⟨(mem_filter.mp h).2,a⟩⟩
  exact ⟨l,p,z,q.map i,hq.map Subtype.val_injective,by simpa only [Walk.length_map],
    fun e => m (sub _ e),f,fun _ e => fit.1 (sub _ e),
    fun _ e _ d => fit.2.1 (sub _ e) (sub _ d),
    fun _ e _ d => fit.2.2 _ (sub _ e) _ (sub _ d),sign⟩

theorem obstruction (hk : 2 ≤ k) (o : Asym A) (tree : IsOrientedTree T)
    (big : Enough A T S) (no : ¬∃ f, Fits A T univ S f) : Fold A T S := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    obtain ⟨p,h,J,b⟩ := weighted_tip hk o tree big no
    obtain ⟨C,_,a,col,le,strict,r⟩ := reserve_tip o tree b S
    obtain ⟨R,rt,⟨i,ii,eq⟩,m,transport⟩ := reindex (A := A) tree b.toTrim
    have left := shift big b.toTrim col le strict rfl m
    by_cases copy : ∃ f, Fits A R univ (S \ C) f
    · obtain ⟨f,fit⟩ := transport _ copy
      have get : Fits A T J S f := ⟨fun _ hx => (mem_sdiff.mp (fit.1 hx)).1,fit.2⟩
      exact (collision o tree no b get (r f fit.1 fit.2.2)).fold tree b.toTrim get
    exact (ih _ b.drop b.two rt left copy).raise ii eq sdiff_subset

theorem Fold.mono {B : V → V → Prop} (w : Fold A T S) (ar : ∀ x y, A x y → B x y) :
    Fold B T S := by
  obtain ⟨l,u,z,q,hq,d,miss,f,fs,fi,fa,a⟩ := w
  refine ⟨l,u,z,q,hq,d,miss,f,fs,fi,fun _ m _ e b => ar _ _ (fa _ m _ e b),?_⟩
  exact a.imp (fun h => ⟨h.1,ar _ _ h.2⟩) (fun h => ⟨h.1,ar _ _ h.2⟩)

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

theorem Fold.longCycle {n : ℕ} (bad : Fold A T S) (span : Span (fromRel T.Adj) n) :
    ∃ x y, ∃ q : (fromRel A).Walk x y, q.IsPath ∧ (fromRel A).Adj x y ∧
      2 ≤ q.length ∧ q.length < n ∧ ∀ v ∈ q.support, v ∈ S := by
  obtain ⟨l,p,z,w,hw,len,miss,f,fs,fi,fa,a⟩ := bad
  have ed : (fromRel T.Adj).Adj l p :=
    (fromRel_adj _ _ _).mpr ⟨fun h => miss (h.symm ▸ w.start_mem_support),
      a.elim (fun e => .inr e.1) (fun e => .inl e.1)⟩
  have b := span l z (Walk.cons ed w) (hw.cons miss)
  rw [Walk.length_cons] at b
  let I : Set (Fin k) := {v | v ∈ w.support}
  let G := (fromRel T.Adj).induce I
  have inj : Function.Injective (fun x : I => f x.val) :=
    fun x y m => Subtype.ext (fi _ x.property _ y.property m)
  let g : G →g fromRel A := ⟨fun x => f x.val,by
    intro x y d
    have e : (fromRel T.Adj).Adj x.val y.val := d
    refine (fromRel_adj _ _ _).mpr ⟨inj.ne d.ne,?_⟩
    rcases ((fromRel_adj _ _ _).mp e).2 with ar|ar
    · exact .inl (fa _ x.property _ y.property ar)
    exact .inr (fa _ y.property _ x.property ar)⟩
  let r := w.induce I (fun _ h => h)
  have proj : r.map (Embedding.induce I).toHom = w := by simp [r]
  have ir : r.IsPath := Walk.IsPath.of_map (proj.symm ▸ hw : (r.map (Embedding.induce I).toHom).IsPath)
  have e : (fromRel A).Adj (f p) (f z) := by
    refine (fromRel_adj _ _ _).mpr ⟨?_,a.elim (fun d => .inl d.2) (fun d => .inr d.2)⟩
    intro m
    have h := fi _ w.start_mem_support _ w.end_mem_support m
    have := Walk.length_eq_zero_iff.mpr (hw.nil_iff_eq.mpr h)
    omega
  have lr : r.length = w.length := (Walk.length_map _ _).symm.trans (congrArg Walk.length proj)
  refine ⟨f p,f z,r.map g,ir.map inj,e,?_,?_,?_⟩
  · rwa [Walk.length_map,lr]
  · rw [Walk.length_map,lr]; omega
  intro v hv
  rw [Walk.support_map] at hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact fs _ u.property

theorem resources [Fintype V] {c : ℕ} {D : Digraph V}
    (hc : ((2*k-2+c-(Mixed T).card : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (eq : fromRel A = fromRel D.Adj) (paid : Paint A C c) : Enough A T (univ \ C) := by
  intro d paint
  have v := asColor (splitColors paid paint)
  rw [eq] at v
  have := ENat.natCast_le_natCast.mp (hc.trans v)
  omega

/-- One unit of chromatic budget for every vertex with an incoming and
an outgoing arc. The exceptional set may hit the cycles anywhere. -/
theorem transversal [Fintype V] (hk : 2 ≤ k) (D : Digraph V) (tree : IsOrientedTree T)
    {c : ℕ} (hc : ((2*k-2+c-(Mixed T).card : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (paid : Paint (fun x y => x ≠ y ∧ D.Adj x y) C c)
    (safe : ¬ Fold D.Adj T (univ \ C)) :
    ContainsSubdigraph D T := by
  obtain ⟨R,o,eq,ar⟩ := orient D
  obtain ⟨u,b,g⟩ := paid
  have col : Paint R C c := ⟨u,b,fun x hx y hy e => g x hx y hy ⟨o.ne e,ar x y e⟩⟩
  have incl : ∃ f, Fits R T univ (univ \ C) f := by
    by_contra fail
    exact safe ((obstruction hk o tree (resources hc eq col) fail).mono ar)
  obtain ⟨f,_,inj,a⟩ := incl
  exact ⟨f,fun x y => inj (mem_univ x) (mem_univ y),
    fun x y e => ar _ _ (a _ (mem_univ _) _ (mem_univ _) e)⟩

/-- At the original threshold one can spend the entire mixed-vertex count. -/
theorem burrWithExceptions [Fintype V] (hk : 2 ≤ k) (D : Digraph V) (tree : IsOrientedTree T)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (paid : Paint (fun x y => x ≠ y ∧ D.Adj x y) C (Mixed T).card)
    (safe : ¬ Fold D.Adj T (univ \ C)) :
    ContainsSubdigraph D T :=
  transversal hk D tree (by simpa only [Nat.add_sub_cancel]) paid safe

theorem girthDiscount [Fintype V] {n : ℕ} (hk : 2 ≤ k) (D : Digraph V)
    (tree : IsOrientedTree T)
    (hc : ((2*k-2-(Mixed T).card : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (span : Span (fromRel T.Adj) n) (sep : Separated (fromRel D.Adj) n) :
    ContainsSubdigraph D T := by
  refine transversal (C := ∅) (c := 0) hk D tree hc clear ?_
  intro fold
  obtain ⟨x,y,w,hw,e,d,u,_⟩ := fold.longCycle span
  exact u.not_ge (sep _ _ w hw e d)

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

def Nearby (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (S : Finset V) (f : Fin k → V) : Prop :=
  Set.MapsTo f J S ∧
  (∀ z ∈ J, ∀ x ∈ J, ∀ y ∈ J, (fromRel T.Adj).Adj z x →
    (fromRel T.Adj).Adj z y → f x = f y → x = y) ∧
  ∀ x ∈ J, ∀ y ∈ J, T.Adj x y → A (f x) (f y)

theorem restoreNearby {f : Fin k → V} (o : Asym A) (tree : IsOrientedTree T) (b : Tip T p h J)
    (fit : Nearby A T J S f)
    (res : Reserve A S (Leaves T.Adj p J).card (Leaves (flip T.Adj) p J).card (f p) (f h)) :
    ∃ g, Nearby A T univ S g := by
  obtain ⟨plus,minus⟩ := res
  obtain ⟨u,um,ui⟩ := alloc plus (f p)
  obtain ⟨v,vm,vi⟩ := alloc minus (f p)
  let g := fun x => if x ∈ J then f x else if T.Adj p x then u x else v x
  have old (x) (hx : x ∈ J) : g x = f x := if_pos hx
  have pos (x) (hx : x ∉ J) (e : T.Adj p x) :
      g x = u x ∧ g x ∈ S.erase (f h) ∧ A (f p) (g x) := by
    have eq : g x = u x := by simp [g,hx,e]
    exact ⟨eq,eq.symm ▸ mem_filter.mp (um (mem_filter.mpr ⟨mem_compl.mpr hx,e⟩))⟩
  have neg (x) (hx : x ∉ J) (e : ¬T.Adj p x) :
      g x = v x ∧ g x ∈ S.erase (f h) ∧ A (g x) (f p) := by
    have eq : g x = v x := by simp [g,hx,e]
    have a := (((fromRel_adj _ _ _).mp (b.leaf x hx).1).2).resolve_left e
    exact ⟨eq,eq.symm ▸ mem_filter.mp (vm (mem_filter.mpr ⟨mem_compl.mpr hx,a⟩))⟩
  have new (x) (hx : x ∉ J) : g x ∈ S.erase (f h) := by
    by_cases e : T.Adj p x
    · exact (pos x hx e).2.1
    exact (neg x hx e).2.1
  have diff (z x y) (hx : x ∈ J) (hy : y ∉ J)
      (zx : (fromRel T.Adj).Adj z x) (zy : (fromRel T.Adj).Adj z y) (e : g x = g y) : False := by
    have := (b.leaf y hy).2 z zy.symm
    subst z
    have := b.only x hx zx
    subst x
    exact (mem_erase.mp (new y hy)).1 (e.symm.trans (old h hx))
  refine ⟨g,?_,?_,?_⟩
  · intro x _
    by_cases m : x ∈ J
    · rw [old x m]; exact fit.1 m
    exact (mem_erase.mp (new x m)).2
  · intro z _ x _ y _ zx zy eq
    by_cases hz : z ∈ J
    case neg => exact ((b.leaf z hz).2 x zx).trans ((b.leaf z hz).2 y zy).symm
    by_cases hx : x ∈ J
    · by_cases hy : y ∈ J
      · rw [old x hx, old y hy] at eq
        exact fit.2.1 z hz x hx y hy zx zy eq
      exact (diff z x y hx hy zx zy eq).elim
    by_cases hy : y ∈ J
    · exact (diff z y x hy hx zy zx eq.symm).elim
    by_cases a : T.Adj p x <;> by_cases d : T.Adj p y
    · exact ui (mem_filter.mpr ⟨mem_compl.mpr hx,a⟩)
        (mem_filter.mpr ⟨mem_compl.mpr hy,d⟩)
        ((pos x hx a).1.symm.trans (eq.trans (pos y hy d).1))
    · exact (o _ _ (pos x hx a).2.2 (eq.symm ▸ (neg y hy d).2.2)).elim
    · exact (o _ _ (pos y hy d).2.2 (eq ▸ (neg x hx a).2.2)).elim
    have e := ((fromRel_adj _ _ _).mp (b.leaf x hx).1).2.resolve_left a
    have l := ((fromRel_adj _ _ _).mp (b.leaf y hy).1).2.resolve_left d
    exact vi (mem_filter.mpr ⟨mem_compl.mpr hx,e⟩) (mem_filter.mpr ⟨mem_compl.mpr hy,l⟩)
      ((neg x hx a).1.symm.trans (eq.trans (neg y hy d).1))
  intro x _ y _ e
  have ed := (fromRel_adj _ _ _).mpr ⟨Asym.ne tree.1 e,.inl e⟩
  by_cases hx : x ∈ J
  · by_cases hy : y ∈ J
    · rw [old x hx,old y hy]
      exact fit.2.2 x hx y hy e
    have := (b.leaf y hy).2 x ed.symm
    subst x
    rw [old p hx]
    exact (pos y hy e).2.2
  have := (b.leaf x hx).2 y ed
  subst y
  rw [old p b.keep]
  exact (neg x hx (tree.1 _ _ e)).2.2

theorem reindexNearby (tree : IsOrientedTree T) (b : Trim T p J) :
    ∃ R : Digraph (Fin J.card), IsOrientedTree R ∧
      (∃ i : Fin J.card → Fin k, Function.Injective i ∧ ∀ x y, T.Adj (i x) (i y) ↔ R.Adj x y) ∧
      ((Mixed T).erase p).card ≤ (Mixed R).card ∧
      (∀ B : Finset V, (∃ f, Nearby A R univ B f) → ∃ g, Nearby A T J B g) := by
  let e := J.equivFin.symm
  let i := fun x => (e x).val
  have ii : Function.Injective i := fun _ _ a => e.injective (Subtype.ext a)
  let R : Digraph (Fin J.card) := ⟨fun x y => T.Adj (i x) (i y)⟩
  let iso : (fromRel R.Adj) ≃g ((fromRel T.Adj).induce (J : Set (Fin k))) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change (fromRel T.Adj).Adj (i x) (i y) ↔ (fromRel R.Adj).Adj x y
        simp only [fromRel_adj,ii.ne_iff]
        rfl }
  refine ⟨R,⟨fun x y => tree.1 (i x) (i y),iso.isTree_iff.mpr (b.tree tree)⟩,
    ⟨i,ii,fun _ _ => Iff.rfl⟩,?_,?_⟩
  · let u := fun x => if h : x ∈ J then e.symm ⟨x,h⟩ else e.symm ⟨p,b.keep⟩
    have ui (x) (hx : x ∈ J) : i (u x) = x := by simp [i,u,hx]
    refine card_le_card_of_injOn u (fun x hx => ?_) (fun x hx y hy a => ?_)
    · obtain ⟨mx,v,mv,w,mw,c,d⟩ := b.retain tree hx
      refine mem_filter.mpr ⟨mem_univ _,u v,u w,?_,?_⟩
      · change T.Adj (i (u v)) (i (u x))
        rwa [ui v mv,ui x mx]
      change T.Adj (i (u x)) (i (u w))
      rwa [ui x mx,ui w mw]
    exact (ui x (b.retain tree hx).1).symm.trans
      ((congrArg i a).trans (ui y (b.retain tree hy).1))
  rintro B ⟨f,sub,inj,ar⟩
  let g := fun x => if h : x ∈ J then f (e.symm ⟨x,h⟩) else f (e.symm ⟨p,b.keep⟩)
  have val (x) (hx : x ∈ J) : g x = f (e.symm ⟨x,hx⟩) := dif_pos hx
  refine ⟨g,fun x hx => ?_,?_,fun x hx y hy a => ?_⟩
  · rw [val x hx]; exact sub (mem_univ _)
  · intro z hz x hx y hy zx zy he
    rw [val x hx,val y hy] at he
    have adj (a b) (ha : a ∈ J) (hb : b ∈ J) (u : (fromRel T.Adj).Adj a b) :
        (fromRel R.Adj).Adj (e.symm ⟨a,ha⟩) (e.symm ⟨b,hb⟩) := by
      apply iso.map_rel_iff.mp
      change (fromRel T.Adj).Adj (i (e.symm ⟨a,ha⟩)) (i (e.symm ⟨b,hb⟩))
      simpa only [i,e.apply_symm_apply]
    exact congrArg Subtype.val (e.symm.injective (inj _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
      (adj _ _ hz hx zx) (adj _ _ hz hy zy) he))
  rw [val x hx,val y hy]
  apply ar _ (mem_univ _) _ (mem_univ _)
  simpa only [R,i,e.apply_symm_apply]


theorem localCopy (hk : 2 ≤ k) (o : Asym A) (tree : IsOrientedTree T)
    (big : Enough A T S) : ∃ f, Nearby A T univ S f := by
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases ok : ∃ f, Fits A T univ S f
    · obtain ⟨f,u,i,a⟩ := ok
      exact ⟨f,u,fun _ _ _ hx _ hy _ _ => i hx hy,a⟩
    obtain ⟨p,h,J,b⟩ := weighted_tip hk o tree big ok
    obtain ⟨C,_,a,col,le,strict,r⟩ := reserve_tip o tree b S
    obtain ⟨R,rt,_,m,transport⟩ := reindexNearby (A := A) tree b.toTrim
    have left := shift big b.toTrim col le strict rfl m
    obtain ⟨f,fit⟩ := transport _ (ih _ b.drop b.two rt left)
    have budget := r f fit.1 fit.2.2
    exact restoreNearby o tree b ⟨fun _ hx => (mem_sdiff.mp (fit.1 hx)).1,fit.2⟩ budget

theorem locallyInjective [Fintype V] (hk : 2 ≤ k) (D : Digraph V) (tree : IsOrientedTree T)
    (hc : ((2*k-2-(Mixed T).card : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ f : Fin k → V, (∀ a b, T.Adj a b → f a ≠ f b ∧ D.Adj (f a) (f b)) ∧
      ∀ z, Set.InjOn f ((fromRel T.Adj).neighborSet z) := by
  obtain ⟨R,o,eq,ar⟩ := orient D
  obtain ⟨f,_,inj,u⟩ := localCopy hk o tree (resources (c := 0) hc eq clear)
  exact ⟨f,fun a b e => ⟨o.ne (u _ (mem_univ _) _ (mem_univ _) e),
    ar _ _ (u _ (mem_univ _) _ (mem_univ _) e)⟩,
    fun z x hx y hy => inj z (mem_univ _) x (mem_univ _) y (mem_univ _) hx hy⟩

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3

variable {V : Type} {A : V → V → Prop} {k : ℕ} {S C K : Finset V}
variable {T : Digraph (Fin k)} {J : Finset (Fin k)} {p h : Fin k}

theorem deficit {t : ℕ} {f : Fin k → V} (o : Asym A)
    (b : Trim T p J) (cnt : t + J.card = k)
    (fit : Set.MapsTo f J (S \ C : Finset V))
    (few : ((S \ J.image f).filter (A (f p))).card < t) :
    (S.filter (A (f p))).card ≤ k-2 ∧ ((S ∩ C).filter (A (f p))).card < t := by
  have sub : S.filter (A (f p)) ⊆ (S \ J.image f).filter (A (f p)) ∪ (J.erase p).image f := by
    intro y hy
    obtain ⟨ys,e⟩ := mem_filter.mp hy
    by_cases m : y ∈ J.image f
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp m
      exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr
        ⟨fun eq => o.ne e (congrArg f eq.symm),hz⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,m⟩,e⟩)
  have ub := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (show ((J.erase p).image f).card ≤ (J.erase p).card from card_image_le) _)
  rw [card_erase_of_mem b.keep] at ub
  have := b.two
  refine ⟨by omega,lt_of_le_of_lt (card_le_card ?_) few⟩
  intro y hy
  obtain ⟨m,e⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp m).1,?_⟩,e⟩
  intro iy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp iy
  exact (mem_sdiff.mp (fit hz)).2 (mem_inter.mp m).2

theorem Critical.locked (c : Critical A T S) (b : Trim T p J)
    {x : V} (m : x ∈ Images A T J p S C) :
    ((Leaves (flip T.Adj) p J = ∅) →
      (S.filter (A x)).card ≤ k-2 ∧ k-1 ≤ (S.filter (flip A x)).card ∧
        ((S ∩ C).filter (A x)).card < k-J.card) ∧
    ((Leaves T.Adj p J = ∅) →
      (S.filter (flip A x)).card ≤ k-2 ∧ k-1 ≤ (S.filter (A x)).card ∧
        ((S ∩ C).filter (flip A x)).card < k-J.card) := by
  obtain ⟨f,fit,rfl⟩ := readImage m
  have incl : Fits A T J S f := ⟨fun _ hx => (mem_sdiff.mp (fit.1 hx)).1,fit.2⟩
  have d := c.minDegree _ (incl.1 b.keep)
  have both := b.partition c.tree
  have := b.drop
  constructor
  · intro z
    have few : ((S \ J.image f).filter (A (f p))).card < (Leaves T.Adj p J).card := by
      by_contra! u
      obtain ⟨g,ok,_⟩ := restore c.ori c.tree b incl u (by simp [z])
      exact c.fail ⟨g,ok⟩
    rw [z,card_empty, Nat.add_zero] at both
    obtain ⟨a,l⟩ := deficit c.ori b both fit.1 few
    exact ⟨a,by omega,by omega⟩
  intro z
  have few : ((S \ J.image f).filter (flip A (f p))).card < (Leaves (flip T.Adj) p J).card := by
    by_contra! u
    obtain ⟨g,ok,_⟩ := restore c.ori c.tree b incl (by simp [z]) u
    exact c.fail ⟨g,ok⟩
  rw [z,card_empty,Nat.zero_add] at both
  have eq : (S.filter (flip A (f p))).card ≤ k-2 ∧
      ((S ∩ C).filter (flip A (f p))).card < (Leaves (flip T.Adj) p J).card := by
    exact deficit (A := flip A) (T := T) (fun x y => c.ori y x) b both fit.1 few
  exact ⟨eq.1,by omega,by omega⟩

end BurrMixed


namespace BurrMixed.Example

open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

abbrev Pt := Fin 7 × Fin 2

def arc (x y : Pt) : Prop :=
  (x.1 = y.1 ∧ x.2 < y.2) ∨ y.1-x.1 = 1 ∨ y.1-x.1 = 2 ∨ y.1-x.1 = 4

def branch (x y : Fin 8) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 4 ∧ y = 3) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)) ∨
    (5 ≤ x ∧ y = 2)

abbrev host : Digraph Pt := ⟨arc⟩
abbrev tree : Digraph (Fin 8) := ⟨branch⟩

local instance : DecidableRel arc := fun _ _ => by unfold arc; infer_instance
local instance : DecidableRel branch := fun _ _ => by unfold branch; infer_instance

theorem tournament : Asym arc ∧ (∀ x y, x ≠ y → arc x y ∨ arc y x) := by
  unfold Asym
  decide

theorem chromatic : (fromRel host.Adj).chromaticNumber = 14 := by
  have eq : fromRel host.Adj = ⊤ := by
    ext x y
    exact ⟨fun a => a.ne,fun d => (fromRel_adj _ _ _).mpr ⟨d,tournament.2 _ _ d⟩⟩
  rw [eq,chromaticNumber_top]
  norm_num [Pt,Fintype.card_prod]

theorem oriented : IsOrientedTree tree := by
  have ori : ∀ x y, branch x y → ¬branch y x := by decide
  let G := fromRel branch
  have reach (x : Fin 8) : G.Reachable 2 x := by
    have arms : ∀ x : Fin 8, x = 2 ∨ G.Adj 2 x ∨
        (G.Adj 2 1 ∧ G.Adj 1 x) ∨ (G.Adj 2 3 ∧ G.Adj 3 x) := by
      unfold G
      simp only [fromRel_adj]
      decide
    rcases arms x with rfl|a|⟨a,b⟩|⟨a,b⟩
    · exact Reachable.rfl
    · exact a.reachable
    · exact a.reachable.trans b.reachable
    exact a.reachable.trans b.reachable
  refine ⟨ori,isTree_iff_connected_and_card.mpr ⟨⟨fun x y => (reach x).symm.trans (reach y)⟩,?_⟩⟩
  have sm : (∑ x, G.degree x) = 14 := by
    simp only [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,G,fromRel_adj]
    decide
  have deg := G.sum_degrees_eq_twice_card_edges
  have ed : G.edgeFinset.card + 1 = 8 := by omega
  change Nat.card G.edgeSet + 1 = Nat.card (Fin 8)
  simpa [edgeFinset,Nat.card_eq_fintype_card] using ed

theorem shape : Turn tree ∧ Long tree ∧ Mixed tree = {2} := by
  have path : Long tree := by
    apply OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3.TwoCentres.four
      oriented.2 (a := 0) (b := 1) (c := 2) (d := 3) (e := 4)
    all_goals try rw [fromRel_adj]
    all_goals decide
  refine ⟨⟨5,2,1,by change branch 5 2; decide,by change branch 2 1; decide⟩,path,?_⟩
  ext x
  simp only [Mixed,mem_filter,mem_univ,true_and,Both,mem_singleton,tree]
  revert x
  decide

def ell (b : Bool) : Fin 8 := if b then 4 else 0
def parent (b : Bool) : Fin 8 := if b then 3 else 1

def place (b : Bool) (c : Fin 7) (x : Fin 8) : Pt :=
  if x = ell b then (c,0)
  else if x = parent b then (c,1)
  else if x = 2 then (c-1,1)
  else if x = 5 then (c-1,0)
  else if x = 6 then (c-2,0)
  else if x = 7 then (c-2,1)
  else if x = 1 ∨ x = 3 then (c-4,1) else (c-4,0)

def stuck (b : Bool) (c : Fin 7) (x : Fin 8) : Pt :=
  if x = parent b then (c,0) else place b c x

set_option maxHeartbeats 2000000 in
theorem configurations :
    ∀ b c, (∀ i j, place b c i = place b c j → i = j) ∧
    (∀ i j, branch i j → arc (place b c i) (place b c j)) ∧
    (∀ i j, i ≠ ell b → j ≠ ell b → stuck b c i = stuck b c j → i = j) ∧
    (∀ i j, i ≠ ell b → j ≠ ell b → branch i j → arc (stuck b c i) (stuck b c j)) ∧
    (∀ y, arc y (stuck b c (parent b)) → ∃ i, i ≠ ell b ∧ stuck b c i = y) ∧
    place b c (ell b) = stuck b c (parent b) ∧ place b c (parent b) ≠ stuck b c (parent b) ∧
    (∀ i, place b c i = (c,1) ∨ place b c i = (c,0) ∨ arc (place b c i) (c,0)) := by
  decide

theorem witness : ∀ i j : Fin 7, ∃ c : Fin 7,
    ∀ x : Pt, (x.1 = i ∨ x.1 = j) → x.1 ≠ c ∧ ¬arc x (c,0) := by
  decide


theorem avoid {C : Finset Pt} (col : Paint arc C 2) :
    ∃ c, ∀ b i, place b c i ∉ C := by
  classical
  obtain ⟨u,b,d⟩ := col
  have existsColor (a : ℕ) : ∃ x : Pt, ∀ y ∈ C, u y = a → y = x := by
    by_cases ok : ∃ x ∈ C, u x = a
    · obtain ⟨x,hx,e⟩ := ok
      refine ⟨x,?_⟩
      intro y hy h
      by_contra ne
      rcases tournament.2 y x ne with r|r
      · exact d y hy x hx r (h.trans e.symm)
      exact d x hx y hy r (e.trans h.symm)
    exact ⟨(0,0),fun y hy h => (ok ⟨y,hy,h⟩).elim⟩
  obtain ⟨x,hx⟩ := existsColor 0
  obtain ⟨y,hy⟩ := existsColor 1
  obtain ⟨c,w⟩ := witness x.1 y.1
  refine ⟨c,?_⟩
  intro t i m
  have h := b _ m
  have l := w (place t c i) (by
    rcases (show u (place t c i) = 0 ∨ u (place t c i) = 1 by omega) with e|e
    · exact .inl (congrArg Prod.fst (hx _ m e))
    exact .inr (congrArg Prod.fst (hy _ m e)))
  rcases (configurations t c).2.2.2.2.2.2.2 i with a|a|a
  · exact l.1 (congrArg Prod.fst a)
  · exact l.1 (congrArg Prod.fst a)
  exact l.2 a

def remnant (b : Bool) := (univ : Finset (Fin 8)).erase (ell b)

theorem terminal (b : Bool) : Tip tree (parent b) 2 (remnant b) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals cases b
  all_goals try simp only [fromRel_adj]
  all_goals decide

/-- The same deletion works in both tests. A blocked copy and an extendible
one differ only at the parent in the pruned tree. -/
theorem twoEnds {C : Finset Pt} (col : Paint arc C 2) (b : Bool) :
    ∃ f g, Fits arc tree (remnant b) (univ \ C) f ∧
      (∀ y, arc y (f (parent b)) → y ∈ (remnant b).image f) ∧
      Chord arc tree (parent b) (remnant b) f ∧
      Fits arc tree univ (univ \ C) g ∧ g (ell b) = f (parent b) ∧
      g (parent b) ≠ f (parent b) ∧ ∀ i ∈ remnant b, i ≠ parent b → g i = f i := by
  obtain ⟨c,hc⟩ := avoid col
  obtain ⟨gi,ga,fi,fa,lock,move,ne,_⟩ := configurations b c
  have m (x) : place b c x ∈ univ \ C := mem_sdiff.mpr ⟨mem_univ _,hc b x⟩
  have z : ∀ i ∈ remnant b, i ≠ ell b := fun _ h => (mem_erase.mp h).1
  refine ⟨stuck b c,place b c,⟨?_,fun i hi j hj => fi _ _ (z _ hi) (z _ hj),
    fun i hi j hj => fa _ _ (z _ hi) (z _ hj)⟩,?_,?_,
    ⟨fun x _ => m x,fun _ _ _ _ => gi _ _,fun x _ y _ => ga x y⟩,move,ne,?_⟩
  · intro x _
    by_cases eq : x = parent b
    · rw [eq,← move]; exact m _
    change stuck b c x ∈ univ \ C
    simpa only [stuck,if_neg eq] using m x
  · intro y a
    obtain ⟨i,ni,e⟩ := lock y a
    exact mem_image.mpr ⟨i,mem_erase.mpr ⟨ni,mem_univ _⟩,e⟩
  · refine ⟨parent (!b),?_,?_,?_,.inr ⟨?_,ell b,?_⟩⟩
    · cases b <;> decide
    · cases b <;> decide
    · rw [fromRel_adj]; cases b <;> decide
    ·
      exact (show ∀ d c, arc (stuck d c (parent (!d))) (stuck d c (parent d))
        from by decide) b c
    · classical
      unfold Leaves
      rw [mem_filter]
      change _ ∧ branch (ell b) (parent b)
      cases b <;> decide
  intro i _ d
  simp [stuck,d]

theorem survives {C : Finset Pt} (col : Paint arc C 2) : Fold arc tree (univ \ C) := by
  obtain ⟨f,_,fit,_,ch,_⟩ := twoEnds col false
  exact ch.fold oriented (terminal false).toTrim fit

end BurrMixed.Example

/-!
# Adjacent positions for one parent on a common labeled forest
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 2026-12-18.
This partial result continues BurrMX01, commit 91256789a7e3e49674ad9d7fb886ec7223093770.
The kernel proof adapts HallColor.richardson (B789), after Richardson.
The minimum-support method builds on the locked families of HallColor.
Credit for the official statement, ancestors and external inputs is recorded above.

* images_iff_spot, One.pair, Tip.common and twins_iff are exact tests.
* Critical.extremeFocus and Focus.double force two simultaneous fresh
  predecessors and two compulsory occupants in the same witness.
* Focus.noPeel sees only arcs that admit an avoidance witness.
* Critical.freshCircuit and Critical.basinBound localize the obstruction.
No proof here that the conflict paths can always be broken. H1 remains open.
-/

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

/-- Pairwise compatibility includes the inequality even on a non-edge. -/
def Link (A : V → V → Prop) (T : Digraph (Fin k)) (i j : Fin k) (a b : V) : Prop :=
  a ≠ b ∧ (T.Adj i j → A a b) ∧ (T.Adj j i → A b a)

theorem Link.symm {i j : Fin k} (e : Link A T i j x y) : Link A T j i y x :=
  ⟨e.1.symm,e.2.2,e.2.1⟩

theorem Fits.link (d : Fits A T R S f) {i j : Fin k} (m : i ∈ R) (n : j ∈ R)
    (a : i ≠ j) : Link A T i j (f i) (f j) :=
  ⟨fun eq => a (d.2.1 m n eq),d.2.2 i m j n,d.2.2 j n i m⟩

theorem pairwiseFit (tree : IsOrientedTree T) (m : Set.MapsTo f R S)
    (lk : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Link A T i j (f i) (f j)) :
    Fits A T R S f := by
  refine ⟨m,fun i hi j hj e => ?_,fun i hi j hj e =>
    (lk i hi j hj (Asym.ne tree.1 e)).2.1 e⟩
  by_contra a
  exact (lk i hi j hj a).1 e

theorem Fits.restrict (d : Fits A T J S f) (m : R ⊆ J) : Fits A T R S f :=
  ⟨fun _ h => d.1 (m h),fun _ u _ v => d.2.1 (m u) (m v),
    fun _ u _ v => d.2.2 _ (m u) _ (m v)⟩

def Spot (A : V → V → Prop) (T : Digraph (Fin k)) (R : Finset (Fin k))
    (p : Fin k) (S : Finset V) (f : Fin k → V) (x : V) : Prop :=
  x ∈ S ∧ ∀ i ∈ R, Link A T p i x (f i)

theorem Fits.spot (d : Fits A T J S f) (m : p ∈ J) :
    Spot A T (J.erase p) p S f (f p) :=
  ⟨d.1 m,fun _ a => d.link m (mem_erase.mp a).2 (mem_erase.mp a).1.symm⟩

theorem Spot.fresh (s : Spot A T R p S f x) : x ∉ R.image f := by
  intro e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp e
  exact (s.2 i hi).1 rfl

theorem place (tree : IsOrientedTree T) (d : Fits A T (J.erase p) S f)
    (s : Spot A T (J.erase p) p S f x) :
    ∃ g, Fits A T J S g ∧ g p = x ∧ ∀ i ∈ J.erase p, g i = f i := by
  let g := fun i => if i = p then x else f i
  have a : g p = x := if_pos rfl
  have b (i) (m : i ∈ J.erase p) : g i = f i := if_neg (mem_erase.mp m).1
  refine ⟨g,pairwiseFit tree ?_ ?_,a,b⟩
  · intro i hi
    by_cases t : i = p
    · subst i; rw [a]; exact s.1
    rw [b i (mem_erase.mpr ⟨t,hi⟩)]
    exact d.1 (mem_erase.mpr ⟨t,hi⟩)
  intro i hi j hj ne
  by_cases t : i = p
  · subst i
    have m := mem_erase.mpr ⟨ne.symm,hj⟩
    rw [a,b j m]
    exact s.2 j m
  have m := mem_erase.mpr ⟨t,hi⟩
  rw [b i m]
  by_cases u : j = p
  · subst j; rw [a]; exact (s.2 i m).symm
  have n := mem_erase.mpr ⟨u,hj⟩
  rw [b j n]
  exact d.link m n ne

theorem images_iff_spot (tree : IsOrientedTree T) (m : p ∈ J) :
    x ∈ Images A T J p S C ↔ ∃ f, Fits A T (J.erase p) (S \ C) f ∧
      Spot A T (J.erase p) p S f x ∧ x ∉ C := by
  constructor
  · intro hx
    obtain ⟨f,a,rfl⟩ := readImage hx
    exact ⟨f,a.restrict (erase_subset _ _),⟨(mem_sdiff.mp (a.1 m)).1,(a.spot m).2⟩,
      (mem_sdiff.mp (a.1 m)).2⟩
  rintro ⟨f,a,s,n⟩
  have b := mem_sdiff.mpr ⟨s.1,n⟩
  obtain ⟨g,d,e,_⟩ := place tree a (x := x) ⟨b,s.2⟩
  exact mem_filter.mpr ⟨b,g,d,e⟩

/-- Exactly one leaf missing. The choice may come from any longest path. -/
structure One (T : Digraph (Fin k)) (p l : Fin k) (J : Finset (Fin k)) : Prop
    extends Trim T p J where
  cut : ∀ i, i ∉ J ↔ i = l

theorem Tip.single (b : Tip T p h I) (m : l ∉ I) : One T p l (univ.erase l) := by
  have sub : I ⊆ univ.erase l := fun i hi => mem_erase.mpr
    ⟨fun e => m (e ▸ hi),mem_univ _⟩
  have eq (i : Fin k) : i ∉ univ.erase l ↔ i = l := by simp
  refine ⟨⟨sub b.keep,?_,b.two.trans (card_le_card sub),fun i a =>
    b.leaf i (fun h => a (sub h))⟩,eq⟩
  simpa using card_lt_card (erase_ssubset (mem_univ l))

/-- The orientation of the demanded leaf as viewed from its parent. -/
def Demand (A : V → V → Prop) (T : Digraph (Fin k)) (p l : Fin k) (x y : V) :=
  (T.Adj p l ∧ A x y) ∨ (T.Adj l p ∧ A y x)

theorem One.sign (b : One T p l J) (tree : IsOrientedTree T) (A : V → V → Prop) :
    Demand A T p l = A ∨ Demand A T p l = flip A := by
  rcases ((fromRel_adj _ _ _).mp (b.leaf l ((b.cut l).mpr rfl)).1).2 with u|u
  · left; funext i j; simp [Demand,u,tree.1 _ _ u]
  right; funext i j; simp [Demand,u,tree.1 _ _ u,flip]

theorem One.finish (b : One T p l J) (tree : IsOrientedTree T) (o : Asym A)
    (d : Fits A T (J.erase p) S f) (s : Spot A T (J.erase p) p S f x)
    (m : y ∈ S) (free : y ∉ (J.erase p).image f) (a : Demand A T p l x y) :
    ∃ g, Fits A T univ S g ∧ g p = x ∧ g l = y ∧ ∀ i ∈ J.erase p, g i = f i := by
  obtain ⟨u,ok,up,old⟩ := place tree d s
  have ln := (b.cut l).mpr rfl
  have eq : (univ.erase l : Finset (Fin k)) = J := by
    ext i; simp only [mem_erase,mem_univ,and_true,← b.cut,ne_eq,not_not]
  have q : Spot A T J l S u y := by
    refine ⟨m,fun i hi => ?_⟩
    by_cases r : i = p
    · subst i; rw [up]
      rcases a with ⟨v,w⟩|⟨v,w⟩
      · exact ⟨(o.ne w).symm,fun z => (tree.1 _ _ v z).elim,fun _ => w⟩
      exact ⟨o.ne w,fun _ => w,fun z => (tree.1 _ _ v z).elim⟩
    have z := mem_erase.mpr ⟨r,hi⟩
    rw [old i z]
    exact ⟨fun e => free (mem_image.mpr ⟨i,z,e.symm⟩),
      fun e => (r ((b.leaf l ln).2 i ((fromRel_adj _ _ _).mpr
        ⟨Asym.ne tree.1 e,.inl e⟩))).elim,
      fun e => (r ((b.leaf l ln).2 i ((fromRel_adj _ _ _).mpr
        ⟨(Asym.ne tree.1 e).symm,.inr e⟩))).elim⟩
  rw [← eq] at ok q
  obtain ⟨g,fit,gl,fix⟩ := place tree ok q
  rw [eq] at fix
  exact ⟨g,fit,(fix p b.keep).trans up,gl,fun i hi =>
    (fix i (mem_erase.mp hi).2).trans (old i hi)⟩

def Twins (A : V → V → Prop) (T : Digraph (Fin k)) (R : Finset (Fin k))
    (p : Fin k) (S : Finset V) (x y : V) :=
  ∃ f, Fits A T R S f ∧ Spot A T R p S f x ∧ Spot A T R p S f y

theorem One.pair (b : One T p l J) (tree : IsOrientedTree T) (o : Asym A)
    (t : Twins A T (J.erase p) p S x y) (a : A x y) :
    ∃ g, Fits A T univ S g := by
  obtain ⟨f,d,s,r⟩ := t
  rcases ((fromRel_adj _ _ _).mp (b.leaf l ((b.cut l).mpr rfl)).1).2 with u|u
  · obtain ⟨g,ok,_⟩ := b.finish tree o d s r.1 r.fresh (.inl ⟨u,a⟩)
    exact ⟨g,ok⟩
  obtain ⟨g,ok,_⟩ := b.finish tree o d r s.1 s.fresh (.inr ⟨u,a⟩)
  exact ⟨g,ok⟩

theorem Critical.occupied (c : Critical A T S) (b : One T p l J)
    (d : Fits A T (J.erase p) S f) (s : Spot A T (J.erase p) p S f x)
    (m : y ∈ S) (a : Demand A T p l x y) : y ∈ (J.erase p).image f := by
  by_contra no
  obtain ⟨g,ok,_⟩ := b.finish c.tree c.ori d s m no a
  exact c.fail ⟨g,ok⟩

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

/-- Switching i to its value in g obliges us to switch j as well. -/
def Clash (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (f g : Fin k → V) (i j : Fin k) : Prop :=
  i ∈ J ∧ j ∈ J ∧ i ≠ j ∧ ¬ Link A T i j (g i) (f j)

noncomputable def Blend (f g : Fin k → V) (P : Fin k → Prop) (i : Fin k) :=
  if P i then g i else f i

def ClosedOn (r : Fin k → Fin k → Prop) (P : Fin k → Prop) :=
  ∀ i j, r i j → P i → P j

theorem blend_iff (tree : IsOrientedTree T) (a : Fits A T J S f) (b : Fits A T J S g)
    (P : Fin k → Prop) :
    Fits A T J S (Blend f g P) ↔ ClosedOn (Clash A T J f g) P := by
  constructor
  · intro d i j e u
    by_contra n
    have l := d.link e.1 e.2.1 e.2.2.1
    exact e.2.2.2 (by simpa [Blend,u,n] using l)
  intro cl
  apply pairwiseFit tree
  · intro i hi
    by_cases h : P i
    · simpa [Blend,h] using (show g i ∈ S from b.1 hi)
    simpa [Blend,h] using (show f i ∈ S from a.1 hi)
  have cross (i) (m : i ∈ J) (j) (n : j ∈ J) (ne : i ≠ j) (hi : P i) (hj : ¬P j) :
      Link A T i j (g i) (f j) := by
    by_contra fail
    exact hj (cl i j ⟨m,n,ne,fail⟩ hi)
  intro i m j n ne
  by_cases u : P i <;> by_cases v : P j <;> simp only [Blend,if_pos,u,v]
  · exact b.link m n ne
  · exact cross i m j n ne u v
  · exact (cross j n i m ne.symm v u).symm
  exact a.link m n ne

/-- Reachability with no intermediate visit to p. -/
def PathBack (r : Fin k → Fin k → Prop) (p i : Fin k) :=
  Relation.ReflTransGen (fun a b => r a b ∧ a ≠ p) i p

/-- A single predicate chooses all roles except the parent. The two
placements may differ only at p. -/
def Joint (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (p : Fin k) (S : Finset V) (f g : Fin k → V) :=
  ∃ P : Fin k → Prop, ¬P p ∧ Fits A T J S (Blend f g P) ∧
    Fits A T J S (Blend f g (fun i => i = p ∨ P i))

theorem joint_iff (tree : IsOrientedTree T) (a : Fits A T J S f) (b : Fits A T J S g) :
    Joint A T J p S f g ↔
    ¬ ∃ i, Clash A T J f g p i ∧ PathBack (Clash A T J f g) p i := by
  let r := Clash A T J f g
  constructor
  · rintro ⟨P,h,d,e⟩ ⟨i,pi,back⟩
    have cl := (blend_iff tree a b _).mp d
    have t := (blend_iff tree a b _).mp e p i pi (.inl rfl)
    have start := t.resolve_left pi.2.2.1.symm
    have reach {j} (v : Relation.ReflTransGen (fun u w => r u w ∧ u ≠ p) i j) : P j := by
      induction v with
      | refl => exact start
      | tail _ z ih => exact cl _ _ z.1 ih
    exact h (reach back)
  intro no
  let P := fun i => ¬ PathBack r p i
  have pp : ¬P p := fun m => m .refl
  have good : ClosedOn r P := by
    intro i j e u v
    exact u (Relation.ReflTransGen.head ⟨e,fun a => pp (a ▸ u)⟩ v)
  refine ⟨P,pp,(blend_iff tree a b _).mpr good,(blend_iff tree a b _).mpr ?_⟩
  rintro i j e (rfl|u)
  · exact .inr (fun v => no ⟨j,e,v⟩)
  exact .inr (good _ _ e u)

theorem Joint.twins (m : p ∈ J) (d : Joint A T J p S f g) :
    Twins A T (J.erase p) p S (f p) (g p) := by
  obtain ⟨P,h,a,b⟩ := d
  refine ⟨_,a.restrict (erase_subset _ _),?_,?_⟩
  · simpa only [Blend,if_neg h] using a.spot m
  have s := b.spot m
  refine ⟨by simpa [Blend] using s.1,fun i hi => ?_⟩
  simpa [Blend,(mem_erase.mp hi).1] using s.2 i hi

/-- Among the retained roles the only path needed starts at the actual
occupant. It cannot be replaced by an unrelated cycle through p. -/
theorem Critical.returnOfOccupant (c : Critical A T S) (cut : One T p l J)
    (a : Fits A T J S f) (b : Fits A T J S g)
    (edge : Demand A T p l (f p) (g p)) :
    ∃ i, f i = g p ∧ Clash A T J f g p i ∧ PathBack (Clash A T J f g) p i := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp (c.occupied cut (a.restrict (erase_subset _ _))
    (a.spot cut.keep) (b.1 cut.keep) edge)
  have pi : Clash A T J f g p i :=
    ⟨cut.keep,(mem_erase.mp hi).2,(mem_erase.mp hi).1.symm,fun s => s.1 eq.symm⟩
  refine ⟨i,eq,pi,?_⟩
  by_contra no
  let P := fun j => ¬ PathBack (Clash A T J f g) p j
  have h : ¬P p := fun m => m .refl
  have d : Fits A T J S (Blend f g P) := by
    apply (blend_iff c.tree a b P).mpr
    intro u v e s t
    exact s (Relation.ReflTransGen.head ⟨e,fun a => h (a ▸ s)⟩ t)
  have e : Blend f g P p = f p := if_neg h
  rw [← e] at edge
  obtain ⟨j,hj,q⟩ := mem_image.mp (c.occupied cut (d.restrict (erase_subset _ _))
    (d.spot cut.keep) (b.1 cut.keep) edge)
  by_cases m : P j
  · rw [show Blend f g P j = g j from if_pos m] at q
    exact (mem_erase.mp hj).1 (b.2.1 (mem_erase.mp hj).2 cut.keep q)
  rw [show Blend f g P j = f j from if_neg m] at q
  have ji := a.2.1 (mem_erase.mp hj).2 (mem_erase.mp hi).2 (q.trans eq.symm)
  exact m (ji.symm ▸ (show P i from no))

noncomputable def Diff (J : Finset (Fin k)) (f g : Fin k → V) :=
  J.filter fun i => f i ≠ g i

theorem Clash.ends {i j : Fin k} (a : Fits A T J S f) (b : Fits A T J S g)
    (e : Clash A T J f g i j) : i ∈ Diff J f g ∧ j ∈ Diff J f g := by
  obtain ⟨m,n,u,v⟩ := e
  exact ⟨mem_filter.mpr ⟨m,fun q => v (q ▸ a.link m n u)⟩,
    mem_filter.mpr ⟨n,fun q => v (q.symm ▸ b.link m n u)⟩⟩

def Nearest (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k)) (p : Fin k)
    (S : Finset V) (f g : Fin k → V) :=
  ∀ u v, Fits A T J S u → Fits A T J S v → u p = f p → v p = g p →
    (Diff J f g).card ≤ (Diff J u v).card

theorem nearestExists (a : Fits A T J S f) (b : Fits A T J S g) (p : Fin k) :
    ∃ u v, Fits A T J S u ∧ Fits A T J S v ∧ u p = f p ∧ v p = g p ∧
      Nearest A T J p S u v := by
  let R := fun n => ∃ u v, Fits A T J S u ∧ Fits A T J S v ∧
    u p = f p ∧ v p = g p ∧ (Diff J u v).card = n
  have ex : ∃ n, R n := ⟨_,f,g,a,b,rfl,rfl,rfl⟩
  obtain ⟨u,v,d,e,s,t,o⟩ := Nat.find_spec ex
  refine ⟨u,v,d,e,s,t,fun i j hi hj r q => ?_⟩
  rw [o]
  exact Nat.find_min' ex ⟨i,j,hi,hj,r.trans s,q.trans t,rfl⟩

/-- Minimization for a prescribed adjacent pair is sufficient. All differing
roles, including p, belong to one strongly connected component. -/
theorem Nearest.strong (tree : IsOrientedTree T) (a : Fits A T J S f) (b : Fits A T J S g)
    (best : Nearest A T J p S f g) {i j : Fin k} (m : i ∈ Diff J f g) (n : j ∈ Diff J f g) :
    Relation.ReflTransGen (Clash A T J f g) i j := by
  let P := fun u => Relation.ReflTransGen (Clash A T J f g) i u
  have t : P i := .refl
  have cert := (blend_iff tree a b P).mpr (fun _ _ e r => .tail r e)
  by_contra no
  have q : ¬ P j := no
  by_cases h : P p
  · have z := best _ _ a cert rfl (if_pos h)
    refine (card_lt_card (show Diff J f (Blend f g P) ⊂ Diff J f g from
      ⟨?_,fun w => ?_⟩)).not_ge z
    · intro v hv
      obtain ⟨u,w⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨u,fun e => w (by simp [Blend,← e])⟩
    exact (mem_filter.mp (w n)).2 (if_neg q).symm
  have z := best _ _ cert b (if_neg h) rfl
  refine (card_lt_card (show Diff J (Blend f g P) g ⊂ Diff J f g from
    ⟨?_,fun w => ?_⟩)).not_ge z
  · intro v hv
    obtain ⟨u,w⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨u,fun e => w (by simp [Blend,e])⟩
  exact (mem_filter.mp (w m)).2 (if_pos t)

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

def HitsAt (T : Digraph (Fin k)) (J : Finset (Fin k)) (p : Fin k)
    (A : V → V → Prop) (S C : Finset V) (x : V) :=
  ∀ f, Fits A T J S f → f p = x → ∃ i ∈ J, f i ∈ C

def Screened (T : Digraph (Fin k)) (J : Finset (Fin k)) (p : Fin k)
    (A : V → V → Prop) (S U : Finset V) :=
  ∃ C ⊆ U, Paint A C 2 ∧ ∀ x ∈ U, HitsAt T J p A S C x

noncomputable def Active (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (p : Fin k) (S : Finset V) := Images A T J p S ∅

theorem mem_active : x ∈ Active A T J p S ↔
    x ∈ S ∧ ∃ f, Fits A T J S f ∧ f p = x := by
  simp only [Active,Images,sdiff_empty,mem_filter]

theorem Critical.uncovered (c : Critical A T S) (cut : One T p l J) (col : Paint A C 2) :
    ∃ x ∈ Active A T J p S, ¬ HitsAt T J p A S C x := by
  have ex : (Images A T J p S C).Nonempty := by
    by_contra no
    have e := not_nonempty_iff_eq_empty.mp no
    have v := pressure c.tree cut.toTrim c.big c.low col (d := 0) (by rw [e];exact clear)
    have := cut.drop
    omega
  obtain ⟨x,h⟩ := ex
  obtain ⟨f,d,rfl⟩ := readImage h
  have a : Fits A T J S f := ⟨fun _ hi => (mem_sdiff.mp (d.1 hi)).1,d.2⟩
  refine ⟨_,mem_active.mpr ⟨a.1 cut.keep,f,a,rfl⟩,fun hit => ?_⟩
  obtain ⟨i,hi,m⟩ := hit f a rfl
  exact (mem_sdiff.mp (d.1 hi)).2 m

structure Focus (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (p : Fin k) (S U : Finset V) : Prop where
  sub : U ⊆ Active A T J p S
  fail : ¬ Screened T J p A S U
  less : ∀ B ⊂ U, Screened T J p A S B

theorem Critical.focus (c : Critical A T S) (cut : One T p l J) :
    ∃ U, Focus A T J p S U := by
  let F := Active A T J p S
  let B := F.powerset.filter fun W => ¬Screened T J p A S W
  have m : F ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,?_⟩
    rintro ⟨C,_,col,h⟩
    obtain ⟨x,t,z⟩ := c.uncovered cut col
    exact z (h x t)
  obtain ⟨U,u,opt⟩ := exists_min_image B Finset.card ⟨_,m⟩
  have sub := mem_powerset.mp (mem_filter.mp u).1
  refine ⟨U,sub,(mem_filter.mp u).2,fun W h => ?_⟩
  by_contra no
  exact (card_lt_card h).not_ge (opt W (mem_filter.mpr
    ⟨mem_powerset.mpr (h.1.trans sub),no⟩))

theorem Focus.nonempty (s : Focus A T J p S U) : U.Nonempty := by
  by_contra no
  exact s.fail ⟨∅,empty_subset _,clear,fun x h => (no ⟨x,h⟩).elim⟩

theorem Focus.inside (s : Focus A T J p S U) : U ⊆ S :=
  fun _ m => (mem_active.mp (s.sub m)).1

theorem enlarging (o : Asym A) (m : x ∈ U) (sub : C ⊆ U) (col : Paint A C 2)
    (fail : ¬Screened T J p A S U)
    (hit : ∀ y ∈ U, HitsAt T J p A S (insert x C) y) :
    2 ≤ (C.filter fun z => A x z ∨ A z x).card := by
  exact palette o col (fun a => fail ⟨_,insert_subset m sub,a,hit⟩) (fun _ _ => id)

theorem One.relative (b : One T p l J) (tree : IsOrientedTree T)
    (adj : A x y ∨ A y x) : Demand A T p l x y ∨ Demand A T p l y x := by
  rcases b.sign tree A with e|e <;> rw [e]
  · exact adj
  exact adj.symm

theorem Critical.hits (c : Critical A T S) (b : One T p l J) (m : y ∈ S)
    (e : Demand A T p l x y) : HitsAt T J p A S {y} x := by
  rintro f d rfl
  obtain ⟨i,hi,a⟩ := mem_image.mp (c.occupied b (d.restrict (erase_subset _ _))
    (d.spot b.keep) m e)
  exact ⟨i,(mem_erase.mp hi).2,mem_singleton.mpr a⟩

noncomputable def FreshIn (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (p l : Fin k) (U : Finset V) (f : Fin k → V) :=
  (U \ J.image f).filter fun y => Demand A T p l y (f p)

noncomputable def StrictOut (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (p l : Fin k) (S U : Finset V) (x : V) :=
  U.filter fun y => Demand A T p l x y ∧ ¬ HitsAt T J p A S {x} y

/-- A single actual copy avoids both incoming positions at once. -/
theorem Focus.fresh (s : Focus A T J p S U) (c : Critical A T S) (b : One T p l J)
    (m : x ∈ U) : ∃ f, Fits A T J S f ∧ f p = x ∧ 2 ≤ (FreshIn A T J p l U f).card := by
  obtain ⟨C,w,col,hit⟩ := s.less _ (erase_ssubset m)
  have sub := w.trans (erase_subset _ _)
  have h : ¬HitsAt T J p A S C x := by
    intro v
    apply s.fail
    refine ⟨C,sub,col,fun z hz => ?_⟩
    by_cases a : z = x
    · exact a.symm ▸ v
    exact hit z (mem_erase.mpr ⟨a,hz⟩)
  unfold HitsAt at h
  push Not at h
  obtain ⟨f,d,rfl,no⟩ := h
  have n := enlarging c.ori m sub col s.fail (by
    intro y hy g e a
    by_cases t : y = f p
    · exact ⟨p,b.keep,mem_insert.mpr (.inl (a.trans t))⟩
    obtain ⟨i,hi,u⟩ := hit y (mem_erase.mpr ⟨t,hy⟩) g e a
    exact ⟨i,hi,mem_insert_of_mem u⟩)
  refine ⟨f,d,rfl,n.trans (card_le_card ?_)⟩
  intro y hy
  obtain ⟨v,u⟩ := mem_filter.mp hy
  have free : y ∉ J.image f := by
    intro a
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    exact no i hi v
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub v,free⟩,?_⟩
  apply (b.relative c.tree u).resolve_left
  intro e
  obtain ⟨i,hi,z⟩ := c.hits b (s.inside (sub v)) e f d rfl
  exact free (mem_image.mpr ⟨i,hi,mem_singleton.mp z⟩)

/-- Throw away all labels whose witnesses already have to meet {x}.
The smaller family still forces both colors on neighbors of x. -/
theorem Focus.out (s : Focus A T J p S U) (c : Critical A T S) (b : One T p l J)
    (m : x ∈ U) : 2 ≤ (StrictOut A T J p l S U x).card := by
  let Z := U.filter fun y => ¬HitsAt T J p A S {x} y
  have lt : Z ⊂ U := ⟨filter_subset _ _,fun q =>
    (mem_filter.mp (q m)).2 (by rintro f _ rfl; exact ⟨p,b.keep,mem_singleton.mpr rfl⟩)⟩
  obtain ⟨C,w,col,hit⟩ := s.less Z lt
  have n := enlarging c.ori m (w.trans lt.1) col s.fail (by
    intro y hy g e a
    by_cases t : HitsAt T J p A S {x} y
    · obtain ⟨i,hi,u⟩ := t g e a
      exact ⟨i,hi,mem_insert.mpr (.inl (mem_singleton.mp u))⟩
    obtain ⟨i,hi,u⟩ := hit y (mem_filter.mpr ⟨hy,t⟩) g e a
    exact ⟨i,hi,mem_insert_of_mem u⟩)
  refine n.trans (card_le_card ?_)
  intro y hy
  obtain ⟨v,u⟩ := mem_filter.mp hy
  obtain ⟨a,z⟩ := mem_filter.mp (w v)
  exact mem_filter.mpr ⟨a,(b.relative c.tree u).resolve_right
    (fun e => z (c.hits b (s.inside m) e)),z⟩

-- Richardson’s kernel argument adapted from B789, HallColor by @rafajero.
def Absorbs (A : V → V → Prop) (K C : Finset V) : Prop :=
  ∀ x ∈ K, x ∉ C → ∃ y ∈ C, A x y
def Stable {α : Type} (E : α → α → Prop) (U : Finset α) :=
  ∀ i ∈ U, ∀ j ∈ U, ¬ E i j
def Kernel (A : V → V → Prop) (U D : Finset V) : Prop :=
  D ⊆ U ∧ Stable A D ∧ Absorbs A U D

/-- A walk of prescribed parity, with every vertex inside U. -/
inductive ParWalk (A : V → V → Prop) (U : Finset V) : V → V → Bool → Prop where
  | nil {x : V} : x ∈ U → ParWalk A U x x false
  | cons {x y z : V} {b : Bool} : x ∈ U → A x y → ParWalk A U y z b → ParWalk A U x z (!b)

def OddReturn (A : V → V → Prop) (U : Finset V) := ∃ x, ParWalk A U x x true

theorem walkSub {x y : V} {b : Bool} (w : ParWalk A U x y b) (s : U ⊆ K) :
    ParWalk A K x y b := by
  induction w with
  | nil h => exact .nil (s h)
  | cons h a _ ih => exact .cons (s h) a ih

theorem joinParity {x y z : V} {a b : Bool} (w : ParWalk A U x y a)
    (v : ParWalk A U y z b) : ParWalk A U x z (a ^^ b) := by
  induction w with
  | nil => simpa using v
  | @cons x y t d h e _ ih =>
    have eq : ((!d) ^^ b) = !(d ^^ b) := by cases d <;> cases b <;> rfl
    rw [eq]
    exact .cons h e (ih v)

theorem extendKernel (s : U ⊆ K) (closed : ∀ x ∈ U, ∀ y ∈ K, A x y → y ∈ U)
    (ker : Kernel A U C) (rest : ∀ D ⊂ K, ∃ B, Kernel A D B)
    (ne : U.Nonempty) : ∃ B, Kernel A K B := by
  let D := K.filter fun y => y ∉ U ∧ ∀ c ∈ C, ¬ A y c
  obtain ⟨x,hx⟩ := ne
  have lt : D ⊂ K := ⟨filter_subset _ _,fun h => (mem_filter.mp (h (s hx))).2.1 hx⟩
  obtain ⟨B,m,stable,absorb⟩ := rest D lt
  refine ⟨C ∪ B,union_subset (ker.1.trans s) (m.trans lt.1),?_,?_⟩
  · intro i hi j hj e
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact ker.2.1 i a j b e
    · exact (mem_filter.mp (m b)).2.1 (closed _ (ker.1 a) _ (lt.1 (m b)) e)
    · exact (mem_filter.mp (m a)).2.2 j b e
    exact stable i a j b e
  intro i hi n
  by_cases has : ∃ c ∈ C, A i c
  · obtain ⟨c,h,e⟩ := has
    exact ⟨c,mem_union_left _ h,e⟩
  have out : i ∉ U := fun u => has (ker.2.2 i u (fun h => n (mem_union_left _ h)))
  obtain ⟨j,t,e⟩ := absorb i (mem_filter.mpr ⟨hi,out,fun c hc a => has ⟨c,hc,a⟩⟩)
    (fun h => n (mem_union_right _ h))
  exact ⟨j,mem_union_right _ t,e⟩

/-- Richardson via a terminal component of minimum forward reach. -/
theorem richardson (no : ¬ OddReturn A K) : ∃ D, Kernel A K D := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    have smaller (D : Finset V) (lt : D ⊂ K) : ∃ B, Kernel A D B :=
      ih D lt (by rintro ⟨x,w⟩;exact no ⟨x,walkSub w lt.1⟩)
    by_cases ne : K.Nonempty
    · let R (x : V) := K.filter fun y => ∃ b, ParWalk A K x y b
      have self (x : V) (hx : x ∈ K) : x ∈ R x :=
        mem_filter.mpr ⟨hx,false,.nil hx⟩
      have sub (x y : V) (h : y ∈ R x) : R y ⊆ R x := by
        obtain ⟨_,b,w⟩ := mem_filter.mp h
        intro z hz
        obtain ⟨m,c,t⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨m,_,joinParity w t⟩
      obtain ⟨x,hx,minimal⟩ := exists_min_image K (fun z => (R z).card) ne
      have s : R x ⊆ K := filter_subset _ _
      have back (y : V) (hy : y ∈ R x) : ∃ b, ParWalk A K y x b := by
        have e := eq_of_subset_of_card_le (sub x y hy) (minimal y (s hy))
        exact (mem_filter.mp (show x ∈ R y by rw [e];exact self _ hx)).2
      have cl (y : V) (hy : y ∈ R x) (z : V) (hz : z ∈ K) (e : A y z) : z ∈ R x :=
        sub x y hy (mem_filter.mpr ⟨hz,true,.cons (s hy) e (.nil hz)⟩)
      let C := (R x).filter fun y => ParWalk A K y x false
      refine extendKernel s cl (C := C) ⟨filter_subset _ _,?_,?_⟩ smaller ⟨x,self x hx⟩
      · intro y hy z hz e
        obtain ⟨m,w⟩ := mem_filter.mp hy
        obtain ⟨_,b,v⟩ := mem_filter.mp m
        have t := (mem_filter.mp hz).2
        cases b
        · exact no ⟨x,joinParity v (show ParWalk A K y x true from .cons (s m) e t)⟩
        exact no ⟨x,joinParity v w⟩
      intro y hy n
      obtain ⟨b,w⟩ := back y hy
      cases b
      · exact (n (mem_filter.mpr ⟨hy,w⟩)).elim
      generalize hb : true = a at w
      cases w with
      | nil => contradiction
      | @cons _ z _ c _ e t =>
        cases c <;> try contradiction
        have hz : z ∈ K := by generalize ht : false = a at t;cases t <;> assumption
        exact ⟨z,mem_filter.mpr ⟨cl y hy z hz e,t⟩,e⟩
    exact ⟨∅,empty_subset _,by simp [Stable],fun x h => (ne ⟨x,h⟩).elim⟩
theorem oddColor (w : OddReturn A K) : ¬ Paint A K 2 := by
  rintro ⟨f,b,e⟩
  have alt (i j : V) (a : Bool) (h : ParWalk A K i j a) :
      i ∈ K ∧ j ∈ K ∧ (f i = f j ↔ a = false) := by
    induction h with
    | nil m => exact ⟨m,m,by simp⟩
    | @cons i j z c m t h ih =>
      have ne := e i m j ih.1 t
      have bi := b i m
      have bj := b j ih.1
      have bz := b z ih.2.1
      have eq := ih.2.2
      refine ⟨m,ih.2.1,?_⟩
      cases c <;> simp at eq ⊢ <;> omega
  obtain ⟨i,h⟩ := w
  have bad := (alt i i true h).2.2.mp rfl
  contradiction

theorem Stable.one (a : Stable A C) : Paint A C 1 :=
  ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ i _ j e => (a _ i _ j e).elim⟩

theorem Focus.oddSplit (s : Focus A T J p S U) (c : Critical A T S) (b : One T p l J)
    (B : Finset V) (sub : B ⊆ U) :
    OddReturn (Demand A T p l) B ∨ OddReturn (Demand A T p l) (U \ B) := by
  by_contra! no
  obtain ⟨D,d,t,v⟩ := richardson no.1
  obtain ⟨H,h,u,w⟩ := richardson no.2
  have stable {Z : Finset V} (z : Stable (Demand A T p l) Z) : Stable A Z := by
    intro i m j n e
    rcases b.relative c.tree (.inl e) with a|a
    · exact z _ m _ n a
    exact z _ n _ m a
  have ds := d.trans sub
  have hs := h.trans (sdiff_subset : U \ B ⊆ U)
  apply s.fail
  have right : (D ∪ H) \ D ⊆ H := by
    intro i m
    exact (mem_union.mp (mem_sdiff.mp m).1).resolve_left (mem_sdiff.mp m).2
  have col : Paint A (D ∪ H) 2 := splitColors (stable t).one ((stable u).one.mono right le_rfl)
  refine ⟨_,union_subset ds hs,col,fun x hx f a r => ?_⟩
  by_cases m : x ∈ D ∪ H
  · exact ⟨p,b.keep,r.symm ▸ m⟩
  have step : ∃ y ∈ D ∪ H, Demand A T p l x y := by
    by_cases t : x ∈ B
    · obtain ⟨y,z,e⟩ := v x t (fun r => m (mem_union_left _ r))
      exact ⟨y,mem_union_left _ z,e⟩
    obtain ⟨y,z,e⟩ := w x (mem_sdiff.mpr ⟨hx,t⟩) (fun r => m (mem_union_right _ r))
    exact ⟨y,mem_union_right _ z,e⟩
  obtain ⟨y,z,e⟩ := step
  obtain ⟨i,hi,eq⟩ := c.hits b (s.inside (union_subset ds hs z)) e f a r
  exact ⟨i,hi,(mem_singleton.mp eq).symm ▸ z⟩

theorem Focus.five (s : Focus A T J p S U) (c : Critical A T S) (b : One T p l J) :
    ¬ Paint A U 4 := by
  rintro ⟨r,u,e⟩
  let B := U.filter fun i => r i < 2
  have rel {V' : Finset V} (m : Paint A V' 2) : Paint (Demand A T p l) V' 2 := by
    rcases b.sign c.tree A with t|t <;> rw [t]
    · exact m
    exact m.rev
  rcases s.oddSplit c b B (filter_subset _ _) with w|w
  · exact oddColor w (rel ⟨r,fun _ m => (mem_filter.mp m).2,fun _ m _ n =>
      e _ (mem_filter.mp m).1 _ (mem_filter.mp n).1⟩)
  apply oddColor w
  apply rel
  refine ⟨fun x => r x - 2,fun i m => ?_,fun i m j n a => ?_⟩
  · dsimp only
    have := u i (mem_sdiff.mp m).1
    omega
  have lo {i} (m : i ∈ U \ B) : 2 ≤ r i :=
    le_of_not_gt fun a => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,a⟩)
  have := e i (mem_sdiff.mp m).1 j (mem_sdiff.mp n).1 a
  have := lo m
  have := lo n
  dsimp only
  omega

theorem Critical.five (c : Critical A T S) (b : One T p l J) :
    ¬Paint A (Images A T J p S ∅) 4 := by
  obtain ⟨_,s⟩ := c.focus b
  exact fun d => s.five c b (d.mono s.sub le_rfl)

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

/-- Leaf roles still present after removing just l. -/
noncomputable def Sibs (r : Fin k → Fin k → Prop) (p l : Fin k) (I : Finset (Fin k)) :=
  (Leaves r p I).erase l

noncomputable def Pool (A : V → V → Prop) (S : Finset V) (K : Finset (Fin k))
    (g : Fin k → V) (x y : V) :=
  (S \ (K.image g ∪ {x,y})).filter fun z => A x z ∧ A y z

def WithCore (A : V → V → Prop) (T : Digraph (Fin k)) (p l : Fin k)
    (I : Finset (Fin k)) (S : Finset V) (g : Fin k → V) (x y : V) :=
  ∃ f, Fits A T ((univ.erase l).erase p) S f ∧
    Spot A T ((univ.erase l).erase p) p S f x ∧
    Spot A T ((univ.erase l).erase p) p S f y ∧ ∀ i ∈ I.erase p, f i = g i

theorem Tip.coreSpot (b : Tip T p h I) (tree : IsOrientedTree T) :
    Spot A T (I.erase p) p S g x ↔
      x ∈ S ∧ x ∉ (I.erase p).image g ∧ Link A T p h x (g h) := by
  constructor
  · intro s
    exact ⟨s.1,s.fresh,s.2 h (mem_erase.mpr ⟨b.edge.ne.symm,b.next⟩)⟩
  rintro ⟨m,t,e⟩
  refine ⟨m,fun i hi => ⟨fun u => t (mem_image.mpr ⟨i,hi,u.symm⟩),?_,?_⟩⟩
  · intro v
    have r := b.only i (mem_erase.mp hi).2 ((fromRel_adj _ _ _).mpr
      ⟨Asym.ne tree.1 v,.inl v⟩)
    subst i
    exact e.2.1 v
  intro v
  have r := b.only i (mem_erase.mp hi).2 ((fromRel_adj _ _ _).mpr
    ⟨(Asym.ne tree.1 v).symm,.inr v⟩)
  subst i
  exact e.2.2 v

theorem Tip.common (b : Tip T p h I) (m : l ∉ I)
    (tree : IsOrientedTree T) (o : Asym A) (d : Fits A T (I.erase p) S g)
    (s : Spot A T (I.erase p) p S g x) (t : Spot A T (I.erase p) p S g y) :
    WithCore A T p l I S g x y ↔
      (Sibs T.Adj p l I).card ≤ (Pool A S (I.erase p) g x y).card ∧
      (Sibs (flip T.Adj) p l I).card ≤ (Pool (flip A) S (I.erase p) g x y).card := by
  let R := (univ.erase l).erase p
  let K := I.erase p
  have sub : K ⊆ R := by
    intro i z
    obtain ⟨w,q⟩ := mem_erase.mp z
    exact mem_erase.mpr ⟨w,mem_erase.mpr ⟨fun e => m (e ▸ q),mem_univ _⟩⟩
  have role {i} (a : i ∈ R) (w : i ∉ K) : i ∉ I :=
    fun r => w (mem_erase.mpr ⟨(mem_erase.mp a).1,r⟩)
  constructor
  · rintro ⟨f,a,u,v,z⟩
    have avail (i) (hi : i ∈ R) (off : i ∉ I) :
        f i ∈ S \ (K.image g ∪ {x,y}) := by
      refine mem_sdiff.mpr ⟨a.1 hi,?_⟩
      simp only [mem_union,mem_insert,mem_singleton]
      rintro (q|q|q)
      · obtain ⟨j,hj,e⟩ := mem_image.mp q
        exact off (a.2.1 (sub hj) hi ((z j hj).trans e) ▸ (mem_erase.mp hj).2)
      · exact (u.2 i hi).1 q.symm
      exact (v.2 i hi).1 q.symm
    have incl {r : Fin k → Fin k → Prop} : Sibs r p l I ⊆ R := by
      intro i hi
      obtain ⟨q,e⟩ := mem_erase.mp hi
      have o := mem_compl.mp (mem_filter.mp e).1
      exact mem_erase.mpr ⟨fun a => o (a.symm ▸ b.keep),
        mem_erase.mpr ⟨q,mem_univ _⟩⟩
    constructor
    · apply card_le_card_of_injOn f _ (fun _ q _ r => a.2.1 (incl q) (incl r))
      intro i hi
      obtain ⟨j,e⟩ := mem_filter.mp (mem_erase.mp hi).2
      exact mem_filter.mpr ⟨avail i (incl hi) (mem_compl.mp j),
        (u.2 i (incl hi)).2.1 e,(v.2 i (incl hi)).2.1 e⟩
    apply card_le_card_of_injOn f _ (fun _ q _ r => a.2.1 (incl q) (incl r))
    intro i hi
    obtain ⟨j,e⟩ := mem_filter.mp (mem_erase.mp hi).2
    exact mem_filter.mpr ⟨avail i (incl hi) (mem_compl.mp j),
      (u.2 i (incl hi)).2.2 e,(v.2 i (incl hi)).2.2 e⟩
  rintro ⟨plus,minus⟩
  obtain ⟨u,um,ui⟩ := alloc plus x
  obtain ⟨v,vm,vi⟩ := alloc minus y
  let f := fun i => if i ∈ K then g i else if T.Adj p i then u i else v i
  have old (i) (a : i ∈ K) : f i = g i := if_pos a
  have leaf (i) (a : i ∈ R) (w : i ∉ K) := b.leaf i (role a w)
  have useSib {r : Fin k → Fin k → Prop} {i} (a : i ∈ R) (w : i ∉ K)
      (e : r p i) : i ∈ Sibs r p l I :=
    mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp a).2).1,
      mem_filter.mpr ⟨mem_compl.mpr (role a w),e⟩⟩
  have neg {i} (a : i ∈ R) (w : i ∉ K) (e : ¬T.Adj p i) : T.Adj i p :=
    ((fromRel_adj _ _ _).mp (leaf i a w).1).2.resolve_left e
  have pos {i} (a : i ∈ R) (w : i ∉ K) (e : T.Adj p i) :
      f i = u i ∧ f i ∈ Pool A S K g x y := by
    have eq : f i = u i := by simp [f,w,e]
    exact ⟨eq,eq.symm ▸ um (useSib a w e)⟩
  have rev {i} (a : i ∈ R) (w : i ∉ K) (e : ¬T.Adj p i) :
      f i = v i ∧ f i ∈ Pool (flip A) S K g x y := by
    have eq : f i = v i := by simp [f,w,e]
    exact ⟨eq,eq.symm ▸ vm (useSib (r := flip T.Adj) a w (neg a w e))⟩
  have options {i} (a : i ∈ R) (w : i ∉ K) :
      f i ∈ S \ (K.image g ∪ {x,y}) ∧
      (T.Adj p i → A x (f i) ∧ A y (f i)) ∧ (T.Adj i p → A (f i) x ∧ A (f i) y) := by
    by_cases e : T.Adj p i
    · obtain ⟨j,r⟩ := mem_filter.mp (pos a w e).2
      exact ⟨j,fun _ => r,fun z => (tree.1 _ _ e z).elim⟩
    obtain ⟨j,r⟩ := mem_filter.mp (rev a w e).2
    exact ⟨j,fun z => (e z).elim,fun _ => r⟩
  have diff {i j} (a : i ∈ K) (n : j ∈ R) (w : j ∉ K) (e : f i = f j) : False :=
    (mem_sdiff.mp (options n w).1).2
      (mem_union_left _ (mem_image.mpr ⟨i,a,(old i a).symm.trans e⟩))
  have links (i) (a : i ∈ R) : Link A T p i x (f i) ∧ Link A T p i y (f i) := by
    by_cases w : i ∈ K
    · rw [old i w]; exact ⟨s.2 i w,t.2 i w⟩
    obtain ⟨j,r,q⟩ := options a w
    have fresh := (mem_sdiff.mp j).2
    simp only [mem_union,mem_insert,mem_singleton,not_or] at fresh
    exact ⟨⟨Ne.symm fresh.2.1,fun e => (r e).1,fun e => (q e).1⟩,
      ⟨Ne.symm fresh.2.2,fun e => (r e).2,fun e => (q e).2⟩⟩
  refine ⟨f,⟨?_,?_,?_⟩,⟨s.1,fun i hi => (links i hi).1⟩,
    ⟨t.1,fun i hi => (links i hi).2⟩,old⟩
  · intro i hi
    by_cases w : i ∈ K
    · rw [old i w];exact d.1 w
    exact (mem_sdiff.mp (options hi w).1).1
  · intro i hi j hj e
    by_cases r : i ∈ K
    · by_cases q : j ∈ K
      · rw [old i r,old j q] at e; exact d.2.1 r q e
      exact (diff r hj q e).elim
    by_cases q : j ∈ K
    · exact (diff q hi r e.symm).elim
    by_cases a : T.Adj p i <;> by_cases z : T.Adj p j
    · exact ui (useSib hi r a) (useSib hj q z)
        ((pos hi r a).1.symm.trans (e.trans (pos hj q z).1))
    · exact (o _ _ ((links i hi).1.2.1 a) (e.symm ▸
        (links j hj).1.2.2 (neg hj q z))).elim
    · exact (o _ _ ((links j hj).1.2.1 z) (e ▸
        (links i hi).1.2.2 (neg hi r a))).elim
    exact vi (useSib (r := flip T.Adj) hi r (neg hi r a))
      (useSib (r := flip T.Adj) hj q (neg hj q z))
      ((rev hi r a).1.symm.trans (e.trans (rev hj q z).1))
  intro i hi j hj e
  have ed := (fromRel_adj _ _ _).mpr ⟨Asym.ne tree.1 e,.inl e⟩
  have r : i ∈ K := by
    by_contra w
    exact (mem_erase.mp hj).1 ((leaf i hi w).2 _ ed)
  have q : j ∈ K := by
    by_contra w
    exact (mem_erase.mp hi).1 ((leaf j hj w).2 _ ed.symm)
  rw [old i r,old j q]
  exact d.2.2 i r j q e

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

noncomputable def Retained (T : Digraph (Fin k)) (p l : Fin k) (I : Finset (Fin k)) :=
  (univ.erase l).filter fun i => i ∈ I ∨ Demand T.Adj T p l p i

theorem Tip.part (b : Tip T p h I) (m : l ∉ I) :
    Trim T p (Retained T p l I) ∧ I ⊆ Retained T p l I ∧
      Retained T p l I ⊆ univ.erase l := by
  have sub : I ⊆ Retained T p l I := by
    intro i a
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => m (e ▸ a),mem_univ _⟩,.inl a⟩
  refine ⟨⟨sub b.keep,?_,b.two.trans (card_le_card sub),fun z n =>
    b.leaf z (fun v => n (sub v))⟩,sub,filter_subset _ _⟩
  exact lt_of_le_of_lt (card_le_card (filter_subset _ _)) (b.single m).drop

theorem spareSide {F : V → V → Prop} (ori : Asym F)
    (b : Trim T p J) (_d : Fits A T J S f)
    (deg : k-1 ≤ (S.filter (F (f p))).card) :
    k - J.card ≤ ((S \ J.image f).filter (F (f p))).card := by
  let Z := S.filter (F (f p))
  have a : Z \ (J.erase p).image f ⊆ (S \ J.image f).filter (F (f p)) := by
    intro y hy
    obtain ⟨u,v⟩ := mem_sdiff.mp hy
    obtain ⟨s,e⟩ := mem_filter.mp u
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨s,?_⟩,e⟩
    intro z
    obtain ⟨i,n,rfl⟩ := mem_image.mp z
    exact v (mem_image_of_mem f (mem_erase.mpr
      ⟨fun eq => ori.ne e (congrArg f eq.symm),n⟩))
  have le := (le_card_sdiff ((J.erase p).image f) Z).trans (card_le_card a)
  have ub : ((J.erase p).image f).card ≤ (J.erase p).card := card_image_le
  rw [card_erase_of_mem b.keep] at ub
  have := b.two
  change k-1 ≤ Z.card at deg
  omega

theorem singletonLeaves {r : Fin k → Fin k → Prop} (_m : l ∉ I)
    (same : ∀ i, r p i → Demand T.Adj T p l p i) :
    Leaves r p (Retained T p l I) ⊆ {l} := by
  intro i hi
  obtain ⟨a,d⟩ := mem_filter.mp hi
  by_contra h
  exact mem_compl.mp a (mem_filter.mpr
    ⟨mem_erase.mpr ⟨fun e => h (mem_singleton.mpr e),mem_univ _⟩,.inr (same i d)⟩)

theorem Critical.afterStrip (c : Critical A T S) (b : Tip T p h I) (m : l ∉ I)
    (active : f p ∈ Active A T (univ.erase l) p S)
    (d : Fits A T (Retained T p l I) S f)
    (ys : y ∈ S) (a : Demand A T p l (f p) y) :
    y ∈ (Retained T p l I).image f := by
  by_contra no
  have keep := (b.part m).1
  have sum := keep.partition c.tree
  have lock := c.locked (b.single m).toTrim active
  have unit {r : Fin k → Fin k → Prop} {F : V → V → Prop}
      (same : ∀ i, r p i → Demand T.Adj T p l p i) (arc : F (f p) y) :
      (Leaves r p (Retained T p l I)).card ≤
        ((S \ (Retained T p l I).image f).filter (F (f p))).card := by
    apply (card_le_card (singletonLeaves m same)).trans
    rw [card_singleton]
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,no⟩,arc⟩⟩
  rcases a with ⟨e,v⟩|⟨e,v⟩
  · have t : Leaves (flip T.Adj) p (univ.erase l) = ∅ := by
      ext z
      simp [Leaves,flip]
      exact fun hz => hz.symm ▸ c.tree.1 _ _ e
    have big := spareSide (F := flip A) (fun i j => c.ori j i) keep d (lock.1 t).2.1
    obtain ⟨g,u,_⟩ := restore c.ori c.tree keep d
      (unit (r := T.Adj) (F := A) (fun _ r => .inl ⟨e,r⟩) v) (by omega)
    exact c.fail ⟨g,u⟩
  have t : Leaves T.Adj p (univ.erase l) = ∅ := by
    ext z
    simp [Leaves]
    exact fun hz => hz.symm ▸ c.tree.1 _ _ e
  have big := spareSide c.ori keep d (lock.2 t).2.1
  obtain ⟨g,u,_⟩ := restore c.ori c.tree keep d (by omega)
    (unit (r := flip T.Adj) (F := flip A) (fun _ r => .inr ⟨e,r⟩) v)
  exact c.fail ⟨g,u⟩

/-- A path in the conflict graph, strictly inside the retained base.
Its last arc to p is a failed tree incidence, never an equality. -/
def Obstacle (A : V → V → Prop) (T : Digraph (Fin k)) (p l h : Fin k)
    (I : Finset (Fin k)) (f g : Fin k → V) : Prop :=
  let R := (Retained T p l I).erase p
  ∃ i ∈ R, f i = g p ∧ ∃ j ∈ R,
    Relation.ReflTransGen (Clash A T R f g) i j ∧
    (j = h ∨ (j ∉ I ∧ Demand T.Adj T p l p j)) ∧
    ((T.Adj p j ∧ ¬A (f p) (g j)) ∨ (T.Adj j p ∧ ¬A (g j) (f p)))

theorem Critical.barrier (c : Critical A T S) (b : Tip T p h I) (m : l ∉ I)
    (a : Fits A T (univ.erase l) S f) (d : Fits A T (univ.erase l) S g)
    (e : Demand A T p l (f p) (g p)) (fresh : f p ∉ (univ.erase l).image g) :
    Obstacle A T p l h I f g := by
  let B := Retained T p l I
  let R := B.erase p
  have one := b.single m
  obtain ⟨tr,_,sub⟩ := b.part m
  have active : f p ∈ Active A T (univ.erase l) p S :=
    mem_active.mpr ⟨a.1 one.keep,f,a,rfl⟩
  have q := c.afterStrip b m active (a.restrict sub) (d.1 one.keep) e
  obtain ⟨i,mi,eq⟩ := mem_image.mp q
  have ne : f p ≠ g p := fun t => fresh (mem_image.mpr ⟨p,one.keep,t.symm⟩)
  have ii : i ∈ R := mem_erase.mpr ⟨fun u => ne ((congrArg f u).symm.trans eq),mi⟩
  let P := fun j => Relation.ReflTransGen (Clash A T R f g) i j
  have rs : R ⊆ univ.erase l := (erase_subset _ _).trans sub
  have sw := (blend_iff c.tree (a.restrict rs) (d.restrict rs) P).mpr
    (fun _ _ r t => .tail t r)
  have free : g p ∉ R.image (Blend f g P) := by
    intro z
    obtain ⟨j,u,v⟩ := mem_image.mp z
    by_cases h : P j
    · rw [show Blend f g P j = g j from if_pos h] at v
      exact (mem_erase.mp u).1 (d.2.1 (rs u) one.keep v)
    rw [show Blend f g P j = f j from if_neg h] at v
    have ji := a.2.1 (rs u) (sub mi) (v.trans eq.symm)
    exact h (ji.symm ▸ (show P i from .refl))
  have bad : ¬ Spot A T R p S (Blend f g P) (f p) := by
    intro s
    obtain ⟨w,v,w0,t⟩ := place (J := B) c.tree sw s
    rw [← w0] at active e ne
    obtain ⟨j,u,r⟩ := mem_image.mp (c.afterStrip b m active v (d.1 one.keep) e)
    have jn : j ≠ p := by rintro rfl; exact ne r
    have uj := mem_erase.mpr ⟨jn,u⟩
    exact free (mem_image.mpr ⟨j,uj,(t j uj).symm.trans r⟩)
  have bad' : ¬∀ j ∈ R, Link A T p j (f p) (Blend f g P j) :=
    fun w => bad ⟨a.1 one.keep,w⟩
  push Not at bad'
  obtain ⟨j,n,v⟩ := bad'
  have r : P j := by
    by_contra z
    rw [show Blend f g P j = f j from if_neg z] at v
    exact v (a.link one.keep (rs n) (mem_erase.mp n).1.symm)
  rw [show Blend f g P j = g j from if_pos r] at v
  have jn : f p ≠ g j := fun u => fresh (mem_image.mpr ⟨j,rs n,u.symm⟩)
  have mismatch : (T.Adj p j ∧ ¬A (f p) (g j)) ∨ (T.Adj j p ∧ ¬A (g j) (f p)) := by
    unfold Link at v
    tauto
  refine ⟨i,ii,eq,j,n,r,?_,mismatch⟩
  by_cases u : j ∈ I
  · exact .inl (b.only j u ((fromRel_adj _ _ _).mpr
      ⟨(mem_erase.mp n).1.symm,mismatch.imp And.left And.left⟩))
  exact .inr ⟨u,(mem_filter.mp (mem_erase.mp n).2).2.resolve_left u⟩

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

/-- On *any* feasible main component there are at most a available
neighbors of the leaf's sign. There may be arbitrarily many other siblings. -/
theorem Critical.coreBound (c : Critical A T S) (b : Tip T p h I) (m : l ∉ I)
    (active : x ∈ Active A T (univ.erase l) p S)
    (d : Fits A T (I.erase p) S f) (s : Spot A T (I.erase p) p S f x) :
    ((S \ (I.erase p).image f).filter (Demand A T p l x)).card ≤
      (Sibs (Demand T.Adj T p l) p l I).card := by
  obtain ⟨g,u,rfl,fix⟩ := place c.tree d s
  have lock := c.locked (b.single m).toTrim active
  have sum := b.partition c.tree
  have eq {F : V → V → Prop} (ori : Asym F) :
      (S \ (I.erase p).image f).filter (F (g p)) = (S \ I.image g).filter (F (g p)) := by
    ext v
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨vs,n⟩,e⟩
      refine ⟨⟨vs,?_⟩,e⟩
      intro q
      obtain ⟨i,hi,rfl⟩ := mem_image.mp q
      have r := mem_erase.mpr ⟨fun t => ori.ne e (congrArg g (Eq.symm t)),hi⟩
      exact n (mem_image.mpr ⟨i,r,(fix _ r).symm⟩)
    rintro ⟨⟨vs,n⟩,e⟩
    refine ⟨⟨vs,?_⟩,e⟩
    intro q
    obtain ⟨i,hi,rfl⟩ := mem_image.mp q
    exact n (mem_image.mpr ⟨i,(mem_erase.mp hi).2,fix i hi⟩)
  rcases ((fromRel_adj _ _ _).mp (b.leaf l m).1).2 with e|e
  · have t : Leaves (flip T.Adj) p (univ.erase l) = ∅ := by
      ext z
      simp [Leaves,flip]
      exact fun hz => hz.symm ▸ c.tree.1 _ _ e
    have big := spareSide (F := flip A) (fun i j => c.ori j i) b.toTrim u (lock.1 t).2.1
    have z : l ∈ Leaves T.Adj p I := mem_filter.mpr ⟨mem_compl.mpr m,e⟩
    have leA : Demand A T p l = A := by funext i j; simp [Demand,e,c.tree.1 _ _ e]
    have leT : Demand T.Adj T p l = T.Adj := by funext i j; simp [Demand,e,c.tree.1 _ _ e]
    rw [leA,leT,eq c.ori,Sibs,card_erase_of_mem z]
    by_contra! w
    obtain ⟨r,v,_⟩ := restore c.ori c.tree b.toTrim u (by omega) (by omega)
    exact c.fail ⟨r,v⟩
  have t : Leaves T.Adj p (univ.erase l) = ∅ := by
    ext z
    simp [Leaves]
    exact fun hz => hz.symm ▸ c.tree.1 _ _ e
  have big := spareSide c.ori b.toTrim u (lock.2 t).2.1
  have z : l ∈ Leaves (flip T.Adj) p I := mem_filter.mpr ⟨mem_compl.mpr m,e⟩
  have leA : Demand A T p l = flip A := by funext i j; simp [Demand,e,c.tree.1 _ _ e,flip]
  have leT : Demand T.Adj T p l = flip T.Adj := by funext i j; simp [Demand,e,c.tree.1 _ _ e,flip]
  rw [leA,leT,eq (F := flip A) (fun i j => c.ori j i),Sibs,card_erase_of_mem z]
  by_contra! w
  obtain ⟨r,v,_⟩ := restore c.ori c.tree b.toTrim u (by omega) (by omega)
  exact c.fail ⟨r,v⟩

/-- The sites that must retain f if h is incompatible with x.
When h is compatible the entire second core is usable. -/
noncomputable def Basin (A : V → V → Prop) (T : Digraph (Fin k)) (p h : Fin k)
    (I : Finset (Fin k)) (f g : Fin k → V) (x : V) :=
  (I.erase p).filter fun i => ¬ Link A T p h x (g h) ∧
    Relation.ReflTransGen (Clash A T (I.erase p) f g) i h

/-- A simultaneous exchange of every role outside the reverse-reachable set. -/
theorem Tip.changeCore (b : Tip T p h I) (tree : IsOrientedTree T)
    (a : Fits A T (I.erase p) S f) (d : Fits A T (I.erase p) S g)
    (s : Spot A T (I.erase p) p S f x) (free : x ∉ (I.erase p).image g) :
    ∃ u, Fits A T (I.erase p) S u ∧ Spot A T (I.erase p) p S u x ∧
      (I.erase p).image u ⊆ (I.erase p).image g ∪ (Basin A T p h I f g x).image f := by
  let K := I.erase p
  let B := Basin A T p h I f g x
  let P := fun i => i ∉ B
  have closed : ClosedOn (Clash A T K f g) P := by
    intro i j e v z
    obtain ⟨_,r,w⟩ := mem_filter.mp z
    exact v (mem_filter.mpr ⟨e.1,r,Relation.ReflTransGen.head e w⟩)
  have atH : h ∈ K := mem_erase.mpr ⟨b.edge.ne.symm,b.next⟩
  have incl : K.image (Blend f g P) ⊆ K.image g ∪ B.image f := by
    intro y hy
    obtain ⟨i,m,rfl⟩ := mem_image.mp hy
    by_cases r : P i
    · rw [show Blend f g P i = g i from if_pos r]
      exact mem_union_left _ (mem_image_of_mem _ m)
    rw [show Blend f g P i = f i from if_neg r]
    exact mem_union_right _ (mem_image_of_mem _ (not_not.mp r))
  refine ⟨_,(blend_iff tree a d P).mpr closed,(b.coreSpot tree).mpr
    ⟨s.1,?_,?_⟩,incl⟩
  · intro z
    exact s.fresh (image_subset_image (filter_subset _ _)
      ((mem_union.mp (incl z)).resolve_left free))
  by_cases r : P h
  · rw [show Blend f g P h = g h from if_pos r]
    by_contra no
    exact r (mem_filter.mpr ⟨atH,no,.refl⟩)
  rw [show Blend f g P h = f h from if_neg r]
  exact s.2 h atH

/-- Of the demanded neighbors absent from the second core, all but at
most the number of same-sign siblings must be held on paths to h. -/
theorem Critical.basinBound (c : Critical A T S) (b : Tip T p h I) (m : l ∉ I)
    (a : Fits A T (univ.erase l) S f) (d : Fits A T (I.erase p) S g)
    (free : f p ∉ (I.erase p).image g) :
    ((S \ ((I.erase p).image g ∪ (Basin A T p h I f g (f p)).image f)).filter
      (Demand A T p l (f p))).card ≤ (Sibs (Demand T.Adj T p l) p l I).card := by
  have sub := (b.part m).2.1.trans (b.part m).2.2
  have q := a.restrict sub
  obtain ⟨_,u,v,w⟩ := b.changeCore c.tree (q.restrict (erase_subset _ _)) d
    (q.spot b.keep) free
  have t : f p ∈ Active A T (univ.erase l) p S :=
    mem_active.mpr ⟨a.1 (sub b.keep),f,a,rfl⟩
  exact le_trans (card_le_card (filter_subset_filter _ (sdiff_subset_sdiff
    Subset.rfl w))) (c.coreBound b m t u v)

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

/-- Even if two witnesses are obtained from unrelated bases, the
absence of a conflict circuit through the parent suffices. The converse
uses witnesses made from exactly the common labeled assignment. -/
theorem twins_iff (tree : IsOrientedTree T) (m : p ∈ J) :
    Twins A T (J.erase p) p S x y ↔
    ∃ f g, Fits A T J S f ∧ Fits A T J S g ∧ f p = x ∧ g p = y ∧
      ¬ ∃ i, Clash A T J f g p i ∧ PathBack (Clash A T J f g) p i := by
  constructor
  · rintro ⟨u,e,z,t⟩
    obtain ⟨f,a,rfl,v⟩ := place tree e z
    obtain ⟨g,d,rfl,w⟩ := place tree e t
    refine ⟨f,g,a,d,rfl,rfl,?_⟩
    rintro ⟨i,c,_⟩
    have u := mem_erase.mpr ⟨c.2.2.1.symm,c.2.1⟩
    have ne := (c.ends a d).2
    exact (mem_filter.mp ne).2 ((v i u).trans (w i u).symm)
  rintro ⟨f,g,a,d,rfl,rfl,u⟩
  exact Joint.twins m ((joint_iff tree a d).mpr u)

/-- Peeling in the graph with only strictly one-way compulsory arcs.
A sink in this graph covers its entire ordinary closed neighborhood. -/
def Peels (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (p l : Fin k) (S U : Finset V) :=
  ∀ W ⊆ U, W.Nonempty → ∃ x ∈ W, StrictOut A T J p l S W x = ∅

theorem oneColorHits (c : Critical A T S) (b : One T p l J) (sub : U ⊆ S)
    (peel : Peels A T J p l S U) :
    ∃ D ⊆ U, Stable A D ∧ ∀ x ∈ U, HitsAt T J p A S D x := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    case neg =>
      exact ⟨∅,empty_subset _,by simp [Stable],fun x hx => (ne ⟨x,hx⟩).elim⟩
    obtain ⟨x,m,w⟩ := peel U Subset.rfl ne
    let B := U.filter fun i => ¬HitsAt T J p A S {x} i
    have lt : B ⊂ U := ⟨filter_subset _ _,fun t =>
      (mem_filter.mp (t m)).2 (by rintro f _ rfl;exact ⟨p,b.keep,mem_singleton.mpr rfl⟩)⟩
    obtain ⟨D,r,u,v⟩ := ih B lt (lt.1.trans sub) (fun W a => peel W (a.trans lt.1))
    have diff (z) (h : z ∈ D) (e : A x z ∨ A z x) : False := by
      obtain ⟨a,n⟩ := mem_filter.mp (r h)
      rcases b.relative c.tree e with l|l
      · have q : z ∈ StrictOut A T J p _ S U x := mem_filter.mpr ⟨a,l,n⟩
        rw [w] at q
        exact notMem_empty _ q
      exact n (c.hits b (sub m) l)
    refine ⟨insert x D,insert_subset m (r.trans lt.1),?_,?_⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|d
      · exact c.ori _ _ e e
      · exact diff _ d (.inl e)
      · exact diff _ a (.inr e)
      exact u i a j d e
    intro z hz f a eq
    by_cases h : HitsAt T J p A S {x} z
    · obtain ⟨i,q,n⟩ := h f a eq
      exact ⟨i,q,mem_insert.mpr (.inl (mem_singleton.mp n))⟩
    obtain ⟨i,q,n⟩ := v z (mem_filter.mpr ⟨hz,h⟩) f a eq
    exact ⟨i,q,mem_insert_of_mem n⟩

theorem Focus.noPeel (s : Focus A T J p S U) (c : Critical A T S) (b : One T p l J)
    (B : Finset V) (sub : B ⊆ U) :
    ¬(Peels A T J p l S B ∧ Peels A T J p l S (U \ B)) := by
  rintro ⟨a,d⟩
  have t : U \ B ⊆ U := sdiff_subset
  obtain ⟨D,r,u,v⟩ := oneColorHits c b (sub.trans s.inside) a
  obtain ⟨H,q,z,w⟩ := oneColorHits c b (t.trans s.inside) d
  have right : (D ∪ H) \ D ⊆ H := by
    intro i m
    exact (mem_union.mp (mem_sdiff.mp m).1).resolve_left (mem_sdiff.mp m).2
  have col : Paint A (D ∪ H) 2 := splitColors u.one (z.one.mono right le_rfl)
  apply s.fail
  refine ⟨_,union_subset (r.trans sub) (q.trans t),col,fun x hx f fit e => ?_⟩
  by_cases g : x ∈ B
  · obtain ⟨i,l,n⟩ := v x g f fit e
    exact ⟨i,l,mem_union_left _ n⟩
  obtain ⟨i,l,n⟩ := w x (mem_sdiff.mpr ⟨hx,g⟩) f fit e
  exact ⟨i,l,mem_union_right _ n⟩

theorem StrictWitness (v : y ∈ StrictOut A T J p l S U x) :
    y ∈ U ∧ Demand A T p l x y ∧ ∃ g, Fits A T J S g ∧ g p = y ∧ x ∉ J.image g := by
  obtain ⟨a,e,r⟩ := mem_filter.mp v
  unfold HitsAt at r
  push Not at r
  obtain ⟨g,d,t,n⟩ := r
  refine ⟨a,e,g,d,t,?_⟩
  rintro z
  obtain ⟨i,m,v⟩ := mem_image.mp z
  exact n i m (mem_singleton.mpr v)

/-- Two fresh predecessors for the SAME g. In the other direction
the two compulsory occupants may require different second witnesses. -/
theorem Focus.double (s : Focus A T (univ.erase l) p S U) (c : Critical A T S)
    (b : Tip T p h I) (m : l ∉ I) (w : x ∈ U) :
    ∃ g, Fits A T (univ.erase l) S g ∧ g p = x ∧
      2 ≤ (FreshIn A T (univ.erase l) p l U g).card ∧
      (∀ z ∈ FreshIn A T (univ.erase l) p l U g, ∀ f, Fits A T (univ.erase l) S f →
        f p = z → Obstacle A T p l h I f g) ∧
      2 ≤ (StrictOut A T (univ.erase l) p l S U x).card ∧
      ∀ y ∈ StrictOut A T (univ.erase l) p l S U x,
        y ∈ ((univ.erase l).erase p).image g ∧
        ∃ u, Fits A T (univ.erase l) S u ∧ u p = y ∧ x ∉ (univ.erase l).image u ∧
          Obstacle A T p l h I g u := by
  have cut := b.single m
  obtain ⟨g,d,rfl,v⟩ := s.fresh c cut w
  refine ⟨g,d,rfl,v,?_,s.out c cut w,?_⟩
  · rintro z hz f a rfl
    obtain ⟨q,e⟩ := mem_filter.mp hz
    exact c.barrier b m a d e (mem_sdiff.mp q).2
  intro y hy
  obtain ⟨r,e,u,fit,rfl,free⟩ := StrictWitness hy
  exact ⟨c.occupied cut (d.restrict (erase_subset _ _)) (d.spot cut.keep)
    (s.inside r) e,u,fit,rfl,free,c.barrier b m d fit e free⟩

def Extreme (T : Digraph (Fin k)) (l p h : Fin k) :=
  ∃ v, ∃ e : (fromRel T.Adj).Adj l p, ∃ w : (fromRel T.Adj).Walk p v,
    w.snd = h ∧ (Walk.cons e w).IsPath ∧
    ∀ i j, ∀ q : (fromRel T.Adj).Walk i j, q.IsPath → q.length ≤ (Walk.cons e w).length

theorem Critical.extremeFocus (c : Critical A T S) :
    ∃ l p h I U, Extreme T l p h ∧ Tip T p h I ∧ l ∉ I ∧
      Focus A T (univ.erase l) p S U ∧ ¬Paint A U 4 := by
  obtain ⟨u,v,t,a,z⟩ := c.long
  have : Nonempty (Fin k) := ⟨u⟩
  obtain ⟨x,y,q,d,best⟩ := Walk.exists_isPath_forall_isPath_length_le_length (fromRel T.Adj)
  have lb := best _ _ t a
  rw [z] at lb
  cases q with
  | nil => simp at lb
  | @cons x p y e w =>
    have n : ¬w.Nil := by grind [Walk.length_cons,Walk.length_nil]
    obtain ⟨I,b,m⟩ := longestTip c.tree e w d n (by simpa only [Walk.length_cons] using best)
    obtain ⟨U,s⟩ := c.focus (b.single m)
    exact ⟨x,p,w.snd,I,U,⟨y,e,w,rfl,d,best⟩,b,m,s,s.five c (b.single m)⟩

end BurrMixed

namespace BurrMixed

open Finset SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

variable {V : Type} {A E : V → V → Prop} {k : ℕ} {S C K U : Finset V}
variable {T : Digraph (Fin k)} {J R I : Finset (Fin k)} {p h l : Fin k}
variable {f g : Fin k → V} {x y : V}

def FreshMinimum (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k)) (p : Fin k)
    (S : Finset V) (f g : Fin k → V) :=
  ∀ u v, Fits A T J S u → Fits A T J S v → u p = f p → v p = g p → f p ∉ J.image v →
    (Diff J f g).card ≤ (Diff J u v).card

theorem freshMinimumExists (a : Fits A T J S f) (b : Fits A T J S g) (p : Fin k) (free : f p ∉ J.image g) :
    ∃ u v, Fits A T J S u ∧ Fits A T J S v ∧ u p = f p ∧ v p = g p ∧ f p ∉ J.image v ∧
      FreshMinimum A T J p S u v := by
  let R := fun n => ∃ u v, Fits A T J S u ∧ Fits A T J S v ∧
    u p = f p ∧ v p = g p ∧ f p ∉ J.image v ∧ (Diff J u v).card = n
  have ex : ∃ n, R n := ⟨_,f,g,a,b,rfl,rfl,free,rfl⟩
  obtain ⟨u,v,d,e,s,t,z,o⟩ := Nat.find_spec ex
  refine ⟨u,v,d,e,s,t,z,fun i j hi hj r q no => ?_⟩
  rw [o]
  exact Nat.find_min' ex ⟨i,j,hi,hj,r.trans s,q.trans t,s ▸ no,rfl⟩

/-- The fresh restriction is preserved in both directions. All differing
roles, including p, belong to one strongly connected component. -/
theorem FreshMinimum.strong (tree : IsOrientedTree T) (a : Fits A T J S f) (b : Fits A T J S g)
    (hp : p ∈ J) (free : f p ∉ J.image g)
    (best : FreshMinimum A T J p S f g) {i j : Fin k} (m : i ∈ Diff J f g) (n : j ∈ Diff J f g) :
    Relation.ReflTransGen (Clash A T J f g) i j := by
  let P := fun u => Relation.ReflTransGen (Clash A T J f g) i u
  have t : P i := .refl
  have cert := (blend_iff tree a b P).mpr (fun _ _ e r => .tail r e)
  by_contra no
  have q : ¬ P j := no
  by_cases h : P p
  · have safe : f p ∉ J.image (Blend f g P) := by
      intro t
      obtain ⟨u,m,e⟩ := mem_image.mp t
      by_cases v : P u
      · rw [show Blend f g P u = g u from if_pos v] at e
        exact free (mem_image.mpr ⟨u,m,e⟩)
      rw [show Blend f g P u = f u from if_neg v] at e
      exact v ((a.2.1 m hp e).symm ▸ h)
    have z := best _ _ a cert rfl (if_pos h) safe
    refine (card_lt_card (show Diff J f (Blend f g P) ⊂ Diff J f g from
      ⟨?_,fun w => ?_⟩)).not_ge z
    · intro v hv
      obtain ⟨u,w⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨u,fun e => w (by simp [Blend,← e])⟩
    exact (mem_filter.mp (w n)).2 (if_neg q).symm
  have z := best _ _ cert b (if_neg h) rfl free
  refine (card_lt_card (show Diff J (Blend f g P) g ⊂ Diff J f g from
    ⟨?_,fun w => ?_⟩)).not_ge z
  · intro v hv
    obtain ⟨u,w⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨u,fun e => w (by simp [Blend,e])⟩
  exact (mem_filter.mp (w m)).2 (if_pos t)


/-- Choose the adjacent labels first, then minimize disagreement while
preserving the possibility of moving the first parent into the second base. -/
theorem Critical.freshCircuit (c : Critical A T S) (b : Tip T p h I) (m : l ∉ I)
    (s : Focus A T (univ.erase l) p S U) (v : x ∈ U)
    (w : y ∈ StrictOut A T (univ.erase l) p l S U x) :
    ∃ f g, Fits A T (univ.erase l) S f ∧ Fits A T (univ.erase l) S g ∧
      f p = x ∧ g p = y ∧ x ∉ (univ.erase l).image g ∧
      FreshMinimum A T (univ.erase l) p S f g ∧
      Obstacle A T p l h I f g ∧
      ∀ i ∈ Diff (univ.erase l) f g, ∀ j ∈ Diff (univ.erase l) f g,
        Relation.ReflTransGen (Clash A T (univ.erase l) f g) i j := by
  obtain ⟨_,f,a,rfl⟩ := mem_active.mp (s.sub v)
  obtain ⟨_,e,g,d,rfl,q⟩ := StrictWitness w
  obtain ⟨u,t,i,j,r,z,o,n⟩ := freshMinimumExists a d p q
  have fr : u p ∉ (univ.erase l).image t := r.symm ▸ o
  have arc : Demand A T p l (u p) (t p) := by rw [r,z];exact e
  exact ⟨_,_,i,j,r,z,o,n,c.barrier b m i j arc fr,fun _ l _ k =>
    n.strong c.tree i j (b.single m).keep fr l k⟩

/-- For a turn at p and no other sibling of the leaf's sign, one
disagreement on the base is impossible on a fresh arc. -/
theorem Obstacle.two (z : Obstacle A T p l h I f g) (o : Asym A)
    (a : Fits A T (univ.erase l) S f) (d : Fits A T (univ.erase l) S g)
    (m : l ∉ I) (b : Tip T p h I) (e : Demand A T p l (f p) (g p))
    (turn : ¬ Demand T.Adj T p l p h)
    (none : Sibs (Demand T.Adj T p l) p l I = ∅) :
    2 ≤ (Diff ((univ.erase l).erase p) f g).card := by
  obtain ⟨i,mi,eq,j,mj,_,last,bad⟩ := z
  have sub := (b.part m).2.2
  have u := sub (mem_erase.mp mi).2
  have v := sub (mem_erase.mp mj).2
  have jh : j = h := by
    apply last.resolve_right
    rintro ⟨off,r⟩
    have t : j ∈ Sibs (Demand T.Adj T p l) p l I :=
      mem_erase.mpr ⟨(mem_erase.mp v).1,mem_filter.mpr ⟨mem_compl.mpr off,r⟩⟩
    rw [none] at t
    exact notMem_empty _ t
  subst j
  have pa := (b.single m).keep
  have ih : i ≠ h := by
    rintro rfl
    rcases ((fromRel_adj _ _ _).mp b.edge).2 with r|r
    · have t := a.2.2 p pa i u r
      rw [eq] at t
      rcases e with ⟨k,_⟩|⟨_,j⟩
      · exact turn (.inl ⟨k,r⟩)
      exact o _ _ t j
    have t := a.2.2 i u p pa r
    rw [eq] at t
    rcases e with ⟨_,j⟩|⟨k,_⟩
    · exact o _ _ t j
    exact turn (.inr ⟨k,r⟩)
  have fi : f i ≠ g i := fun z =>
    (mem_erase.mp mi).1 (d.2.1 u pa (z.symm.trans eq))
  have fh : f h ≠ g h := by
    intro z
    rw [← z] at bad
    rcases bad with ⟨t,n⟩|⟨t,n⟩
    · exact n (a.2.2 p pa h v t)
    exact n (a.2.2 h v p pa t)
  have small : ({i,h} : Finset (Fin k)) ⊆ Diff ((univ.erase l).erase p) f g := by
    intro r hr
    rcases mem_insert.mp hr with rfl|t
    · exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp mi).1,u⟩,fi⟩
    rw [mem_singleton.mp t]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp mj).1,v⟩,fh⟩
  simpa [ih] using card_le_card small

end BurrMixed
