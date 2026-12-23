import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
/-!
# Burr's conjecture through order seven

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex and Claude.
BurrSeven.burrSeven at the end proves the original assertion for 2 ≤ k ≤ 7
without additional embedding hypotheses. Earlier conditional milestones
are kept to document the proof. Claude supplied the proofs of AP5 and
the last two paths, the field instances and final theorem (CL-20261223-003).
The imports were consolidated and audit commands separated. No assertion
is made for unrestricted order.

Compile the companion in OMAReductions first, then this file with the
current directory on LEAN_PATH, Lean and Mathlib 4.33.1.
-/
/-!
# Order seven from two path hypotheses
Rafael Jerônimo de Lima e Silva (@rafajero), with Codex and Claude.
For the final theorem see BurrSeven.burrThroughSevenTwo at the end.
The intermediate theorems with seven and six assumptions are retained.
The final theorem has no dependency on Karneeb or any AP5 assumption.

The AP5 proof and the bridge to Inputs6 are by Claude (CL-20261223-002).
Their original proof bodies are included verbatim, imports consolidated
and inspection commands moved to a separate audit. The level and
terminal-vertex arguments and final assembly are by Rafael with Codex.
Build the companion OMAReductions module first with Lean/Mathlib 4.33.1.
-/
/-!
# Burr's bound for all oriented trees of orders two through six

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Claude identified the
remaining path and independently checked the kernel argument. The order-four
alternating result is due to Mortada, El Sahili and El Joubbeh (2021).
The gluing argument uses Bessy, Gonçalves and Reinald, arXiv:2402.19351v2,
Lemma 11 and Remark 1. The proof includes both ingredients.

* BurrSix.pStar gives the nine-colour bound for the path with blocks 2,1,1,1.
* BurrSix.burrThroughSix proves the original assertion for 2 ≤ k ≤ 6.

This file makes no claim for larger orders. The ambient definitions and
two-centre result are those of the OMA problem and the reduction by @Falcury.
-/
section

-- Burr FC02. Partial research on R2.H2.R3.H2 (@Falcury), incorporating FC01.
-- Reuses the anti-directed argument for R2.H2.R2.H2 (#311931) and BurrMX01.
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
namespace BurrFC
open SimpleGraph Finset BurrMixed
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {k : ℕ} {T : Digraph (Fin k)} {a b c d e : Fin k}
theorem spine (l : Long T) :
    ∃ a b c d e, (fromRel T.Adj).Adj a b ∧ (fromRel T.Adj).Adj b c ∧ (fromRel T.Adj).Adj c d ∧ (fromRel T.Adj).Adj d e ∧
      a ≠ c ∧ b ≠ d ∧ c ≠ e := by
  obtain ⟨x,y,p,hp,h⟩ := l
  have dif (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (ne : i ≠ j) :
      p.getVert i ≠ p.getVert j :=
    fun eq => ne (hp.getVert_injOn (show i ≤ p.length by omega)
      (show j ≤ p.length by omega) eq)
  refine ⟨p.getVert 0,p.getVert 1,p.getVert 2,p.getVert 3,p.getVert 4,
    p.adj_getVert_succ (i := 0) (by omega),p.adj_getVert_succ (i := 1) (by omega),
    p.adj_getVert_succ (i := 2) (by omega),p.adj_getVert_succ (i := 3) (by omega),
    dif 0 2 (by decide) (by decide) (by decide),dif 1 3 (by decide) (by decide) (by decide),
    dif 2 4 (by decide) (by decide) (by decide)⟩
end BurrFC

section
open Finset SimpleGraph BurrMixed
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k : ℕ} {A : V → V → Prop} {T : Digraph (Fin k)}
  {S W : Finset V} {B I C D : Finset (Fin k)}
  {α β : Type} {i j u : Fin k} {g : Fin k → V} {x : V}
namespace BurrThirteen
def anchored (A : V → V → Prop) (T : Digraph (Fin k)) (h : Fin k)
    (b : V) (i : Fin k) (x : V) :=
  (i = h ↔ x = b) ∧ (T.Adj i h → A x b) ∧ (T.Adj h i → A b x)
def rep (X : Finset α) (Y : Finset β) (E : α → β → Prop) :=
  ∃ f : α → β, Set.InjOn f X ∧ ∀ a ∈ X, f a ∈ Y ∧ E a (f a)

theorem repHall (X : Finset α) (Y : Finset β) (E : α → β → Prop) (d : β) :
    rep X Y E ↔ ∀ Z ⊆ X, Z.card ≤ (Y.filter fun y => ∃ a ∈ Z, E a y).card := by
  constructor
  · rintro ⟨f,u,v⟩ Z s
    rw [← card_image_of_injOn (u.mono (show (Z : Set α) ⊆ X from s))]
    apply card_le_card
    exact image_subset_iff.mpr fun a m => mem_filter.mpr
      ⟨(v a (s m)).1,a,m,(v a (s m)).2⟩
  intro cuts
  let L := fun a : ↥X => Y.filter (E a)
  have hall (Q : Finset ↥X) : Q.card ≤ (Q.biUnion L).card := by
    have t := cuts (Q.image Subtype.val) (image_subset_iff.mpr fun a _ => a.property)
    rw [card_image_of_injective _ Subtype.val_injective] at t
    refine t.trans (card_le_card ?_)
    intro y m
    obtain ⟨v,a,r,w⟩ := mem_filter.mp m
    obtain ⟨a,l,rfl⟩ := mem_image.mp r
    exact mem_biUnion.mpr ⟨a,l,mem_filter.mpr ⟨v,w⟩⟩
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let f := fun a => if m : a ∈ X then g ⟨a,m⟩ else d
  refine ⟨f,?_,?_⟩
  · intro a u b v e
    rw [show f a = g ⟨a,u⟩ from dif_pos u,show f b = g ⟨b,v⟩ from dif_pos v] at e
    exact congrArg Subtype.val (inj e)
  intro a m
  simp only [f,dif_pos m]
  exact mem_filter.mp (ok ⟨a,m⟩)
variable {h : Fin k}
theorem fixAnchor (f : Fits A T I W g) (m : h ∈ I) :
    ∀ i ∈ I, anchored A T h (g h) i (g i) := fun i l =>
  ⟨⟨fun z => congrArg g z, fun z => f.2.1 l m z⟩,f.2.2 i l h m,f.2.2 h m i l⟩
def pins (A : V → V → Prop) (T : Digraph (Fin k)) (B : Finset (Fin k))
    (u : Fin k → V) (i : Fin k) (x : V) :=
  ∀ j ∈ B, anchored A T j (u j) i x
noncomputable def pool (E : α → β → Prop) (W : Finset β) (D : Finset α) :=
  W.filter fun x => ∃ i ∈ D, E i x
theorem enterPool {E : α → β → Prop} {W : Finset β} {D : Finset α} {x : β} (u : x ∈ W) (v : ∃ i ∈ D, E i x) : x ∈ pool E W D := mem_filter.mpr ⟨u,v⟩

end BurrThirteen
open BurrThirteen
namespace BurrFourteen
variable {u : Fin k → V}
def covers (T : Digraph (Fin k)) (C : Finset (Fin k)) :=
  ∀ i j, T.Adj i j → i ∈ C ∨ j ∈ C

theorem assembly (c : covers T C) (fit : Fits A T C S u) (_ds : Disjoint D C) :
    (∃ f, Fits A T (C ∪ D) S f ∧ ∀ i ∈ C, f i = u i) ↔ rep D S (pins A T C u) := by
  constructor
  · rintro ⟨f,a,e⟩
    refine ⟨f,a.2.1.mono (show (D : Set (Fin k)) ⊆ ↑(C ∪ D) from subset_union_right),
      fun i h => ⟨a.1 (mem_union_right _ h),?_⟩⟩
    intro j m
    rw [← e _ m]
    exact fixAnchor a (mem_union_left _ m) i (mem_union_right _ h)
  rintro ⟨f,inj,h⟩
  let z := fun i => if i ∈ C then u i else f i
  have eq (i) (a : i ∈ C) : z i = u i := if_pos a
  have pin (i) (a : i ∈ C ∪ D) : z i ∈ S ∧ pins A T C u i (z i) := by
    by_cases b : i ∈ C
    · rw [eq _ b]
      exact ⟨fit.1 b,fun j l => fixAnchor fit l i b⟩
    rw [show z i = f i from if_neg b]
    exact h i ((mem_union.mp a).resolve_left b)
  refine ⟨z,⟨fun i m => (pin i m).1,?_,?_⟩,eq⟩
  · intro i a j b e
    by_cases l : i ∈ C
    · exact ((pin j b).2 i l).1.mpr (e.symm.trans (eq i l)) |>.symm
    by_cases r : j ∈ C
    · exact ((pin i a).2 j r).1.mpr (e.trans (eq j r))
    exact inj ((mem_union.mp a).resolve_left l) ((mem_union.mp b).resolve_left r)
      (by simpa only [z,if_neg l,if_neg r] using e)
  intro i a j b e
  rcases c i j e with l|r
  · rw [eq i l]
    exact ((pin j b).2 i l).2.2 e
  rw [eq j r]
  exact ((pin i a).2 j r).2.1 e

theorem blocked (cr : Critical A T S) (c : covers T C) (fit : Fits A T C S u)
    (part : C ∪ D = univ) (ds : Disjoint D C) : ¬rep D S (pins A T C u) := by
  intro a
  obtain ⟨f,t,_⟩ := (assembly c fit ds).mpr a
  rw [part] at t
  exact cr.fail ⟨f,t⟩

end BurrFourteen
namespace BurrFifteen
variable {O : Finset α} {E : α → V → Prop}
theorem restrictStock (h : rep O S E) (s : S ⊆ W) : rep O W E := by
  obtain ⟨f,i,e⟩ := h
  exact ⟨f,i,fun j a => ⟨s (e j a).1,(e j a).2⟩⟩

end BurrFifteen
namespace BurrEighteen
variable {h : Fin k → V}
def arcOk (A : V → V → Prop) (T : Digraph (Fin k)) (u s : Fin k) (x y : V) :=
  (T.Adj u s → A x y) ∧ (T.Adj s u → A y x)

theorem adjOf (tr : IsOrientedTree T) (a : T.Adj i j) : (fromRel T.Adj).Adj i j :=
  (fromRel_adj _ _ _).mpr ⟨Asym.ne tr.1 a,.inl a⟩
theorem addAt (tr : IsOrientedTree T) (t : Fits A T B S h) (xm : x ∈ S) (fresh : x ∉ B.image h)
    (out : u ∉ B) (links : ∀ j ∈ B, arcOk A T u j x (h j)) :
    Fits A T (insert u B) S (Function.update h u x) := by
  let w := Function.update h u x
  have a : w u = x := Function.update_self _ _ _
  have l (i) (m : i ∈ B) : w i = h i :=
    Function.update_of_ne (show i ≠ u from fun e => out (e ▸ m)) _ _
  have no (i) (m : i ∈ B) : x ≠ h i := fun e => fresh (e.symm ▸ mem_image_of_mem h m)
  refine ⟨?_,?_,?_⟩
  · intro i m
    change w i ∈ S
    rcases mem_insert.mp m with rfl|b
    · exact a.symm ▸ xm
    rw [l i b]
    exact t.1 b
  · intro i m j n e
    change w i = w j at e
    rcases mem_insert.mp m with rfl|b <;> rcases mem_insert.mp n with rfl|d
    · rfl
    · exact (no _ d (a.symm.trans (e.trans (l _ d)))).elim
    · exact (no _ b (a.symm.trans (e.symm.trans (l _ b)))).elim
    exact t.2.1 b d ((l _ b).symm.trans (e.trans (l _ d)))
  intro i m j n e
  change A (w i) (w j)
  rcases mem_insert.mp m with rfl|b <;> rcases mem_insert.mp n with rfl|d
  · exact (Asym.ne tr.1 e rfl).elim
  · rw [a,l _ d]
    exact (links _ d).1 e
  · rw [l _ b,a]
    exact (links _ b).2 e
  rw [l _ b,l _ d]
  exact t.2.2 _ b _ d e

end BurrEighteen
end
end

section

/-!
# Directed spines, terminal reversals and forks

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Includes ChainStar.directedFour for arbitrary leaf multiplicities. Also includes terminal reversals under the explicitly stated leaf conditions. Partial result for Burr's oriented-tree problem.
The proof uses a two-layer coloring argument, list extension on a square,
and direct selection of the leaf sets. The image sets specify the entire
embedding. No criticality or tournament assumption is made in the final theorem.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A R : V → V → Prop} {S U C W B H : Finset V}
 {x y z w : V} {n b d r : ℕ}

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

def Far (A : V → V → Prop) (x z : V) := z ≠ x ∧ ¬A x z ∧ ¬A z x

noncomputable def arcs (A : V → V → Prop) (H Y : Finset V) :=
  ∑ a ∈ H, (Y.filter (A a)).card

theorem reverseCount (A : V → V → Prop) (H Y : Finset V) : arcs A H Y = arcs (flip A) Y H := by
  simp only [arcs,card_filter,flip]
  exact sum_comm

structure LeafCore (R : V → V → Prop) (S U : Finset V) (n b : ℕ) : Prop where
  sub : U ⊆ S
  high : ¬Paint R U (2*n)
  low : ∀ x ∈ U, (S.filter (R x)).card ≤ b
  deg : ∀ x ∈ U, 2*n ≤ (U.filter (R x)).card + (U.filter (flip R x)).card

theorem LeafCore.regular (c : LeafCore R S U n n) (m : x ∈ U) :
    (U.filter (R x)).card = n ∧ (U.filter (flip R x)).card = n ∧
    S.filter (R x) = U.filter (R x) := by
  have r (y) (h : y ∈ U) : (U.filter (R y)).card ≤ n :=
    (card_le_card (filter_subset_filter _ c.sub)).trans (c.low _ h)
  have l (y) (h : y ∈ U) : n ≤ (U.filter (flip R y)).card := by
    have := c.deg _ h
    have := r _ h
    omega
  have eq : (∑ x ∈ U, (U.filter (flip R x)).card) = ∑ x ∈ U, (U.filter (R x)).card :=
    (reverseCount R U U).symm
  have hl := sum_le_sum l
  have hr := sum_le_sum r
  have v := (sum_eq_sum_iff_of_le r).mp (le_antisymm hr (hl.trans eq.le)) x m
  exact ⟨v,((sum_eq_sum_iff_of_le l).mp (le_antisymm hl (eq.le.trans hr)) x m).symm,
    (eq_of_subset_of_card_le (filter_subset_filter _ c.sub) ((c.low x m).trans v.symm.le)).symm⟩

theorem LeafCore.live (c : LeafCore A S U n d) : U.Nonempty := by
  by_contra h
  exact c.high (by rw [not_nonempty_iff_eq_empty.mp h]; exact clear)

theorem squareLists {L M N P : Finset ℕ}
    (l : 2 ≤ L.card) (m : 2 ≤ M.card) (n : 2 ≤ N.card) (p : 2 ≤ P.card) :
    ∃ a ∈ L, ∃ b ∈ M, ∃ c ∈ N, ∃ d ∈ P, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have pick (B : Finset ℕ) (h : 2 ≤ B.card) (x : ℕ) : ∃ y ∈ B, x ≠ y := by
    obtain ⟨y,u,t⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset ℕ).card < B.card by rw [card_singleton]; omega)
    exact ⟨y,u,fun e => t (mem_singleton.mpr e.symm)⟩
  by_cases both : (N ∩ P).Nonempty
  · obtain ⟨c,u⟩ := both
    obtain ⟨a,f,r⟩ := pick _ l c
    obtain ⟨b,g,s⟩ := pick _ m c
    exact ⟨a,f,b,g,c,(mem_inter.mp u).1,c,(mem_inter.mp u).2,r.symm,r.symm,s.symm,s.symm⟩
  obtain ⟨a,f⟩ := card_pos.mp (show 0 < L.card by omega)
  by_cases u : a ∈ N
  · obtain ⟨c,h,r⟩ := pick _ n a
    obtain ⟨b,g,s⟩ := pick _ m c
    obtain ⟨d,i,t⟩ := pick _ p b
    exact ⟨a,f,b,g,c,h,d,i,r,fun e => both ⟨a,mem_inter.mpr ⟨u,e.symm ▸ i⟩⟩,s.symm,t⟩
  obtain ⟨d,i,r⟩ := pick _ p a
  obtain ⟨b,g,s⟩ := pick _ m d
  obtain ⟨c,h,t⟩ := pick _ n b
  exact ⟨a,f,b,g,c,h,d,i,fun e => u (e.symm ▸ h),r,t,s.symm⟩

theorem colorPatch {p : V → ℕ} (old : ∀ a ∈ U \ B, p a < n)
    (good : ∀ a ∈ U \ B, ∀ b ∈ U \ B, A a b → p a ≠ p b)
    (new : V → ℕ)
    (safe : ∀ a ∈ B, new a ∈ range n \
      ((U \ B).filter (fun y => A a y ∨ A y a)).image p)
    (sep : ∀ a ∈ B, ∀ b ∈ B, A a b → new a ≠ new b) : Paint A U n := by
  have avoid (a) (m : a ∈ B) (b) (t : b ∈ U \ B) (e : A a b ∨ A b a) : new a ≠ p b :=
    fun eq => (mem_sdiff.mp (safe a m)).2 (mem_image.mpr ⟨_,mem_filter.mpr ⟨t,e⟩,eq.symm⟩)
  refine ⟨fun a => if a ∈ B then new a else p a,?_,?_⟩
  · intro a m
    dsimp
    by_cases h : a ∈ B
    · rw [if_pos h]; exact mem_range.mp (mem_sdiff.mp (safe _ h)).1
    rw [if_neg h]; exact old _ (mem_sdiff.mpr ⟨m,h⟩)
  intro a m b t e
  dsimp
  split_ifs with x y y
  · exact sep a x b y e
  · exact avoid a x b (mem_sdiff.mpr ⟨t,y⟩) (.inl e)
  · exact (avoid b y a (mem_sdiff.mpr ⟨m,x⟩) (.inr e)).symm
  exact good _ (mem_sdiff.mpr ⟨m,x⟩) _ (mem_sdiff.mpr ⟨t,y⟩) e

theorem sparePair {p : V → ℕ} (c : LeafCore A S U n n) (a : x ∈ U)
    (v : z ∈ B) (t : w ∈ B) (l : z ∈ U) (q : w ∈ U) (ne : z ≠ w)
    (e : A x z ∨ A z x) (d : A x w ∨ A w x) :
    2 ≤ (range (2*n) \ ((U \ B).filter (fun y => A x y ∨ A y x)).image p).card := by
  let G := (U \ B).filter (fun y => A x y ∨ A y x)
  let D := U.filter (A x) ∪ U.filter (flip A x)
  have add (j) (m : j ∈ U) (b : A x j ∨ A j x) : j ∈ D :=
    b.elim (fun u => mem_union_left _ (mem_filter.mpr ⟨m,u⟩))
      (fun u => mem_union_right _ (mem_filter.mpr ⟨m,u⟩))
  have sub : G ⊆ D := fun i u =>
    add _ (mem_sdiff.mp (mem_filter.mp u).1).1 (mem_filter.mp u).2
  have h := (card_le_card (insert_subset (add _ l e) (insert_subset (add _ q d) sub))).trans
    (card_union_le _ _)
  have nz : z ∉ G := fun m => (mem_sdiff.mp (mem_filter.mp m).1).2 v
  have nw : w ∉ G := fun m => (mem_sdiff.mp (mem_filter.mp m).1).2 t
  rw [card_insert_of_notMem (show z ∉ insert w G by simp [ne,nz]),card_insert_of_notMem nw,
    (c.regular a).1,(c.regular a).2.1] at h
  have := card_image_le (s := G) (f := p)
  have := card_sdiff_add_card_inter (range (2*n)) (G.image p)
  have : (range (2*n) ∩ G.image p).card ≤ (G.image p).card := card_le_card inter_subset_right
  rw [card_range] at *
  change 2 ≤ (range (2*n) \ G.image p).card
  omega

theorem squarePatch (o : Asym A) (c : LeafCore A S U n n)
    (u : x ∈ U) (v : y ∈ U) (l : z ∈ U) (q : w ∈ U)
    (xy : Far A x y) (zw : Far A z w)
    (xz : A x z) (xw : A x w) (yz : A y z) (yw : A y w)
    (col : Paint A (U \ {x,y,z,w}) (2*n)) : False := by
  obtain ⟨p,low,good⟩ := col
  let B : Finset V := {x,y,z,w}
  have bx : x ∈ B := by simp [B]
  have by' : y ∈ B := by simp [B]
  have bz : z ∈ B := by simp [B]
  have bw : w ∈ B := by simp [B]
  obtain ⟨a,s,b,t,d,g,e,h,ad,ae,bd,be⟩ := squareLists
    (sparePair (p := p) c u bz bw l q zw.1.symm (.inl xz) (.inl xw))
    (sparePair (p := p) c v bz bw l q zw.1.symm (.inl yz) (.inl yw))
    (sparePair (p := p) c l bx by' u v xy.1.symm (.inr xz) (.inr yz))
    (sparePair (p := p) c q bx by' u v xy.1.symm (.inr xw) (.inr yw))
  let f := fun i => if i = x then a else if i = y then b else if i = z then d else e
  have fx : f x = a := by simp [f]
  have fy : f y = b := by simp [f,xy.1]
  have fz : f z = d := by simp [f,(o.ne xz).symm,(o.ne yz).symm]
  have fw : f w = e := by simp [f,(o.ne xw).symm,(o.ne yw).symm,zw.1]
  apply c.high
  refine colorPatch low good f ?_ ?_
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · rwa [fx]
    · rwa [fy]
    · rwa [fz]
    rwa [fw]
  intro i m j k r
  simp only [mem_insert,mem_singleton] at m k
  rcases m with rfl|rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl|rfl <;>
    simp only [fx,fy,fz,fw] <;>
    first | assumption | exact ad.symm | exact ae.symm | exact bd.symm | exact be.symm |
      exact (o.ne r rfl).elim | exact (xy.2.1 r).elim | exact (xy.2.2 r).elim |
      exact (zw.2.1 r).elim | exact (zw.2.2 r).elim

theorem LeafCore.reduce (o : Asym A) (c : LeafCore A S W n b) :
    ∃ U, LeafCore A S U n b ∧ ∀ x ∈ U, Paint A (U.erase x) (2*n) := by
  obtain ⟨U,u,mini⟩ := exists_min_image (W.powerset.filter fun Z => ¬Paint A Z (2*n))
    Finset.card ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,c.high⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  have small (x) (m : x ∈ U) : Paint A (U.erase x) (2*n) := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  refine ⟨U,⟨sub.trans c.sub,q,fun _ m => c.low _ (sub m),?_⟩,small⟩
  intro x m
  have t : ¬Paint A (insert x (U.erase x)) (2*n) := by rwa [insert_erase m]
  have v := palette (P := fun y => A x y ∨ A y x) o (small x m) t (fun _ _ => id)
  apply v.trans
  apply le_trans _ (card_union_le (U.filter (A x)) (U.filter (flip A x)))
  apply card_le_card
  intro y hy
  obtain ⟨a,e|e⟩ := mem_filter.mp hy
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)

theorem LeafCore.inputs (c : LeafCore A S U n b) (l : b < 2*n) (u : x ∈ U) :
    ∃ y ∈ U, A y x := by
  have low := (card_le_card (filter_subset_filter (A x) c.sub)).trans (c.low _ u)
  have d : 2*n ≤ (U.filter (A x)).card+(U.filter (flip A x)).card := c.deg _ u
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (U.filter (flip A x)).card by omega)
  exact ⟨y,mem_filter.mp m⟩

theorem doublePick {B : Finset V} (m : 2 ≤ B.card) :
    ∃ x ∈ B, ∃ y ∈ B, y ≠ x := by
  obtain ⟨x,l⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨y,t⟩ := card_pos.mp (show 0 < (B.erase x).card by rw [card_erase_of_mem l]; omega)
  exact ⟨x,l,y,(mem_erase.mp t).2,(mem_erase.mp t).1⟩

theorem noTriangleClosure (o : Asym A) (c : LeafCore A S U n n) (sz : 2 ≤ n)
    (small : ∀ x ∈ U, Paint A (U.erase x) (2*n))
    (all : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A x y → A y z → A z x) : False := by
  obtain ⟨a,m⟩ := c.live
  obtain ⟨x,u,y,v,xy⟩ := doublePick (sz.trans (c.regular m).1.ge)
  obtain ⟨z,l,w,t,zw⟩ := doublePick (sz.trans (c.regular m).2.1.ge)
  obtain ⟨mx,ax⟩ := mem_filter.mp u
  obtain ⟨my,ay⟩ := mem_filter.mp v
  obtain ⟨mz,za⟩ := mem_filter.mp l
  obtain ⟨mw,wa⟩ := mem_filter.mp t
  have f : Far A x y := ⟨xy,fun h => o _ _ ay (all a m x mx y my ax h),
    fun h => o _ _ ax (all a m y my x mx ay h)⟩
  have g : Far A z w := ⟨zw,fun h => o _ _ za (all z mz w mw a m h wa),
    fun h => o _ _ wa (all w mw z mz a m h za)⟩
  apply squarePatch o c mx my mz mw f g
    (all z mz a m x mx za ax) (all w mw a m x mx wa ax)
    (all z mz a m y my za ay) (all w mw a m y my wa ay)
  refine (small x mx).mono ?_ le_rfl
  intro i h
  obtain ⟨b,k⟩ := mem_sdiff.mp h
  exact mem_erase.mpr ⟨fun e => k (mem_insert.mpr (.inl e)),b⟩

theorem LeafCore.backward (o : Asym A) (c : LeafCore A S U n b)
    (sz : 2 ≤ n) (l : b < 2*n) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, A y x ∧ A z y ∧
      (n < (S.filter (A x)).card ∨ n ≤ (S.filter (A x)).card ∧ ¬A x z) := by
  by_contra! bad
  have small (x) (u : x ∈ U) : (S.filter (A x)).card ≤ n := by
    obtain ⟨y,v,e⟩ := c.inputs l u
    obtain ⟨z,w,f⟩ := c.inputs l v
    exact (bad x u y v z w e f).1
  have regular : LeafCore A U U n n :=
    ⟨Subset.rfl,c.high,fun x m => (card_le_card (filter_subset_filter _ c.sub)).trans (small x m),c.deg⟩
  obtain ⟨W,c',del⟩ := regular.reduce o
  have sub := c'.sub
  refine noTriangleClosure o c' sz del ?_
  intro z w y v x u g f
  exact (bad x (sub u) y (sub v) z (sub w) f g).2 (by
    exact (c'.regular u).1.ge.trans (card_le_card (filter_subset_filter _ (sub.trans c.sub))))

noncomputable def bothDeg (A : V → V → Prop) (U : Finset V) (x : V) :=
  (U.filter (A x)).card + (U.filter (flip A x)).card

theorem bothMass (A : V → V → Prop) (U : Finset V) :
    (∑ x ∈ U, bothDeg A U x) = 2 * arcs A U U := by
  unfold bothDeg
  rw [sum_add_distrib,two_mul]
  exact congrArg (_ + ·) (reverseCount A U U).symm

theorem colorCore (o : Asym A) (no : ¬Paint A W n) :
    ∃ U ⊆ W, ¬Paint A U n ∧ ∀ x ∈ U, n ≤ bothDeg A U x := by
  obtain ⟨U,u,mini⟩ := exists_min_image (W.powerset.filter fun Z => ¬Paint A Z n)
    Finset.card ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  have small (x) (m : x ∈ U) : Paint A (U.erase x) n := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  refine ⟨U,sub,q,?_⟩
  intro x m
  have t : ¬Paint A (insert x (U.erase x)) n := by rwa [insert_erase m]
  have v := palette (P := fun y => A x y ∨ A y x) o (small x m) t (fun _ _ => id)
  apply v.trans
  apply le_trans _ (card_union_le (U.filter (A x)) (U.filter (flip A x)))
  apply card_le_card
  intro y hy
  obtain ⟨a,e|e⟩ := mem_filter.mp hy
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_erase.mp a).2,e⟩)

def RestrictedColor (A : V → V → Prop) (C : Finset V) (L : V → ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ C, f x < L x) ∧ ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y

theorem restrictedCore (o : Asym A) {R : V → ℕ} (no : ¬RestrictedColor A W R) :
    ∃ C ⊆ W, ¬RestrictedColor A C R ∧ ∀ x ∈ C, R x ≤ bothDeg A C x := by
  obtain ⟨C,u,mini⟩ := exists_min_image (W.powerset.filter fun Z => ¬RestrictedColor A Z R)
    Finset.card ⟨W,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  refine ⟨C,sub,q,?_⟩
  intro x m
  have small : RestrictedColor A (C.erase x) R := by
    by_contra bad
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),bad⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  obtain ⟨f,b,g⟩ := small
  let D := C.filter (A x) ∪ C.filter (flip A x)
  by_contra! h
  have lim : (D.image f).card < (range (R x)).card := by
    rw [card_range]
    exact lt_of_le_of_lt (card_image_le.trans (card_union_le _ _)) h
  obtain ⟨i,t,ok⟩ := exists_mem_notMem_of_card_lt_card lim
  apply q
  refine ⟨Function.update f x i,?_,?_⟩
  · intro y u
    by_cases d : y = x
    · subst y; rw [Function.update_self]; exact mem_range.mp t
    rw [Function.update_of_ne d]
    exact b _ (mem_erase.mpr ⟨d,u⟩)
  intro a ma z mz e
  by_cases d : a = x
  · subst a
    rw [Function.update_self,Function.update_of_ne (o.ne e).symm]
    exact fun eq => ok (mem_image.mpr ⟨z,mem_union_left _ (mem_filter.mpr ⟨mz,e⟩),eq.symm⟩)
  rw [Function.update_of_ne d]
  by_cases n : z = x
  · subst z
    rw [Function.update_self]
    exact fun eq => ok (mem_image.mpr ⟨a,mem_union_right _ (mem_filter.mpr ⟨ma,e⟩),eq⟩)
  rw [Function.update_of_ne n]
  exact g _ (mem_erase.mpr ⟨d,ma⟩) _ (mem_erase.mpr ⟨n,mz⟩) e

theorem threeRoom (o : Asym A) (yx : A y x) (cap : n ≤ (S.filter (A x)).card)
    (eq : (S.filter (A x)).card = n → ¬A x z) :
    n ≤ (S.filter (A x) \ {z,x,y}).card := by
  let C := S.filter (A x)
  have no : C ∩ {z,x,y} ⊆ ({z} : Finset V) := by
    intro a m
    obtain ⟨q,b⟩ := mem_inter.mp m
    obtain ⟨_,e⟩ := mem_filter.mp q
    simp only [mem_insert,mem_singleton] at b ⊢
    rcases b with r|rfl|rfl
    · exact r
    · exact (o.ne e rfl).elim
    exact (o _ _ yx e).elim
  have r := card_le_card no
  rw [card_singleton] at r
  have u := card_sdiff_add_card_inter C {z,x,y}
  change n ≤ C.card at cap
  change n ≤ (C \ {z,x,y}).card
  by_contra! h
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < (C ∩ {z,x,y}).card by omega)
  have := mem_singleton.mp (no m)
  subst w
  exact eq (show C.card = n by omega) (mem_filter.mp (mem_inter.mp m).1).2

theorem layerPalette (o : Asym A) (pos : 0 < n) (budget : 2*n ≤ r)
    (ind : ∀ x ∈ H, ∀ y ∈ H, ¬A x y)
    (cap : ∀ x ∈ U \ H, ((U \ H).filter (A x)).card ≤ n)
    (loss : ∀ x ∈ U \ H, ∀ y ∈ H, A x y ∨ A y x →
      ((U \ H).filter (A x)).card < n)
    (bad : ¬Paint A U r) :
    r = 2*n ∧ ∃ C ⊆ U \ H, LeafCore A C C n n := by
  let L (x : V) := if ∃ y ∈ H, A x y ∨ A y x then r-1 else r
  have no : ¬RestrictedColor A (U \ H) L := by
    rintro ⟨f,b,g⟩
    apply bad
    refine ⟨fun x => if x ∈ H then r-1 else f x,?_,?_⟩
    · intro x u
      dsimp
      split
      · omega
      next hx =>
        have := b _ (mem_sdiff.mpr ⟨u,hx⟩)
        unfold L at this
        split at this <;> omega
    intro x m y u e
    dsimp
    split_ifs with a b' b'
    · exact (ind _ a _ b' e).elim
    · have h := b _ (mem_sdiff.mpr ⟨u,b'⟩)
      rw [show L y = r-1 from if_pos ⟨x,a,.inr e⟩] at h
      omega
    · have h := b _ (mem_sdiff.mpr ⟨m,a⟩)
      rw [show L x = r-1 from if_pos ⟨y,b',.inl e⟩] at h
      omega
    exact g _ (mem_sdiff.mpr ⟨m,a⟩) _ (mem_sdiff.mpr ⟨u,b'⟩) e
  obtain ⟨C,s,hard,deg⟩ := restrictedCore o no
  have aux (x) (m : x ∈ C) :
      2*(C.filter (A x)).card ≤ bothDeg A C x ∧
      (2*(C.filter (A x)).card = bothDeg A C x →
        L x = r ∧ r = 2*n ∧ (C.filter (A x)).card = n) := by
    have a := card_le_card (filter_subset_filter (A x) s)
    have b := cap x (s m)
    have h := deg x m
    unfold L at *
    split at h
    next u =>
      obtain ⟨y,v,e⟩ := u
      have := loss x (s m) y v e
      constructor
      · omega
      intro eq
      omega
    next u =>
      rw [if_neg u]
      omega
  have eq (x) (m : x ∈ C) : 2*(C.filter (A x)).card = bothDeg A C x := by
    apply (sum_eq_sum_iff_of_le (fun y v => (aux y v).1)).mp _ x m
    rw [← mul_sum,bothMass]
    rfl
  have allx (x) (m : x ∈ C) := (aux x m).2 (eq x m)
  have ne : C.Nonempty := by
    by_contra! empty
    subst C
    exact hard ⟨fun _ => 0,by simp,by simp⟩
  obtain ⟨x,m⟩ := ne
  have rr := (allx x m).2.1
  refine ⟨rr,C,s,Subset.rfl,?_,fun y v => (allx y v).2.2.le,?_⟩
  · rintro ⟨f,b,g⟩
    exact hard ⟨f,fun y v => by rw [(allx y v).1,rr]; exact b y v,g⟩
  intro y v
  have h := deg y v
  rw [(allx y v).1,rr] at h
  exact h

theorem chainPaint (o : Asym A) (sz : 2 ≤ n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    Paint A U (2*n+1) := by
  let F := U.filter (fun x => ∀ y ∈ U, ¬A y x)
  let H := (U \ F).filter (fun x => n < (U.filter (A x)).card)
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro _ u _ v e
    exact ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim
  have pre (x) (m : x ∈ H) : ∃ y ∈ F, A y x := by
    obtain ⟨s,h⟩ := mem_filter.mp m
    obtain ⟨u,b⟩ := mem_sdiff.mp s
    obtain ⟨y,v,e⟩ : ∃ y ∈ U, A y x := by
      by_contra! z
      exact b (mem_filter.mpr ⟨u,z⟩)
    exact ⟨y,mem_filter.mpr ⟨v,fun z w f => h.not_ge (miss x u y v z w e f).1⟩,e⟩
  have sub : H ⊆ U := (filter_subset _ _).trans sdiff_subset
  have ind (x) (m : x ∈ H) (y) (v : y ∈ H) (e : A x y) : False := by
    obtain ⟨z,w,g⟩ := pre x m
    exact (mem_filter.mp v).2.not_ge (miss y (sub v) x (sub m) z (mem_filter.mp w).1 e g).1
  rw [Nat.add_comm]
  apply splitColors first
  by_contra bad
  have small : (U \ F) \ H ⊆ U := sdiff_subset.trans sdiff_subset
  have cap (x) (m : x ∈ (U \ F) \ H) : (U.filter (A x)).card ≤ n :=
    le_of_not_gt fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,h⟩)
  have loss (x) (m : x ∈ (U \ F) \ H) (y) (v : y ∈ H) (e : A x y ∨ A y x) :
      (((U \ F) \ H).filter (A x)).card < n := by
    have lo := card_le_card (filter_subset_filter (A x) small)
    rcases e with e|e
    · have f : x ∈ F := mem_filter.mpr ⟨small m,fun z w g =>
        (mem_filter.mp v).2.not_ge (miss y (sub v) x (small m) z w e g).1⟩
      exact ((mem_sdiff.mp (mem_sdiff.mp m).1).2 f).elim
    obtain ⟨z,w,g⟩ := pre y v
    exact lt_of_not_ge fun h => (mem_filter.mp w).2 _ (small m)
      ((miss x (small m) y (sub v) z (mem_filter.mp w).1 e g).2 (h.trans lo))
  obtain ⟨_,C,s,c⟩ := layerPalette o (by omega : 0 < n) le_rfl ind
    (fun x m => (card_le_card (filter_subset_filter _ small)).trans (cap x m)) loss bad
  have cu := s.trans small
  obtain ⟨x,u,y,v,z,w,e,f,h⟩ := c.backward o sz (by omega)
  have l := (c.regular u).1
  exact h.elim (by omega) (fun q => q.2 ((miss x (cu u) y (cu v) z (cu w) e f).2
    (q.1.trans (card_le_card (filter_subset_filter _ cu)))))

theorem sparseChainPaint (o : Asym A) (sz : 0 < n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      n < (U.filter (A y)).card → n < (U.filter (A z)).card →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    Paint A U (2*n+2) := by
  let B := U.filter (fun x => n < (U.filter (A x)).card)
  let F := B.filter (fun x => ∀ y ∈ B, ¬A y x)
  let H := B \ F
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro _ u _ v e
    exact ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim
  have pre (x) (m : x ∈ H) : ∃ y ∈ B, A y x := by
    obtain ⟨u,b⟩ := mem_sdiff.mp m
    by_contra! z
    exact b (mem_filter.mpr ⟨u,z⟩)
  have hb : H ⊆ B := sdiff_subset
  have sub : B ⊆ U := filter_subset _ _
  have ind (x) (m : x ∈ H) (y) (v : y ∈ H) (e : A x y) : False := by
    obtain ⟨z,w,g⟩ := pre x m
    exact (mem_filter.mp (hb v)).2.not_ge (miss y (sub (hb v)) x (sub (hb m)) z (sub w) e g
      (mem_filter.mp (hb m)).2 (mem_filter.mp w).2).1
  rw [show 2*n+2 = 1+(2*n+1) by omega]
  apply splitColors first
  by_contra bad
  let C := (U \ F) \ H
  have small : C ⊆ U := sdiff_subset.trans sdiff_subset
  have away (x) (m : x ∈ C) (v : x ∈ B) : False :=
    (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨v,(mem_sdiff.mp (mem_sdiff.mp m).1).2⟩)
  have cap (x) (m : x ∈ C) : (U.filter (A x)).card ≤ n :=
    le_of_not_gt fun h => away x m (mem_filter.mpr ⟨small m,h⟩)
  have loss (x) (m : x ∈ C) (y) (v : y ∈ H) (e : A x y ∨ A y x) :
      (C.filter (A x)).card < n := by
    by_contra! h
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A x) small) ((cap x m).trans h)
    have no (z) (w : z ∈ B) (g : A x z) : False := by
      have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub w,g⟩
      rw [← eq] at t
      exact away z (mem_filter.mp t).1 w
    rcases e with e|e
    · exact no y (hb v) e
    obtain ⟨z,w,g⟩ := pre y v
    apply no z w
    apply (miss x (small m) y (sub (hb v)) z (sub w) e g (mem_filter.mp (hb v)).2
      (mem_filter.mp w).2).2
    rwa [← eq]
  have := (layerPalette o sz (by omega : 2*n ≤ 2*n+1) ind
    (fun x m => (card_le_card (filter_subset_filter _ small)).trans (cap x m)) loss bad).1
  omega


/-- The length-three case of the path coloring principle (Gallai–Roy).
A directed triangle with an outside neighbor already gives a path. -/
theorem unitChainPaint (o : Asym A)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      (U.filter (A x)).card ≤ 1 ∧ (1 ≤ (U.filter (A x)).card → A x z)) :
    Paint A U 3 := by
  by_contra b
  obtain ⟨C,s,q,h⟩ := colorCore o b
  have terminal (x) (u : x ∈ C) (y) (v : y ∈ C) (z) (w : z ∈ C)
      (e : A y x) (g : A z y) (t) (m : t ∈ C) (a : A x t) : False := by
    have row := miss x (s u) y (s v) z (s w) e g
    have r := card_pos.mpr (show (U.filter (A x)).Nonempty from
      ⟨t,mem_filter.mpr ⟨s m,a⟩⟩)
    have d := row.2 r
    have lim : (C.filter (flip A z)).card ≤ 1 := by
      have one (i) (p : i ∈ C.filter (flip A z)) : i = x := by
        obtain ⟨i',j⟩ := mem_filter.mp p
        have u' := (miss y (s v) z (s w) i (s i') g j).2
          (card_pos.mpr ⟨x,mem_filter.mpr ⟨s u,e⟩⟩)
        exact card_le_one.mp (miss y (s v) z (s w) x (s u) g d).1
          i (mem_filter.mpr ⟨s i',u'⟩) x (mem_filter.mpr ⟨s u,e⟩)
      exact card_le_one.mpr fun _ a _ b => (one _ a).trans (one _ b).symm
    have l := (card_le_card (filter_subset_filter (A z) s)).trans
      (miss z (s w) x (s u) y (s v) d e).1
    have hd := h z w
    unfold bothDeg at hd
    omega
  let first (x : V) := ∃ y ∈ C, A y x
  let second (x : V) := ∃ y ∈ C, A y x ∧ first y
  apply q
  refine ⟨fun x => if second x then 2 else if first x then 1 else 0,?_,?_⟩
  · intro x _
    dsimp
    split_ifs <;> decide
  intro x u y v e
  have a : ¬second x := by
    rintro ⟨i,m,g,j,t,f⟩
    exact terminal _ u _ m _ t g f y v e
  have l : first y := ⟨x,u,e⟩
  have d : first x → second y := fun p => ⟨x,u,e,p⟩
  dsimp only
  split_ifs <;> first | decide | (exfalso; solve_by_elim)

theorem chainPaintPositive (o : Asym A) (sz : 1 ≤ n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    Paint A U (2*n+1) := by
  by_cases a : n = 1
  · subst n
    exact unitChainPaint o miss
  exact chainPaint o (by omega) miss


/-- A chain z → y → x, with p outgoing leaves at x, and a,b,c incoming
leaves respectively at x,y,z. Equality for the union enforces disjointness. -/
def Realized (A : V → V → Prop) (S : Finset V) (p a b c : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, A z y ∧ A y x ∧
    ∃ P I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ I ∪ J ∪ K).card = p+a+b+c

theorem selectBlock (U B : Finset V) (n : ℕ) (h : n+B.card ≤ U.card) :
    ∃ D ⊆ U, D.card = n ∧ (B ∪ D).card = B.card+n := by
  have l := card_sdiff_add_card_inter U B
  have t := card_le_card (show U ∩ B ⊆ B from inter_subset_right)
  obtain ⟨D,s,g⟩ := exists_subset_card_eq (s := U \ B) (n := n) (by omega)
  have d : Disjoint B D := disjoint_left.mpr (fun _ m u => (mem_sdiff.mp (s u)).2 m)
  exact ⟨D,s.trans sdiff_subset,g,by rw [card_union_of_disjoint d,g]⟩

theorem roomTwo (o : Asym A) (n : ℕ) (d : n+2 ≤ (S.filter (A x)).card) :
    n ≤ (S.filter (A x) \ {z,x,y}).card := by
  let D := S.filter (A x)
  have h : D ∩ {z,x,y} ⊆ ({z,y} : Finset V) := by
    intro a m
    obtain ⟨u,v⟩ := mem_inter.mp m
    simp only [mem_insert,mem_singleton] at v ⊢
    rcases v with h|rfl|h
    · exact .inl h
    · exact (o.ne (mem_filter.mp u).2 rfl).elim
    exact .inr h
  have h₂ := (card_le_card h).trans (card_insert_le z {y})
  rw [card_singleton] at h₂
  have := card_sdiff_add_card_inter D {z,x,y}
  change n+2 ≤ D.card at d
  change n ≤ (D \ {z,x,y}).card
  omega

/-- The two coloring bounds give a direct embedding. The threshold is
2k-2 for k = p+a+b+c+3. No assumption on the degrees of the host. -/
theorem directedSpine (o : Asym A) (p a b c : ℕ) (hp : 1 ≤ p) (hc : 1 ≤ c)
    (high : ¬Paint A S (2*(p+a+b+c)+3)) : Realized A S p a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+a+b+c+1)
  have us : U ⊆ S := (filter_subset _ _).trans s
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have first : Paint A U (2*p+1) := by
    apply chainPaintPositive o hp
    intro x u y v z w e g
    have low (t) (m : t ∈ U) : p+a+b+c+2 ≤ (S.filter (flip A t)).card := by
      obtain ⟨r,d⟩ := mem_filter.mp m
      have l := deg t r
      unfold bothDeg at l
      have := card_le_card (filter_subset_filter (flip A t) s)
      omega
    have fail (d : p ≤ (U.filter (A x)).card)
        (spare : (U.filter (A x)).card = p → ¬A x z) : False := by
      have t := card_le_card (filter_subset_filter (A x) us)
      obtain ⟨P,r,i⟩ := exists_subset_card_eq
        (threeRoom o e (d.trans t) (fun m => spare (by omega)))
      obtain ⟨I,t,j,k⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) P a (roomTwo (z := z) (y := y) rev _ (by
        have := low x u; omega))
      have mid : p+a+b+c ≤ (S.filter (flip A y) \ {z,x,y}).card := by
        rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
        exact roomTwo rev _ (low y v)
      have last : p+a+b+c ≤ (S.filter (flip A z) \ {z,x,y}).card := by
        rw [insert_comm z x]
        exact roomTwo rev _ (low z w)
      obtain ⟨J,l,f,m⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (P ∪ I) b (by omega)
      obtain ⟨K,d',n,q⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (P ∪ I ∪ J) c (by omega)
      exact no ⟨x,us u,y,us v,z,us w,g,e,P,I,J,K,r,t,l,d',i,j,f,n,by omega⟩
    exact ⟨le_of_not_gt fun l => fail l.le (fun r => (l.ne r.symm).elim),
      fun r => Classical.byContradiction fun b => fail r (fun _ => b)⟩
  let W := D \ U
  have ws : W ⊆ S := sdiff_subset.trans s
  let n := a+b+c
  have second : Paint (flip A) W (2*n+2) := by
    apply sparseChainPaint rev (by unfold n; omega)
    intro z w y v x u g e hy hx
    have hi : p+n+2 ≤ (S.filter (A x)).card := by
      have l : ¬(D.filter (A x)).card ≤ p+a+b+c+1 :=
        fun t => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,t⟩)
      have := card_le_card (filter_subset_filter (A x) s)
      unfold n
      omega
    have fail (d : n ≤ (W.filter (flip A z)).card)
        (spare : (W.filter (flip A z)).card = n → ¬A x z) : False := by
      have xx := hx.trans_le (card_le_card (filter_subset_filter _ ws))
      have yy := hy.trans_le (card_le_card (filter_subset_filter _ ws))
      have zz := card_le_card (filter_subset_filter (flip A z) ws)
      have last : n ≤ (S.filter (flip A z) \ {z,x,y}).card := by
        rw [insert_comm z x]
        exact threeRoom rev g (d.trans zz) (fun m => spare (by omega))
      have mid : n ≤ (S.filter (flip A y) \ {z,x,y}).card := by
        rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
        exact threeRoom rev e yy.le (fun eq => (yy.ne eq.symm).elim)
      have cn : n = a+b+c := rfl
      obtain ⟨I,t,j⟩ := exists_subset_card_eq
        (roomTwo (z := z) (y := y) rev a (show a+2 ≤ (S.filter (flip A x)).card by omega))
      obtain ⟨J,l,f,m⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) I b (by omega)
      obtain ⟨K,d',r,q⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (I ∪ J) c (by omega)
      have bnd := roomTwo (z := z) (y := y) o (p+n) hi
      obtain ⟨P,hp',i,sz⟩ := selectBlock (S.filter (A x) \ {z,x,y}) (I ∪ J ∪ K) p (by omega)
      apply no
      refine ⟨x,ws u,y,ws v,z,ws w,g,e,P,I,J,K,hp',t,l,d',i,j,f,r,?_⟩
      rw [show P ∪ I ∪ J ∪ K = (I ∪ J ∪ K) ∪ P by ac_rfl]
      omega
    exact ⟨le_of_not_gt fun l => fail l.le (fun r => (l.ne r.symm).elim),
      fun r => Classical.byContradiction fun b => fail r (fun _ => b)⟩
  exact h ((splitColors first second.rev).mono Subset.rfl (by unfold n; omega))


end ChainStar

/-!
# Directed spines of order three with arbitrary signed leaf counts

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
A partial result for Burr's oriented-tree problem. We choose a spine with
all leaves of one sign in a single color class of the degree partition,
then use the full support for the other sign.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U W C B H X Y Z : Finset V}
 {x y z w : V} {p q r a b c m n : ℕ}

/-- Arbitrary outward and inward profiles, in the order x,y,z for z → y → x.
All six sets are disjoint, by their sizes and the size of their union. -/
def AllRealized (A : V → V → Prop) (S : Finset V) (p q r a b c : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, A z y ∧ A y x ∧
    ∃ P Q R I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ Q ⊆ S.filter (A y) \ {z,x,y} ∧
      R ⊆ S.filter (A z) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c)

def Blocks (X Y Z : Finset V) (p q r : ℕ) : Prop :=
  ∃ P Q R : Finset V, P ⊆ X ∧ Q ⊆ Y ∧ R ⊆ Z ∧
    P.card = p ∧ Q.card = q ∧ R.card = r ∧ (P ∪ Q ∪ R).card = p+q+r

def OutChain (A : V → V → Prop) (U : Finset V) (p q r : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, A z y ∧ A y x ∧
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r

theorem Blocks.greedy (hx : p+q+r ≤ X.card) (hy : q+r ≤ Y.card) (hz : r ≤ Z.card) :
    Blocks X Y Z p q r := by
  obtain ⟨R,s,l⟩ := exists_subset_card_eq hz
  obtain ⟨Q,t,i,j⟩ := selectBlock Y R q (by omega)
  obtain ⟨P,u,g,h⟩ := selectBlock X (R ∪ Q) p (by omega)
  refine ⟨P,Q,R,u,t,s,g,i,l,?_⟩
  rw [show P ∪ Q ∪ R = R ∪ Q ∪ P by ac_rfl]
  omega

/-- The last list Y may be short by one if a first request in Z can use
a point missing from Y. -/
theorem Blocks.reserve (hx : p+r ≤ X.card) (hy : p+q+r ≤ Y.card+1)
    (hz : r ≤ Z.card) (hr : 0 < r) (u : w ∈ Z) (v : w ∉ Y) :
    Blocks X Y Z p q r := by
  obtain ⟨R,s,l⟩ := exists_subset_card_eq (s := Z.erase w) (n := r-1)
    (by rw [card_erase_of_mem u]; omega)
  have nv : w ∉ R := fun d => (mem_erase.mp (s d)).1 rfl
  have e : (insert w R).card = r := by rw [card_insert_of_notMem nv]; omega
  obtain ⟨P,t,i,j⟩ := selectBlock X (insert w R) p (by omega)
  have f : w ∉ P := by
    intro g
    have d := card_union_le R P
    rw [insert_union,insert_eq_of_mem (mem_union_right R g)] at j
    omega
  obtain ⟨Q,a',b',c'⟩ := selectBlock Y (R ∪ P) q (by
    have := card_union_le R P
    omega)
  have fw : w ∉ R ∪ P ∪ Q := by simp [nv,f,show w ∉ Q from fun g => v (a' g)]
  refine ⟨P,Q,insert w R,t,a',insert_subset u (s.trans (erase_subset _ _)),i,b',e,?_⟩
  rw [show P ∪ Q ∪ insert w R = insert w (R ∪ P ∪ Q) by
    ext; simp only [mem_union,mem_insert]; tauto,card_insert_of_notMem fw]
  rw [insert_union,card_insert_of_notMem (show w ∉ R ∪ P by simp [nv,f])] at j
  omega

theorem Blocks.rotate (h : Blocks X Y Z p q r) : Blocks Y Z X q r p := by
  obtain ⟨P,Q,R,s,t,u,i,j,k,l⟩ := h
  refine ⟨Q,R,P,t,u,s,j,k,i,?_⟩
  rw [show Q ∪ R ∪ P = P ∪ Q ∪ R by ac_rfl,l]
  omega

theorem roomStart (o : Asym A) (miss : ¬A z x) (d : m+1 ≤ (S.filter (A z)).card) :
    m ≤ (S.filter (A z) \ {z,x,y}).card := by
  let D := S.filter (A z)
  have s : D ∩ {z,x,y} ⊆ ({y} : Finset V) := by
    intro t h
    have e := (mem_filter.mp (mem_inter.mp h).1).2
    have u := (mem_inter.mp h).2
    simp only [mem_insert,mem_singleton] at u ⊢
    rcases u with rfl|rfl|g
    · exact (o.ne e rfl).elim
    · exact (miss e).elim
    exact g
  have := card_sdiff_add_card_inter D {z,x,y}
  have k := card_le_card s
  rw [card_singleton] at k
  change m+1 ≤ D.card at d
  change m ≤ (D \ {z,x,y}).card
  omega

/-- Only regularity of the outgoing lists is needed. For a cyclic triangle
we may rotate its three roles before assigning the leaves. -/
theorem regularOutChain (o : Asym A) (live : U.Nonempty)
    (deg : ∀ x ∈ U, (U.filter (A x)).card = m)
    (sum : p+q+r = m) (hp : p < m) (hq : q < m) (hr : r < m) :
    OutChain A U p q r := by
  obtain ⟨z,mz⟩ := live
  have pair : ∃ y ∈ U.filter (A z), ∃ w ∈ U.filter (A z), w ≠ y ∧ ¬A y w := by
    obtain ⟨v,i,w,j,d⟩ := doublePick (B := U.filter (A z)) (by rw [deg _ mz]; omega)
    by_cases e : A v w
    · exact ⟨w,j,v,i,d.symm,o _ _ e⟩
    exact ⟨v,i,w,j,d,e⟩
  obtain ⟨y,u,w,v,wy,yw⟩ := pair
  obtain ⟨my,zy⟩ := mem_filter.mp u
  have diff : ¬ U.filter (A y) ⊆ U.filter (A z) := by
    intro s
    have eq := eq_of_subset_of_card_le s (by rw [deg _ mz,deg _ my])
    rw [← eq] at u
    exact o.ne (mem_filter.mp u).2 rfl
  obtain ⟨x,mx',h⟩ := not_subset.mp diff
  obtain ⟨mx,yx⟩ := mem_filter.mp mx'
  have zx : ¬A z x := fun e => h (mem_filter.mpr ⟨mx,e⟩)
  let X := U.filter (A x) \ {z,x,y}
  let Y := U.filter (A y) \ {z,x,y}
  let Z := U.filter (A z) \ {z,x,y}
  have cx : m-1 ≤ X.card :=
    threeRoom o yx (by rw [deg _ mx]; omega) (by rw [deg _ mx]; omega)
  have cy : m-1 ≤ Y.card := by
    unfold Y
    rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
    exact threeRoom o zy (by rw [deg _ my]; omega) (by rw [deg _ my]; omega)
  have cz : m-1 ≤ Z.card := roomStart o zx (by rw [deg _ mz]; omega)
  have wz : w ∈ Z := by
    have wx : w ≠ x := fun d => yw (d.symm ▸ yx)
    exact mem_sdiff.mpr ⟨v,by simp [wy,wx,(o.ne (mem_filter.mp v).2).symm]⟩
  have wny : w ∉ Y := fun t => yw (mem_filter.mp (mem_sdiff.mp t).1).2
  have reserve (i j k : ℕ) (e : i+j+k = m) (j' : 0 < j) (k' : 0 < k) :
      Blocks X Y Z i j k :=
    Blocks.reserve (by omega) (by omega) (by omega) k' wz wny
  by_cases both : 0 < q ∧ 0 < r
  · exact ⟨x,mx,y,my,z,mz,zy,yx,reserve p q r sum both.1 both.2⟩
  by_cases xz : A x z
  · by_cases q' : 0 < q
    · refine ⟨y,my,z,mz,x,mx,xz,zy,?_⟩
      rw [show ({x,y,z} : Finset V) = {z,x,y} by ext; simp; tauto]
      exact (reserve r p q (by omega) (by omega) q').rotate
    refine ⟨z,mz,x,mx,y,my,yx,xz,?_⟩
    rw [show ({y,z,x} : Finset V) = {z,x,y} by ext; simp; tauto]
    exact (reserve q r p (by omega) (by omega) (by omega)).rotate.rotate
  have full : m ≤ X.card := threeRoom o yx (deg _ mx).ge (fun _ => xz)
  exact ⟨x,mx,y,my,z,mz,zy,yx,show Blocks X Y Z p q r from
    Blocks.greedy (by omega) (by omega) (by omega)⟩

/-- Equality case of sparseChainPaint, retaining the regular core. -/
theorem sparseChainCore (o : Asym A) (sz : 0 < n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      n < (U.filter (A y)).card → n < (U.filter (A z)).card →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z)) :
    (¬Paint A U (2*n+1)) → ∃ K ⊆ U, LeafCore A K K n n := by
  intro bad
  let B := U.filter (fun x => n < (U.filter (A x)).card)
  let F := B.filter (fun x => ∀ y ∈ B, ¬A y x)
  let H := B \ F
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro _ u _ v e
    exact ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim
  have pre (x) (m : x ∈ H) : ∃ y ∈ B, A y x := by
    obtain ⟨u,b⟩ := mem_sdiff.mp m
    by_contra! z
    exact b (mem_filter.mpr ⟨u,z⟩)
  have hb : H ⊆ B := sdiff_subset
  have sub : B ⊆ U := filter_subset _ _
  have ind (x) (m : x ∈ H) (y) (v : y ∈ H) (e : A x y) : False := by
    obtain ⟨z,w,g⟩ := pre x m
    exact (mem_filter.mp (hb v)).2.not_ge (miss y (sub (hb v)) x (sub (hb m)) z (sub w) e g
      (mem_filter.mp (hb m)).2 (mem_filter.mp w).2).1
  have failed : ¬Paint A (U \ F) (2*n) := fun t =>
    bad ((splitColors first t).mono Subset.rfl (by omega))
  let C := (U \ F) \ H
  have small : C ⊆ U := sdiff_subset.trans sdiff_subset
  have away (x) (m : x ∈ C) (v : x ∈ B) : False :=
    (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨v,(mem_sdiff.mp (mem_sdiff.mp m).1).2⟩)
  have cap (x) (m : x ∈ C) : (U.filter (A x)).card ≤ n :=
    le_of_not_gt fun h => away x m (mem_filter.mpr ⟨small m,h⟩)
  have loss (x) (m : x ∈ C) (y) (v : y ∈ H) (e : A x y ∨ A y x) :
      (C.filter (A x)).card < n := by
    by_contra! h
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A x) small) ((cap x m).trans h)
    have no (z) (w : z ∈ B) (g : A x z) : False := by
      have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub w,g⟩
      rw [← eq] at t
      exact away z (mem_filter.mp t).1 w
    rcases e with e|e
    · exact no y (hb v) e
    obtain ⟨z,w,g⟩ := pre y v
    apply no z w
    apply (miss x (small m) y (sub (hb v)) z (sub w) e g (mem_filter.mp (hb v)).2
      (mem_filter.mp w).2).2
    rwa [← eq]
  obtain ⟨_,K,hK,core⟩ := layerPalette o sz le_rfl ind
    (fun x m => (card_le_card (filter_subset_filter _ small)).trans (cap x m)) loss failed
  exact ⟨K,hK.trans small,core⟩

theorem OutChain.mono (h : OutChain A U p q r) (s : U ⊆ S) :
    OutChain A S p q r := by
  obtain ⟨x,u,y,v,z,w,e,g,P,Q,R,i,j,k,f,l,t,b⟩ := h
  have inc (a) : U.filter (A a) \ {z,x,y} ⊆ S.filter (A a) \ {z,x,y} := by
    intro b m
    obtain ⟨m',o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨filter_subset_filter _ s m',o⟩
  exact ⟨x,s u,y,s v,z,s w,e,g,P,Q,R,i.trans (inc x),j.trans (inc y),
    k.trans (inc z),f,l,t,b⟩

theorem sparseOutRule (o : Asym A) (sum : p+q+r = m) (hr : r < m)
    (miss : ¬OutChain A U p q r) (x) (u : x ∈ U) (y) (v : y ∈ U) (z) (w : z ∈ U)
    (e : A y x) (g : A z y) (hy : m < (U.filter (A y)).card)
    (hz : m < (U.filter (A z)).card) :
    (U.filter (A x)).card ≤ m ∧ (m ≤ (U.filter (A x)).card → A x z) := by
  have yc : q+r ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
    exact threeRoom o g (by omega) (by omega)
  have zc : r ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo o r (by omega)
  have fail (d : m ≤ (U.filter (A x)).card)
      (spare : (U.filter (A x)).card = m → ¬A x z) : False := by
    have xc : m ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o e d spare
    rw [← sum] at xc
    exact miss ⟨x,u,y,v,z,w,g,e,Blocks.greedy xc yc zc⟩
  exact ⟨le_of_not_gt fun l => fail l.le (by omega),
    fun d => Classical.byContradiction fun b => fail d (fun _ => b)⟩

theorem mixedOutPaint (o : Asym A) (sum : p+q+r = m)
    (hp : p < m) (hq : q < m) (hr : r < m) (miss : ¬OutChain A U p q r) :
    Paint A U (2*m+1) := by
  by_contra bad
  obtain ⟨K,s,k⟩ := sparseChainCore o (by omega : 0 < m) (sparseOutRule o sum hr miss) bad
  exact miss ((regularOutChain o k.live (fun _ i => (k.regular i).1) sum hp hq hr).mono s)

theorem endOutPaint (o : Asym A) (pos : 0 < p) (miss : ¬OutChain A U p 0 0) :
    Paint A U (2*p+1) := by
  apply chainPaintPositive o pos
  intro x u y v z w e g
  have fail (d : p ≤ (U.filter (A x)).card)
      (spare : (U.filter (A x)).card = p → ¬A x z) : False :=
    miss ⟨x,u,y,v,z,w,g,e,Blocks.greedy (threeRoom o e d spare) (by omega) (by omega)⟩
  exact ⟨le_of_not_gt fun l => fail l.le (by omega),
    fun d => Classical.byContradiction fun b => fail d (fun _ => b)⟩

/-- An initial vertex with more than m successors must dominate every
two-step successor, and along such a walk its outdegree is exactly m+1. -/
theorem startRule (o : Asym A) (miss : ¬OutChain A U 0 0 m)
    (u : x ∈ U) (v : y ∈ U) (w : z ∈ U) (yx : A y x) (zy : A z y)
    (d : m < (U.filter (A z)).card) :
    A z x ∧ (U.filter (A z)).card = m+1 := by
  have small : ¬m ≤ (U.filter (A z) \ {z,x,y}).card := by
    intro h
    obtain ⟨R,s,l⟩ := exists_subset_card_eq h
    exact miss ⟨x,u,y,v,z,w,zy,yx,∅,∅,R,empty_subset _,empty_subset _,s,rfl,rfl,l,by simp [l]⟩
  constructor
  · by_contra t
    exact small (roomStart o t d)
  by_contra b
  apply small
  rw [insert_comm z x]
  exact roomTwo o m (by omega)

/-- A list obstruction after reserving a color for an independent set
forces a nonempty closed set of vertices of full outdegree, each adjacent
to that independent set. -/
theorem contactCore (o : Asym A) (bu : B ⊆ U) (ind : ∀ x ∈ B, ∀ y ∈ B, ¬A x y)
    (low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m)
    (bad : ¬Paint A U (2*m+1)) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K,
      (K.filter (A x)).card = m ∧ ∃ z ∈ B, A z x := by
  let L (x : V) := if ∃ y ∈ B, A x y ∨ A y x then 2*m else 2*m+1
  have no : ¬RestrictedColor A (U \ B) L := by
    rintro ⟨f,b,g⟩
    apply bad
    refine ⟨fun x => if x ∈ B then 2*m else f x,?_,?_⟩
    · intro x u
      dsimp
      split
      · omega
      next hx =>
        have := b _ (mem_sdiff.mpr ⟨u,hx⟩)
        unfold L at this
        split at this <;> omega
    intro x u y v e
    dsimp
    split_ifs with a b' b'
    · exact (ind _ a _ b' e).elim
    · have h := b _ (mem_sdiff.mpr ⟨v,b'⟩)
      rw [show L y = 2*m from if_pos ⟨x,a,.inr e⟩] at h
      omega
    · have h := b _ (mem_sdiff.mpr ⟨u,a⟩)
      rw [show L x = 2*m from if_pos ⟨y,b',.inl e⟩] at h
      omega
    exact g _ (mem_sdiff.mpr ⟨u,a⟩) _ (mem_sdiff.mpr ⟨v,b'⟩) e
  obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
  have ku : K ⊆ U := s.trans sdiff_subset
  have cap (x) (u : x ∈ K) : (K.filter (A x)).card ≤ m :=
    (card_le_card (filter_subset_filter _ ku)).trans (low x (s u))
  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    apply le_trans _ (deg x u)
    have := cap x u
    unfold L
    split <;> omega
  refine ⟨K,s,?_,?_⟩
  · by_contra! empty
    subst K
    exact hard ⟨fun _ => 0,by simp,by simp⟩
  intro x u
  have eq : 2*(K.filter (A x)).card = bothDeg A K x := by
    apply (sum_eq_sum_iff_of_le le).mp _ x u
    rw [← mul_sum,bothMass]
    rfl
  have h := deg x u
  have l := cap x u
  unfold L at h
  split at h
  next e =>
    have full : (K.filter (A x)).card = m := by omega
    obtain ⟨z,w,g|g⟩ := e
    · have same := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
        ((low _ (s u)).trans full.ge)
      have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨bu w,g⟩
      rw [← same] at t
      exact ((mem_sdiff.mp (s (mem_filter.mp t).1)).2 w).elim
    exact ⟨full,z,w,g⟩
  omega

theorem startOutPaint (o : Asym A) (pos : 0 < m) (miss : ¬OutChain A U 0 0 m) :
    Paint A U (2*m+1) := by
  let B := U.filter (fun z => m < (U.filter (A z)).card)
  have bu : B ⊆ U := filter_subset _ _
  have incl (z) (w : z ∈ B) (y) (v : y ∈ U) (g : A z y) :
      insert y (U.filter (A y)) ⊆ U.filter (A z) := by
    apply insert_subset (mem_filter.mpr ⟨v,g⟩)
    intro x h
    obtain ⟨u,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨u,(startRule o miss u v (bu w) e g (mem_filter.mp w).2).1⟩
  have ir (y) (K : Finset V) : y ∉ K.filter (A y) := fun t => o.ne (mem_filter.mp t).2 rfl
  have ind (z) (w : z ∈ B) (y) (v : y ∈ B) (g : A z y) : False := by
    have d := (mem_filter.mp v).2
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < (U.filter (A y)).card by omega)
    obtain ⟨u,e⟩ := mem_filter.mp h
    have sz := (startRule o miss u (bu v) (bu w) e g (mem_filter.mp w).2).2
    have l := card_le_card (incl z w y (bu v) g)
    rw [card_insert_of_notMem (ir _ _)] at l
    omega
  by_contra bad
  have low (x) (u : x ∈ U \ B) : (U.filter (A x)).card ≤ m :=
    le_of_not_gt fun d => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,d⟩)
  obtain ⟨K,s,⟨y,v⟩,reg⟩ := contactCore o bu ind low bad
  have ku : K ⊆ U := s.trans sdiff_subset
  obtain ⟨d,z,w,g⟩ := reg _ v
  obtain ⟨x,h⟩ := card_pos.mp (pos.trans_eq d.symm)
  obtain ⟨u,e⟩ := mem_filter.mp h
  obtain ⟨a',sz⟩ := startRule o miss (ku u) (ku v) (bu w) e g (mem_filter.mp w).2
  have eq := eq_of_subset_of_card_le (incl z w x (ku u) a') (by
    rw [sz,card_insert_of_notMem (ir _ _)]
    have := (reg _ u).1
    have := card_le_card (filter_subset_filter (A x) ku)
    omega)
  have t : y ∈ U.filter (A z) := mem_filter.mpr ⟨ku v,g⟩
  rw [← eq] at t
  exact o _ _ e (mem_filter.mp ((mem_insert.mp t).resolve_left (o.ne e))).2

/-- Bounded outdegree gives a uniform color bound, including m = 0. -/
theorem boundedOutPaint (o : Asym A) (cap : ∀ x ∈ U, (U.filter (A x)).card ≤ m) :
    Paint A U (2*m+1) := by
  by_contra bad
  obtain ⟨K,s,no,h⟩ := colorCore o bad
  have live : K.Nonempty := by
    by_contra! empty
    subst K
    exact no clear
  have lt (x) (u : x ∈ K) : 2*(K.filter (A x)).card < bothDeg A K x := by
    have := (card_le_card (filter_subset_filter (A x) s)).trans (cap _ (s u))
    have := h _ u
    omega
  have l := sum_lt_sum_of_nonempty live lt
  rw [← mul_sum,bothMass] at l
  exact (lt_irrefl _ l)

/-- A chain with demands at its middle only. A second extra color is
needed for this one-sided statement, even for the empty profile. -/
theorem midOutPaint (o : Asym A) (miss : ¬OutChain A U 0 q 0) :
    Paint A U (2*q+2) := by
  let B := U.filter (fun y => q < (U.filter (A y)).card)
  have ind : Paint A B 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro z w y v g
    obtain ⟨my,d⟩ := mem_filter.mp v
    obtain ⟨x,mx⟩ := card_pos.mp (show 0 < (U.filter (A y)).card by omega)
    obtain ⟨u,e⟩ := mem_filter.mp mx
    have h : q ≤ (U.filter (A y) \ {z,x,y}).card := by
      rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
      exact threeRoom o g d.le (by omega)
    obtain ⟨Q,s,l⟩ := exists_subset_card_eq h
    exact (miss ⟨x,u,y,my,z,(mem_filter.mp w).1,g,e,∅,Q,∅,empty_subset _,s,empty_subset _,
      rfl,l,rfl,by simp [l]⟩).elim
  have cap (x) (u : x ∈ U \ B) : ((U \ B).filter (A x)).card ≤ q := by
    apply le_trans (card_le_card (filter_subset_filter (A x) (show U \ B ⊆ U from sdiff_subset)))
    exact le_of_not_gt fun d => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,d⟩)
  exact (splitColors ind (boundedOutPaint o cap)).mono Subset.rfl (by omega)

/-- All one-sided profiles with an occupied endpoint save one color. -/
theorem outPaint (o : Asym A) (endpt : 0 < p+r) (miss : ¬OutChain A U p q r) :
    Paint A U (2*(p+q+r)+1) := by
  by_cases i : q+r = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp i
    exact endOutPaint o (by omega) miss
  by_cases j : p+q = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp j
    simpa only [Nat.zero_add] using startOutPaint o (by omega) miss
  exact mixedOutPaint o rfl (by omega) (by omega) (by omega) miss

theorem anyOutPaint (o : Asym A) (miss : ¬OutChain A U p q r) :
    Paint A U (2*(p+q+r)+2) := by
  by_cases i : p+r = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp i
    simpa only [Nat.zero_add,Nat.add_zero] using midOutPaint o miss
  exact (outPaint o (by omega) miss).mono Subset.rfl (by omega)

/-- Whenever every possible parent has enough incoming neighbors in
the larger support, we may place the outward leaves first. -/
theorem OutChain.complete (o : Asym A) (sub : U ⊆ S) (h : OutChain A U p q r)
    (deg : ∀ t ∈ U, p+q+r+(a+b+c)+2 ≤ (S.filter (flip A t)).card) :
    AllRealized A S p q r a b c := by
  obtain ⟨x,u,y,v,z,w,g,e,P,Q,R,i,j,k,l,f,t,d⟩ := h
  have rev : Asym (flip A) := fun i j => o j i
  have inc (a) : U.filter (A a) \ {z,x,y} ⊆ S.filter (A a) \ {z,x,y} := by
    intro b m
    obtain ⟨m',o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub m',o⟩
  have hx : p+q+r+(a+b+c) ≤ (S.filter (flip A x) \ {z,x,y}).card := roomTwo rev _ (deg x u)
  have hy : p+q+r+(a+b+c) ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo rev _ (deg y v)
  have hz : p+q+r+(a+b+c) ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo rev _ (deg z w)
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (P ∪ Q ∪ R) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (P ∪ Q ∪ R ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (P ∪ Q ∪ R ∪ I ∪ J) c (by omega)
  exact ⟨x,sub u,y,sub v,z,sub w,g,e,P,Q,R,I,J,K,i.trans (inc x),j.trans (inc y),
    k.trans (inc z),hI,hJ,hK,l,f,t,sI,sJ,sK,by omega⟩

theorem AllRealized.rev (h : AllRealized A S p q r a b c) :
    AllRealized (flip A) S c b a r q p := by
  obtain ⟨x,u,y,v,z,w,g,e,P,Q,R,I,J,K,i,j,k,o,t,s,l,f,d,hI,hJ,hK,size⟩ := h
  refine ⟨z,w,y,v,x,u,e,g,K,J,I,R,Q,P,?_⟩
  rw [insert_comm x z]
  refine ⟨s,t,o,k,j,i,hK,hJ,hI,d,f,l,?_⟩
  rw [show K ∪ J ∪ I ∪ R ∪ Q ∪ P = P ∪ Q ∪ R ∪ I ∪ J ∪ K by ac_rfl,size]
  omega

/-- If no endpoint carries leaves, the entire configuration is a star.
The stronger bound here follows from splitting by the degrees at its center. -/
theorem middleSpine (o : Asym A) (q b : ℕ) (high : ¬Paint A S (2*(q+b)+2)) :
    AllRealized A S 0 q 0 0 b 0 := by
  have rev : Asym (flip A) := fun i j => o j i
  have center : ∃ y ∈ S, q < (S.filter (A y)).card ∧ b < (S.filter (flip A y)).card := by
    by_contra! bad
    let U := S.filter (fun y => (S.filter (A y)).card ≤ q)
    have us : U ⊆ S := filter_subset _ _
    have first : Paint A U (2*q+1) := boundedOutPaint o fun x u =>
      (card_le_card (filter_subset_filter (A x) us)).trans (mem_filter.mp u).2
    have second : Paint (flip A) (S \ U) (2*b+1) := by
      apply boundedOutPaint rev
      intro x m
      obtain ⟨u,t⟩ := mem_sdiff.mp m
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans
        (bad x u (lt_of_not_ge fun h => t (mem_filter.mpr ⟨u,h⟩)))
    exact high ((splitColors first second.rev).mono Subset.rfl (by omega))
  obtain ⟨y,v,d,g⟩ := center
  obtain ⟨x,u⟩ := card_pos.mp (show 0 < (S.filter (A y)).card by omega)
  obtain ⟨z,w⟩ := card_pos.mp (show 0 < (S.filter (flip A y)).card by omega)
  obtain ⟨mx,yx⟩ := mem_filter.mp u
  obtain ⟨mz,zy⟩ := mem_filter.mp w
  have out : q ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
    exact threeRoom o zy d.le (by omega)
  have inc : b ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact threeRoom rev yx g.le (by omega)
  obtain ⟨Q,i,j⟩ := exists_subset_card_eq out
  obtain ⟨J,k,l⟩ := exists_subset_card_eq inc
  have dis : Disjoint Q J := disjoint_left.mpr fun _ u v =>
    o _ _ (mem_filter.mp (mem_sdiff.mp (i u)).1).2 (mem_filter.mp (mem_sdiff.mp (k v)).1).2
  exact ⟨x,mx,y,v,z,mz,zy,yx,∅,Q,∅,∅,J,∅,empty_subset _,i,empty_subset _,empty_subset _,
    k,empty_subset _,rfl,j,rfl,rfl,l,rfl,by simp [card_union_of_disjoint dis,j,l]⟩

theorem endpointSpine (o : Asym A) (endpt : 0 < p+r)
    (high : ¬Paint A S (2*(p+q+r+(a+b+c))+3)) :
    AllRealized A S p q r a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+(a+b+c)+1)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have first : Paint A U (2*(p+q+r)+1) := by
    apply outPaint o endpt
    intro copied
    apply no
    apply OutChain.complete o ((filter_subset _ _).trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_filter.mp m
    have l := deg x u
    unfold bothDeg at l
    have := card_le_card (filter_subset_filter (flip A x) s)
    omega
  have second : Paint (flip A) (D \ U) (2*(c+b+a)+2) := by
    apply anyOutPaint rev
    intro copied
    apply no
    apply AllRealized.rev (A := flip A)
    apply OutChain.complete rev (sdiff_subset.trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    have l : ¬(D.filter (A x)).card ≤ p+q+r+(a+b+c)+1 := fun d => t (mem_filter.mpr ⟨u,d⟩)
    have := card_le_card (filter_subset_filter (A x) s)
    change c+b+a+(r+q+p)+2 ≤ (S.filter (A x)).card
    omega
  exact h ((splitColors first second.rev).mono Subset.rfl (by omega))

/-- Burr's bound for all directed three-vertex spines. The order is
k = p+q+r+(a+b+c)+3. The host may have nonedges and the copy need not
be induced. All multiplicities, including zero, are allowed. -/
theorem uniformSpine (o : Asym A) (p q r a b c : ℕ)
    (high : ¬Paint A S (2*(p+q+r+(a+b+c))+3)) : AllRealized A S p q r a b c := by
  by_cases first : 0 < p+r
  · exact endpointSpine o first high
  by_cases second : 0 < c+a
  · apply AllRealized.rev (A := flip A)
    apply endpointSpine (fun i j => o j i) second
    exact fun h => high (h.rev.mono Subset.rfl (by omega))
  have hp : p = 0 := by omega
  have hr : r = 0 := by omega
  have ha : a = 0 := by omega
  have hc : c = 0 := by omega
  subst p r a c
  exact middleSpine o q b fun h => high (h.mono Subset.rfl (by omega))

end ChainStar
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S X Y Z : Finset V}
    {x y z : V} {p q r m : ℕ}

def InFork (A : V → V → Prop) (U : Finset V) (p q r : ℕ) :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ z ∧ A x y ∧ A z y ∧
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r

theorem Blocks.swapXZ (h : Blocks X Y Z p q r) : Blocks Z Y X r q p := by
  obtain ⟨P,Q,R,s,t,u,i,j,k,l⟩ := h
  refine ⟨R,Q,P,u,t,s,k,j,i,?_⟩
  rw [show R ∪ Q ∪ P = P ∪ Q ∪ R by ac_rfl,l]
  omega

theorem sinkSelect (o : Asym A) (hq : 0 < q)
    (xy : A x y) (zy : A z y) (nx : ¬A x z) (hp : 0 < p ∨ r = 0)
    (dx : p+q+r ≤ (U.filter (A x)).card)
    (dy : p+q+r ≤ (U.filter (A y)).card)
    (dz : p+q+r ≤ (U.filter (A z)).card) :
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r := by
  have cy : p+q+r ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [sdiff_eq_self_of_disjoint (disjoint_left.mpr (by
      intro t u v
      have h := (mem_filter.mp u).2
      simp only [mem_insert,mem_singleton] at v
      rcases v with rfl|rfl|rfl
      · exact o _ _ zy h
      · exact o _ _ xy h
      exact o.ne h rfl))]
    exact dy
  have cx : p+r ≤ (U.filter (A x) \ {z,x,y}).card := by
    have h : U.filter (A x) ∩ {z,x,y} ⊆ ({y} : Finset V) := by
      intro t u
      obtain ⟨b,c⟩ := mem_inter.mp u
      have g := (mem_filter.mp b).2
      simp only [mem_insert,mem_singleton] at c ⊢
      rcases c with rfl|rfl|e
      · exact (nx g).elim
      · exact (o.ne g rfl).elim
      exact e
    have l := card_le_card h
    rw [card_singleton] at l
    have := card_sdiff_add_card_inter (U.filter (A x)) ({z,x,y} : Finset V)
    omega
  have cz : r ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,z,y} by ext; simp; tauto]
    by_cases rr : r = 0
    · omega
    apply roomTwo o
    omega
  apply Blocks.rotate
  apply Blocks.swapXZ
  exact Blocks.greedy (by omega) cx cz

theorem sinkMiddle (o : Asym A) (hq : 0 < q)
    (no : ¬InFork A U p q r) : Paint A U (2*(p+q+r)+2) := by
  let B := U.filter fun t => p+q+r ≤ (U.filter (A t)).card
  have bu : B ⊆ U := filter_subset _ _
  have top {t} (v : t ∈ B) : p+q+r ≤ (U.filter (A t)).card := (mem_filter.mp v).2
  have lo : Paint A (U \ B) (2*(p+q+r-1)+1) := by
    apply boundedOutPaint o
    intro t v
    have h := mem_sdiff.mp v
    have d : ¬ p+q+r ≤ (U.filter (A t)).card := fun b => h.2 (mem_filter.mpr ⟨h.1,b⟩)
    exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by omega)
  have hi : Paint (flip A) B (2*1+1) := by
    apply boundedOutPaint (fun v w => o w v)
    intro y v
    by_contra! f
    obtain ⟨x,h,z,j,d⟩ := doublePick (show 2 ≤ (B.filter (flip A y)).card from f)
    obtain ⟨u,xy⟩ := mem_filter.mp h
    obtain ⟨w,zy⟩ := mem_filter.mp j
    have step {x z} (u : x ∈ B) (w : z ∈ B) (xy : A x y) (zy : A z y)
        (d : z ≠ x) (nx : ¬ A x z) : False := by
      apply no
      by_cases h : 0 < p
      · exact ⟨x,bu u,y,bu v,z,bu w,d.symm,xy,zy,sinkSelect o hq xy zy nx (.inl h) (top u) (top v) (top w)⟩
      have t := sinkSelect (p := r) (q := q) (r := p) (U := U) o hq xy zy nx (.inr (by omega))
        (by have := top u; omega) (by have := top v; omega) (by have := top w; omega)
      rw [show ({z,x,y} : Finset V) = {x,z,y} by ext; simp; tauto] at t
      exact ⟨z,bu w,y,bu v,x,bu u,d,zy,xy,t.swapXZ⟩
    by_cases h : A x z
    · exact step w u zy xy d.symm (o _ _ h)
    exact step u w xy zy d h
  exact (splitColors (S := U) hi.rev lo).mono Subset.rfl (by omega)

theorem sinkPair (o : Asym A) (pos : 0 < p+r)
    (xy : A x y) (zy : A z y) (nx : ¬A x z)
    (dx : p+r+1 ≤ (U.filter (A x)).card)
    (dz : p+r+1 ≤ (U.filter (A z)).card)
    (u : x ∈ U) (v : y ∈ U) (w : z ∈ U) (d : z ≠ x) : InFork A U p 0 r := by
  have cx : p+r ≤ (U.filter (A x) \ {z,x,y}).card := by
    have h : U.filter (A x) ∩ {z,x,y} ⊆ ({y} : Finset V) := by
      intro t b
      obtain ⟨b,c⟩ := mem_inter.mp b
      have g := (mem_filter.mp b).2
      simp only [mem_insert,mem_singleton] at c ⊢
      rcases c with rfl|rfl|e
      · exact (nx g).elim
      · exact (o.ne g rfl).elim
      exact e
    have l := card_le_card h
    rw [card_singleton] at l
    have := card_sdiff_add_card_inter (U.filter (A x)) ({z,x,y} : Finset V)
    omega
  by_cases h : p = 0
  · subst p
    refine ⟨z,w,y,v,x,u,d,zy,xy,?_⟩
    rw [show ({x,z,y} : Finset V) = {z,x,y} by ext; simp; tauto]
    apply Blocks.swapXZ
    apply Blocks.greedy <;> omega
  have cz : r ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {x,z,y} by ext; simp; tauto]
    apply roomTwo o
    omega
  refine ⟨x,u,y,v,z,w,d.symm,xy,zy,?_⟩
  apply Blocks.swapXZ
  apply Blocks.rotate
  exact Blocks.greedy (by omega) (by omega) (by omega)

theorem sinkAll (o : Asym A) (pos : 0 < p+q+r) (no : ¬InFork A U p q r) :
    Paint A U (2*(p+q+r)+2) := by
  by_cases h : 0 < q
  · exact sinkMiddle o h no
  have q0 : q = 0 := by omega
  subst q
  simp only [Nat.add_zero] at pos ⊢
  by_contra bad
  obtain ⟨K,s,fail,deg⟩ := colorCore o bad
  let B := K.filter fun t => p+r < (K.filter (A t)).card
  have bk : B ⊆ K := filter_subset _ _
  have small (y) (v : y ∈ K) : (B.filter (flip A y)).card ≤ 1 := by
    by_contra! f
    obtain ⟨x,h,z,j,d⟩ := doublePick (show 2 ≤ (B.filter (flip A y)).card from f)
    obtain ⟨u,xy⟩ := mem_filter.mp h
    obtain ⟨w,zy⟩ := mem_filter.mp j
    have top {t} (m : t ∈ B) : p+r+1 ≤ (U.filter (A t)).card :=
      le_trans (mem_filter.mp m).2 (card_le_card (filter_subset_filter _ s))
    by_cases a : A x z
    · exact no (sinkPair o pos zy xy (o _ _ a) (top w) (top u) (s (bk w)) (s v) (s (bk u)) d.symm)
    exact no (sinkPair o pos xy zy a (top u) (top w) (s (bk u)) (s v) (s (bk w)) d)
  have up : arcs A B K ≤ K.card := by
    rw [reverseCount]
    simpa [arcs] using sum_le_sum small
  have low (t) (m : t ∈ K \ B) : (K.filter (A t)).card ≤ p+r :=
    le_of_not_gt fun a => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,a⟩)
  have l : arcs A (K \ B) K ≤ (K \ B).card * (p+r) := by simpa [arcs] using sum_le_sum low
  have b : B.Nonempty := by
    by_contra! e
    apply fail
    apply Paint.mono (a := 2*(p+r)+1) (C := K) (S := K) _ Subset.rfl (by omega)
    apply boundedOutPaint o
    simpa [e] using low
  have t := sum_le_sum deg
  rw [bothMass,sum_const,smul_eq_mul] at t
  have total : arcs A (K \ B) K + arcs A B K = arcs A K K := sum_sdiff bk
  have lt := Nat.mul_lt_mul_of_pos_right (show (K \ B).card < K.card by
    rw [card_sdiff_of_subset bk]
    have := card_pos.mpr b
    have := card_le_card bk
    omega) pos
  rw [Nat.mul_add K.card, Nat.mul_left_comm K.card, Nat.mul_comm K.card 2] at t
  omega
end ChainStar

/-!
# Oriented trees with three-vertex spines and a source in the middle

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Includes ChainStar.directedFour for arbitrary leaf multiplicities. Also includes terminal reversals under the explicitly stated leaf conditions. Partial result for Burr's oriented-tree problem. The proof uses the
earlier selection and coloring lemmas for directed spines.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U W C B H X Y Z : Finset V}
 {x y z w : V} {p q r a b c m n : ℕ}

/-- Arbitrary outward and inward profiles, in the order x,y,z for y → x and y → z.
All six sets are disjoint, by their sizes and the size of their union. -/
def SourceRealized (A : V → V → Prop) (S : Finset V) (p q r a b c : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ z ∧ A y x ∧ A y z ∧
    ∃ P Q R I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ Q ⊆ S.filter (A y) \ {z,x,y} ∧
      R ⊆ S.filter (A z) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c)

def OutFork (A : V → V → Prop) (U : Finset V) (p q r : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, x ≠ z ∧ A y x ∧ A y z ∧
    Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r

theorem OutFork.swap (h : OutFork A U p q r) : OutFork A U r q p := by
  obtain ⟨x,u,y,v,z,w,d,e,g,k⟩ := h
  refine ⟨z,w,y,v,x,u,d.symm,g,e,?_⟩
  rw [insert_comm x z]
  exact k.swapXZ

/-- In a graph of outdegree at most one, one color can be restricted to
vertices which start a directed walk of two steps. -/
theorem specialColor (o : Asym A) (small : ∀ y ∈ B, (B.filter (A y)).card ≤ 1) :
    ∃ H ⊆ B, Paint A (B \ H) 2 ∧ (∀ x ∈ H, ∀ y ∈ H, ¬A x y) ∧
      ∀ y ∈ H, ∃ x ∈ B, ∃ w ∈ B, A y x ∧ A x w := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases src : ∃ t ∈ B, ∀ x ∈ B, ¬ A x t
    · obtain ⟨t,u,empty⟩ := src
      have sub : B.erase t ⊆ B := erase_subset _ _
      obtain ⟨H,s,h,ind,walk⟩ := ih _ (erase_ssubset u) fun y v =>
        (card_le_card (filter_subset_filter _ sub)).trans (small y (sub v))
      refine ⟨H,s.trans sub,?_,ind,?_⟩
      · have e : B \ H = insert t (B.erase t \ H) := by
          have f : t ∉ H := fun d => (mem_erase.mp (s d)).1 rfl
          ext i
          by_cases j : i = t
          · subst i; simp [u,f]
          simp [j]
        rw [e]
        by_contra no
        have l := palette (P := A t) o h no fun y v g =>
          g.resolve_right (empty y (sub (mem_sdiff.mp v).1))
        have d := l.trans ((card_le_card
          (filter_subset_filter (A t) (sdiff_subset.trans sub))).trans (small t u))
        omega
      intro y v
      obtain ⟨x,i,w,j,e,g⟩ := walk y v
      exact ⟨x,sub i,w,sub j,e,g⟩
    push Not at src
    have high (x) (u : x ∈ B) : 1 ≤ (B.filter (flip A x)).card := by
      obtain ⟨y,v,e⟩ := src x u
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨v,e⟩⟩
    have step (x) (u : x ∈ B) : ∃ y ∈ B, A x y := by
      have eq := (sum_eq_sum_iff_of_le small).mp (le_antisymm (sum_le_sum small)
        ((sum_le_sum high).trans (reverseCount A B B).ge)) x u
      obtain ⟨y,t⟩ := card_pos.mp (show 0 < (B.filter (A x)).card by omega)
      exact ⟨y,mem_filter.mp t⟩
    obtain ⟨f,d,g⟩ := boundedOutPaint o small
    let H := B.filter (fun x => f x = 2)
    have sub : H ⊆ B := filter_subset _ _
    refine ⟨H,sub,⟨f,?_,?_⟩,?_,?_⟩
    · intro x u
      obtain ⟨v,t⟩ := mem_sdiff.mp u
      have := d x v
      have : f x ≠ 2 := fun e => t (mem_filter.mpr ⟨v,e⟩)
      omega
    · exact fun _ v _ u => g _ (mem_sdiff.mp v).1 _ (mem_sdiff.mp u).1
    · exact fun _ v _ u e => g _ (sub v) _ (sub u) e
        ((mem_filter.mp v).2.trans (mem_filter.mp u).2.symm)
    intro y v
    obtain ⟨x,u,e⟩ := step y (sub v)
    obtain ⟨w,i,h⟩ := step x u
    exact ⟨x,u,w,i,e,h⟩

theorem Blocks.extra (hx : p+q ≤ X.card) (hy : q ≤ Y.card) (hz : p+q+r ≤ Z.card+1)
    (hp : 0 < p) (i : w ∈ X) (j : w ∉ Y) (k : w ∉ Z) :
    Blocks X Y Z p q r := by
  have u : Blocks Z (X.erase w) Y r (p-1) q := Blocks.greedy (by omega)
    (by rw [card_erase_of_mem i]; omega) hy
  obtain ⟨P,Q,R,l,t,s,d,f,g,e⟩ := u.rotate
  have miss : w ∉ P ∪ Q ∪ R := by
    have a : w ∉ P := fun v => (mem_erase.mp (l v)).1 rfl
    have b : w ∉ Q := fun v => j (t v)
    have c : w ∉ R := fun v => k (s v)
    simp [a,b,c]
  have a : w ∉ P := fun v => (mem_erase.mp (l v)).1 rfl
  refine ⟨insert w P,Q,R,insert_subset i (l.trans (erase_subset _ _)),t,s,?_,f,g,?_⟩
  · rw [card_insert_of_notMem a]; omega
  rw [insert_union,insert_union,card_insert_of_notMem miss]
  omega

theorem forkStrong (o : Asym A) (sum : p+q+r = m) (hp : 0 < p) (hr : 0 < r)
    (u : x ∈ U) (v : y ∈ U) (t : z ∈ U) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : m ≤ (U.filter (A x)).card) (dy : m ≤ (U.filter (A y)).card)
    (dz : m-1 ≤ (U.filter (A z)).card)
    (free : ¬A x z) (back : (U.filter (A z)).card = m-1 → ¬A z x) :
    OutFork A U p q r := by
  have i : m ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o e dx (fun _ => free)
  have j : q ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o q (by omega)
  have k : m-1 ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact threeRoom o g dz back
  refine ⟨x,u,y,v,z,t,d,e,g,?_⟩
  have h : Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A z) \ {z,x,y})
      (U.filter (A y) \ {z,x,y}) p r q := Blocks.greedy (by omega) (by omega) j
  exact h.swapXZ.rotate.rotate

theorem forkTwoPaint (o : Asym A) (sum : p+q+r = m) (hp : 0 < p) (hr : 0 < r)
    (no : ¬OutFork A U p q r) : Paint A U (2*m+1) := by
  let B := U.filter (fun t => m ≤ (U.filter (A t)).card)
  have bu : B ⊆ U := filter_subset _ _
  have large (x) (i : x ∈ B) : m ≤ (U.filter (A x)).card := (mem_filter.mp i).2
  have small (y) (j : y ∈ B) : (B.filter (A y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x l z t
    obtain ⟨i,e⟩ := mem_filter.mp l
    obtain ⟨k,g⟩ := mem_filter.mp t
    by_contra d
    have xx := large x i
    have yy := large y j
    have zz := large z k
    by_cases a : A x z
    · exact no (forkStrong o sum hp hr (bu k) (bu j) (bu i) (Ne.symm d) g e zz yy
        (by omega) (o _ _ a) (by omega))
    exact no (forkStrong o sum hp hr (bu i) (bu j) (bu k) d e g xx yy
      (by omega) a (by omega))
  obtain ⟨H,hb,two,ind,walk⟩ := specialColor o small
  let L := U \ (B \ H)
  have hl : H ⊆ L := fun _ i =>
    mem_sdiff.mpr ⟨bu (hb i),fun e => (mem_sdiff.mp e).2 i⟩
  have away (z) (t : z ∈ L \ H) : z ∉ B :=
    fun i => (mem_sdiff.mp (mem_sdiff.mp t).1).2 (mem_sdiff.mpr ⟨i,(mem_sdiff.mp t).2⟩)
  have low (z) (t : z ∈ L \ H) : (U.filter (A z)).card ≤ m-1 := by
    have : ¬m ≤ (U.filter (A z)).card :=
      fun h => away z t (mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp t).1).1,h⟩)
    omega
  by_contra fail
  have bad : ¬Paint A L (2*(m-1)+1) :=
    fun t => fail ((splitColors two t).mono Subset.rfl (by omega))
  obtain ⟨K,s,⟨z,t⟩,reg⟩ := contactCore o hl ind (fun i l =>
    (card_le_card (filter_subset_filter (A i) sdiff_subset)).trans (low i l)) bad
  obtain ⟨dz,y,v,g⟩ := reg z t
  have ku : K ⊆ U := s.trans (sdiff_subset.trans sdiff_subset)
  have close := eq_of_subset_of_card_le (filter_subset_filter (A z) ku)
    ((low z (s t)).trans dz.ge)
  have never (a) (j : a ∈ B) (e : A z a) : False := by
    have i : a ∈ U.filter (A z) := mem_filter.mpr ⟨bu j,e⟩
    rw [← close] at i
    exact away a (s (mem_filter.mp i).1) j
  obtain ⟨x,u,w,i,e,f⟩ := walk y v
  have d : x ≠ z := fun h => away z (s t) (h ▸ u)
  have dx := large x u
  have dy := large y (hb v)
  have cz : m-1 ≤ (U.filter (A z)).card := by rw [← close,dz]
  by_cases a : A x z
  · have xi : m-1 ≤ (U.filter (A x) \ {z,x,y}).card :=
      threeRoom o e (by omega) (by omega)
    have yi : q ≤ (U.filter (A y) \ {z,x,y}).card := by
      rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
      exact roomTwo o q (by omega)
    have zi : m-1 ≤ (U.filter (A z) \ {z,x,y}).card := by
      rw [insert_comm z x]
      exact threeRoom o g cz (fun _ => never x u)
    have wx : w ∈ U.filter (A x) \ {z,x,y} := by
      have wz : w ≠ z := fun h => away z (s t) (h ▸ i)
      have wy : w ≠ y := by rintro rfl; exact o _ _ e f
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨bu i,f⟩,by simp [wz,wy,(o.ne f).symm]⟩
    have wy : ¬A y w := fun h => o.ne f (card_le_one.mp (small y (hb v))
      _ (mem_filter.mpr ⟨u,e⟩) _ (mem_filter.mpr ⟨i,h⟩))
    exact no ⟨x,bu u,y,bu (hb v),z,ku t,d,e,g,Blocks.extra (by omega) yi (by omega)
      hp wx (fun j => wy (mem_filter.mp (mem_sdiff.mp j).1).2)
      (fun j => never w i (mem_filter.mp (mem_sdiff.mp j).1).2)⟩
  exact no (forkStrong o sum hp hr (bu u) (bu (hb v)) (ku t) d e g dx dy cz a
    (fun _ => never x u))

/-- When only x has a nonzero endpoint demand, the other endpoint z is
an additional leaf at y. Tightness forces the arc x → z. -/
theorem oneForkRule (o : Asym A) (sum : p+q = m) (hp : 0 < p)
    (no : ¬OutFork A U p q 0)
    (u : x ∈ U) (v : y ∈ U) (t : z ∈ U) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : m ≤ (U.filter (A x)).card) (dy : m < (U.filter (A y)).card) :
    (U.filter (A x)).card = m ∧ A x z := by
  have h : q ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o q (by omega)
  have fail (f : (U.filter (A x)).card = m → ¬A x z) : False := by
    apply no
    refine ⟨x,u,y,v,z,t,d,e,g,?_⟩
    have l : m ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o e dx f
    apply Blocks.greedy <;> omega
  have a : (U.filter (A x)).card = m := by
    by_contra b
    exact fail (fun t => (b t).elim)
  exact ⟨a,Classical.byContradiction fun b => fail (fun _ => b)⟩

theorem forkOnePaint (o : Asym A) (sum : p+q = m) (hp : 0 < p)
    (no : ¬OutFork A U p q 0) : Paint A U (2*m+1) := by
  let B := U.filter (fun y => m < (U.filter (A y)).card)
  have bu : B ⊆ U := filter_subset _ _
  have large (y) (i : y ∈ B) : m < (U.filter (A y)).card := (mem_filter.mp i).2
  have extra (y) (v : y ∈ B) (x : V) : ∃ z ∈ U, x ≠ z ∧ A y z := by
    have d := large y v
    obtain ⟨z,t,h⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < (U.filter (A y)).card by rw [card_singleton]; omega)
    exact ⟨z,(mem_filter.mp t).1,fun e => h (mem_singleton.mpr e.symm),(mem_filter.mp t).2⟩
  have ind (y) (v : y ∈ B) (x) (u : x ∈ B) (e : A y x) : False := by
    obtain ⟨z,t,d,g⟩ := extra y v x
    exact (large x u).ne (oneForkRule o sum hp no (bu u) (bu v) t d e g
      (large x u).le (large y v)).1.symm
  have low (x) (u : x ∈ U \ B) : (U.filter (A x)).card ≤ m :=
    le_of_not_gt fun h => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,h⟩)
  by_contra bad
  obtain ⟨K,s,⟨x,i⟩,reg⟩ := contactCore o bu ind low bad
  have ku : K ⊆ U := s.trans sdiff_subset
  obtain ⟨dx,y,v,e⟩ := reg x i
  have close := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
    ((low x (s i)).trans dx.ge)
  obtain ⟨z,t,d,g⟩ := extra y v x
  have h := (oneForkRule o sum hp no (ku i) (bu v) t d e g (by rw [← close,dx]) (large y v)).2
  have u : z ∈ U.filter (A x) := mem_filter.mpr ⟨t,h⟩
  rw [← close] at u
  have dz := (reg _ (mem_filter.mp u).1).1.ge.trans
    (card_le_card (filter_subset_filter (A z) ku))
  exact o _ _ h (oneForkRule o sum hp no t (bu v) (ku i) d.symm g e dz (large y v)).2

theorem sourcePaint (o : Asym A) (active : 0 < p+r) (no : ¬OutFork A U p q r) :
    Paint A U (2*(p+q+r)+1) := by
  by_cases pj : p = 0
  · subst p
    have g := forkOnePaint o rfl (by omega : 0 < r)
      (show ¬OutFork A U r q 0 from fun h => no h.swap)
    exact g.mono Subset.rfl (by omega)
  by_cases rj : r = 0
  · subst r
    exact forkOnePaint (p := p) (q := q) o rfl (by omega) no
  exact forkTwoPaint o rfl (by omega) (by omega) no

/-- The extension by the second sign does not use the directions of the
two spine arcs. -/
theorem Blocks.finish (o : Asym A) (sub : U ⊆ S)
    (u : x ∈ U) (v : y ∈ U) (w : z ∈ U)
    (h : Blocks (U.filter (A x) \ {z,x,y}) (U.filter (A y) \ {z,x,y})
      (U.filter (A z) \ {z,x,y}) p q r)
    (deg : ∀ t ∈ U, p+q+r+(a+b+c)+2 ≤ (S.filter (flip A t)).card) :
    ∃ P Q R I J K : Finset V,
      P ⊆ S.filter (A x) \ {z,x,y} ∧ Q ⊆ S.filter (A y) \ {z,x,y} ∧
      R ⊆ S.filter (A z) \ {z,x,y} ∧ I ⊆ S.filter (flip A x) \ {z,x,y} ∧
      J ⊆ S.filter (flip A y) \ {z,x,y} ∧ K ⊆ S.filter (flip A z) \ {z,x,y} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ I.card = a ∧ J.card = b ∧ K.card = c ∧
      (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c) := by
  obtain ⟨P,Q,R,i,j,k,l,f,t,d⟩ := h
  have rev : Asym (flip A) := fun i j => o j i
  have inc (a) : U.filter (A a) \ {z,x,y} ⊆ S.filter (A a) \ {z,x,y} := by
    intro b m
    obtain ⟨m',o⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub m',o⟩
  have hx : p+q+r+(a+b+c) ≤ (S.filter (flip A x) \ {z,x,y}).card := roomTwo rev _ (deg x u)
  have hy : p+q+r+(a+b+c) ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo rev _ (deg y v)
  have hz : p+q+r+(a+b+c) ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo rev _ (deg z w)
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (P ∪ Q ∪ R) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (P ∪ Q ∪ R ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) (P ∪ Q ∪ R ∪ I ∪ J) c (by omega)
  exact ⟨P,Q,R,I,J,K,i.trans (inc x),j.trans (inc y),
    k.trans (inc z),hI,hJ,hK,l,f,t,sI,sJ,sK,by omega⟩


theorem OutFork.complete (o : Asym A) (sub : U ⊆ S) (h : OutFork A U p q r)
    (deg : ∀ t ∈ U, p+q+r+(a+b+c)+2 ≤ (S.filter (flip A t)).card) :
    SourceRealized A S p q r a b c := by
  obtain ⟨x,u,y,v,z,w,d,e,g,t⟩ := h
  exact ⟨x,sub u,y,sub v,z,sub w,d,e,g,Blocks.finish o sub u v w t deg⟩

theorem InFork.complete (o : Asym A) (sub : U ⊆ S) (h : InFork (flip A) U a b c)
    (deg : ∀ t ∈ U, a+b+c+(p+q+r)+2 ≤ (S.filter (A t)).card) :
    SourceRealized A S p q r a b c := by
  obtain ⟨x,u,y,v,z,w,d,e,g,t⟩ := h
  have rev : Asym (flip A) := fun i j => o j i
  obtain ⟨I,J,K,P,Q,R,i,j,k,l,f,h1,i1,j1,k1,l1,f1,h2,h3⟩ := Blocks.finish rev sub u v w t deg
  refine ⟨x,sub u,y,sub v,z,sub w,d,e,g,P,Q,R,I,J,K,l,f,h1,i,j,k,l1,f1,h2,i1,j1,k1,?_⟩
  rw [show P ∪ Q ∪ R ∪ I ∪ J ∪ K = I ∪ J ∪ K ∪ P ∪ Q ∪ R by ac_rfl,h3]
  omega

theorem OutFork.alone (h : OutFork A S p q r) :
    SourceRealized A S p q r 0 0 0 := by
  obtain ⟨x,u,y,v,z,w,d,e,g,P,Q,R,i,j,k,l,f,h1,h2⟩ := h
  exact ⟨x,u,y,v,z,w,d,e,g,P,Q,R,∅,∅,∅,i,j,k,empty_subset _,empty_subset _,empty_subset _,
    l,f,h1,rfl,rfl,rfl,by simpa using h2⟩

theorem sourceEmpty (o : Asym A) (a b c : ℕ)
    (high : ¬Paint A S (2*(0+0+0+(a+b+c))+3)) :
    SourceRealized A S 0 0 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have h : InFork (flip A) S a b c := by
    by_contra no
    by_cases pos : 0 < a+b+c
    · exact high ((sinkAll rev pos no).rev.mono Subset.rfl (by omega))
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst a b c
    apply high
    apply boundedOutPaint (m := 1) o
    intro y v
    by_contra! h
    obtain ⟨x,u,z,w,d⟩ := doublePick (show 2 ≤ (S.filter (A y)).card from h)
    obtain ⟨mx,e⟩ := mem_filter.mp u
    obtain ⟨mz,g⟩ := mem_filter.mp w
    exact no ⟨x,mx,y,v,z,mz,d.symm,e,g,Blocks.greedy (by omega) (by omega) (by omega)⟩
  obtain ⟨x,u,y,v,z,w,d,e,g,I,J,K,i,j,k,l,f,h1,h2⟩ := h
  exact ⟨x,u,y,v,z,w,d,e,g,∅,∅,∅,I,J,K,empty_subset _,empty_subset _,empty_subset _,i,j,k,
    rfl,rfl,rfl,l,f,h1,by simpa using h2⟩

/-- A source in the middle and at least one outward request at an endpoint.
The incoming demands a,b,c are unrestricted. -/
theorem sourceSpine (o : Asym A) (p q r a b c : ℕ) (active : 0 < p+r)
    (high : ¬Paint A S (2*(p+q+r+(a+b+c))+3)) : SourceRealized A S p q r a b c := by
  by_cases pos : 0 < a+b+c
  case neg =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst a b c
    apply OutFork.alone
    by_contra no
    exact high ((sourcePaint o active no).mono Subset.rfl (by omega))
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+(a+b+c)+1)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have first : Paint A U (2*(p+q+r)+1) := by
    apply sourcePaint o active
    intro copied
    apply no
    apply OutFork.complete o ((filter_subset _ _).trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_filter.mp m
    have l := deg x u
    unfold bothDeg at l
    have := card_le_card (filter_subset_filter (flip A x) s)
    omega
  have second : Paint (flip A) (D \ U) (2*(a+b+c)+2) := by
    apply sinkAll rev pos
    intro copied
    apply no
    apply InFork.complete o (sdiff_subset.trans s) copied
    intro x m
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    have l : ¬(D.filter (A x)).card ≤ p+q+r+(a+b+c)+1 := fun d => t (mem_filter.mpr ⟨u,d⟩)
    have := card_le_card (filter_subset_filter (A x) s)
    change a+b+c+(p+q+r)+2 ≤ (S.filter (A x)).card
    omega
  exact h ((splitColors first second.rev).mono Subset.rfl (by omega))

end ChainStar
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S X Y Z : Finset V}
    {x y z : V} {a b c q : ℕ}

theorem centerLists (o : Asym A) (hq : q < b) (ac : 0 < a) (d : x ≠ z)
    (xy : A y x) (zy : A y z) (nx : ¬A z x)
    (dx : a+b+c ≤ (S.filter (flip A x)).card)
    (dy : a+b+c ≤ (S.filter (flip A y)).card)
    (dz : a+b+c ≤ (S.filter (flip A z)).card)
    (big : a+b+c+q+2 ≤ (S.filter (A y)).card ∨ a+b+c+q+2 ≤ (S.filter (flip A y)).card)
    (deg : q+2 ≤ (S.filter (A y)).card)
    (u : x ∈ S) (v : y ∈ S) (w : z ∈ S) :
    SourceRealized A S 0 q 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have ox (m) (t : m+2 ≤ (S.filter (A y)).card) :
      m ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o _ t
  rcases big with big|big
  · obtain ⟨I,J,K,si,sj,sk,ai,bj,ck,tot⟩ := sinkSelect (A := flip A) (p := a)
      (q := b) (r := c) (x := x) (y := y) (z := z) rev (by omega) xy zy nx
      (.inl ac) dx dy dz
    obtain ⟨Q,sq,eq,sz⟩ := selectBlock (S.filter (A y) \ {z,x,y}) (I ∪ J ∪ K) q
      (by have := ox (a+b+c+q) big; omega)
    refine ⟨x,u,y,v,z,w,d,xy,zy,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,sk,
      rfl,eq,rfl,ai,bj,ck,?_⟩
    simp only [empty_union,union_empty]
    rw [show Q ∪ I ∪ J ∪ K = I ∪ J ∪ K ∪ Q by ac_rfl]
    omega
  obtain ⟨Q,sq,eq⟩ := exists_subset_card_eq (ox q deg)
  have cx : q+c+a ≤ (S.filter (flip A x) \ {z,x,y}).card := by
    have h : S.filter (flip A x) ∩ {z,x,y} ⊆ ({y} : Finset V) := by
      intro t m
      obtain ⟨b1,c1⟩ := mem_inter.mp m
      have g := (mem_filter.mp b1).2
      simp only [mem_insert,mem_singleton] at c1 ⊢
      rcases c1 with rfl|rfl|e
      · exact (nx g).elim
      · exact (o.ne g rfl).elim
      exact e
    have l := card_le_card h
    rw [card_singleton] at l
    have := card_sdiff_add_card_inter (S.filter (flip A x)) ({z,x,y} : Finset V)
    omega
  have cz : q+c ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    apply roomTwo rev
    omega
  have cy : q+c+a+b ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    apply roomTwo rev
    omega
  obtain ⟨K,sk,ck,t⟩ := selectBlock (S.filter (flip A z) \ {z,x,y}) Q c (by omega)
  obtain ⟨I,si,ai,j⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (Q ∪ K) a (by omega)
  obtain ⟨J,sj,bj,l⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (Q ∪ K ∪ I) b (by omega)
  refine ⟨x,u,y,v,z,w,d,xy,zy,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,sk,
    rfl,eq,rfl,ai,bj,ck,?_⟩
  simp only [empty_union,union_empty]
  rw [show Q ∪ I ∪ J ∪ K = Q ∪ K ∪ I ∪ J by ac_rfl]
  omega

theorem SourceRealized.exchange (h : SourceRealized A S 0 q 0 c b a) :
    SourceRealized A S 0 q 0 a b c := by
  obtain ⟨x,u,y,v,z,w,d,xy,zy,P,Q,R,I,J,K,i,j,k,l,m,n,r,s,t,e,f,g,h⟩ := h
  refine ⟨z,w,y,v,x,u,d.symm,zy,xy,P,Q,R,K,J,I,?_⟩
  rw [show ({x,z,y} : Finset V) = {z,x,y} by ext; simp; tauto]
  rw [card_eq_zero.mp r] at i ⊢
  rw [card_eq_zero.mp t] at k ⊢
  refine ⟨empty_subset _,j,empty_subset _,n,m,l,rfl,s,rfl,g,f,e,?_⟩
  rw [card_eq_zero.mp r,card_eq_zero.mp t] at h
  rw [show (∅ : Finset V) ∪ Q ∪ ∅ ∪ K ∪ J ∪ I = ∅ ∪ Q ∪ ∅ ∪ I ∪ J ∪ K by ac_rfl]
  omega

theorem centerDominant (o : Asym A) (ha : 0 < a) (hc : 0 < c) (hb : q < b)
    (high : ¬Paint A S (2*(0+q+0+(a+b+c))+3)) : SourceRealized A S 0 q 0 a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let U := D.filter fun x => a+b+c ≤ (S.filter (flip A x)).card
  have us : U ⊆ S := (filter_subset _ _).trans s
  have good {t} (e : t ∈ U) : a+b+c ≤ (S.filter (flip A t)).card := (mem_filter.mp e).2
  by_contra no
  have lo : Paint (flip A) (D \ U) (2*(a+b+c-1)+1) := by
    apply boundedOutPaint (fun i j => o j i)
    intro t v
    have m := mem_sdiff.mp v
    have e : ¬a+b+c ≤ (S.filter (flip A t)).card :=
      fun l => m.2 (mem_filter.mpr ⟨m.1,l⟩)
    exact (card_le_card (filter_subset_filter (flip A t) (sdiff_subset.trans s))).trans (by omega)
  have top : Paint A U (2*(q+1)+1) := by
    apply boundedOutPaint o
    intro y v
    by_contra! g
    obtain ⟨x,m,z,n,d⟩ := doublePick (show 2 ≤ (U.filter (A y)).card by omega)
    obtain ⟨u,xy⟩ := mem_filter.mp m
    obtain ⟨w,zy⟩ := mem_filter.mp n
    have l := deg y (mem_filter.mp v).1
    unfold bothDeg at l
    have := card_le_card (filter_subset_filter (A y) s)
    have := card_le_card (filter_subset_filter (flip A y) s)
    have t : q+2 ≤ (S.filter (A y)).card :=
      le_trans g (card_le_card (filter_subset_filter _ us))
    by_cases nx : A z x
    · apply no
      apply SourceRealized.exchange
      have t1 := good u
      have t2 := good v
      have t3 := good w
      exact centerLists o hb hc d zy xy (o _ _ nx) (by omega) (by omega) (by omega)
        (by omega) t (us w) (us v) (us u)
    exact no (centerLists o hb ha d.symm xy zy nx (good u) (good v) (good w)
      (by omega) t (us u) (us v) (us w))
  exact h ((splitColors top lo.rev).mono Subset.rfl (by omega))
end ChainStar

/-!
# Overlapping palettes for the remaining source profile of Burr's H2

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
A source at the center with outgoing leaves only there and incoming
demands at all three positions. This is a partial result for Burr.
-/
namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B K R : Finset V}
  {x y z w : V} {a b c q n r : ℕ}

/-- Extend r colors on B to n colors on a disjoint set U with contacts
only from U into B. Charge at most r colors for the contacts of a vertex. -/
theorem shareColors (o : Asym A) (col : Paint A B r) (budget : r ≤ n)
    (dis : Disjoint U B) (away : ∀ t ∈ B, ∀ i ∈ U, ¬A t i)
    (cost : ∀ i ∈ U, 2*(U.filter (A i)).card + min r (B.filter (A i)).card < n) :
    Paint A (U ∪ B) n := by
  have extend (K : Finset V) (s : K ⊆ U) :
      ∃ f : V → ℕ, (∀ i ∈ B, f i < r) ∧ (∀ i ∈ K ∪ B, f i < n) ∧
      ∀ i ∈ K ∪ B, ∀ j ∈ K ∪ B, A i j → f i ≠ f j := by
    induction K using Finset.strongInductionOn with
    | _ K ih =>
      by_cases h : K.Nonempty
      case neg =>
        rw [not_nonempty_iff_eq_empty.mp h,empty_union]
        obtain ⟨f,l,g⟩ := col
        exact ⟨f,l,fun i u => (l i u).trans_le budget,g⟩
      have point : ∃ i ∈ K, bothDeg A K i ≤ 2*(K.filter (A i)).card := by
        by_contra! bad
        have d := sum_lt_sum_of_nonempty h bad
        rw [← mul_sum,bothMass] at d
        exact lt_irrefl _ d
      obtain ⟨i,u,d⟩ := point
      obtain ⟨f,l,t,g⟩ := ih _ (erase_ssubset u) ((erase_subset _ _).trans s)
      let X := (K.filter (A i) ∪ K.filter (flip A i)).image f
      let Y := (B.filter (A i)).image f
      have dx : X.card ≤ bothDeg A K i := card_image_le.trans (card_union_le _ _)
      have dy : Y.card ≤ min r (B.filter (A i)).card := by
        refine le_min ?_ card_image_le
        have sy : Y ⊆ range r := by
          intro j m
          obtain ⟨a,v,rfl⟩ := mem_image.mp m
          exact mem_range.mpr (l a (mem_filter.mp v).1)
        simpa only [card_range] using card_le_card sy
      have bd := card_le_card (filter_subset_filter (A i) s)
      have lim : (X ∪ Y).card < (range n).card := by
        rw [card_range]
        have := cost i (s u)
        have := card_union_le X Y
        omega
      obtain ⟨k,p,bad⟩ := exists_mem_notMem_of_card_lt_card lim
      have safe (j) (v : j ∈ K ∪ B) (e : A i j ∨ A j i) : f j ≠ k := by
        intro eq
        apply bad
        rcases mem_union.mp v with w|w
        · apply mem_union_left
          exact mem_image.mpr ⟨j,e.elim (fun a => mem_union_left _ (mem_filter.mpr ⟨w,a⟩))
            (fun a => mem_union_right _ (mem_filter.mpr ⟨w,a⟩)),eq⟩
        exact mem_union_right _ (mem_image.mpr
          ⟨j,mem_filter.mpr ⟨w,e.resolve_right (away j w i (s u))⟩,eq⟩)
      have old {j} (v : j ∈ K ∪ B) (hj : j ≠ i) : j ∈ K.erase i ∪ B :=
        (mem_union.mp v).elim (fun w => mem_union_left _ (mem_erase.mpr ⟨hj,w⟩))
          (mem_union_right _)
      refine ⟨Function.update f i k,?_,?_,?_⟩
      · intro j v
        have hj : j ≠ i := by rintro rfl; exact disjoint_left.mp dis (s u) v
        rw [Function.update_of_ne hj]
        exact l j v
      · intro j v
        by_cases e : j = i
        · subst j; rw [Function.update_self]; exact mem_range.mp p
        rw [Function.update_of_ne e]
        exact t _ (old v e)
      intro j v a w e
      by_cases ji : j = i
      · subst j
        rw [Function.update_self,Function.update_of_ne (o.ne e).symm]
        exact (safe a w (.inl e)).symm
      rw [Function.update_of_ne ji]
      by_cases ai : a = i
      · subst a
        rw [Function.update_self]
        exact safe j v (.inr e)
      rw [Function.update_of_ne ai]
      exact g j (old v ji) a (old w ai) e
  obtain ⟨f,_,l,g⟩ := extend U Subset.rfl
  exact ⟨f,l,g⟩

theorem highCenterOut (o : Asym A) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : a+b+c ≤ (S.filter (flip A x)).card)
    (dy : a+b+c ≤ (S.filter (flip A y)).card)
    (dz : a+b+c ≤ (S.filter (flip A z)).card)
    (big : q+(a+b+c)+2 ≤ (S.filter (A y)).card) :
    SourceRealized A S 0 q 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have lists : Blocks (S.filter (flip A x) \ {z,x,y}) (S.filter (flip A y) \ {z,x,y})
      (S.filter (flip A z) \ {z,x,y}) a b c := by
    by_cases h : A z x
    · have l := sinkSelect (U := S) (A := flip A) (x := z) (y := y) (z := x)
        (p := c) (q := b) (r := a) rev hb g e (o _ _ h) (.inl hc)
        (by omega) (by omega) (by omega)
      rw [insert_comm x z] at l
      exact l.swapXZ
    exact sinkSelect (A := flip A) rev hb e g h (.inl ha) dx dy dz
  obtain ⟨I,J,K,si,sj,sk,ai,bj,ck,tot⟩ := lists
  have cap : q+(a+b+c) ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o _ big
  obtain ⟨Q,sq,eq,sz⟩ := selectBlock (S.filter (A y) \ {z,x,y}) (I ∪ J ∪ K) q (by omega)
  refine ⟨x,u,y,v,z,t,d,e,g,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,sk,
    rfl,eq,rfl,ai,bj,ck,?_⟩
  simp only [empty_union,union_empty]
  rw [show Q ∪ I ∪ J ∪ K = I ∪ J ∪ K ∪ Q by ac_rfl]
  omega

/-- If only two high-indegree positions are known, an incoming block
at the third position disjoint from the chosen outward leaves suffices. -/
theorem highCenterIn (o : Asym A)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : q+(a+b+c)+2 ≤ (S.filter (flip A x)).card)
    (dy : q+(a+b+c)+2 ≤ (S.filter (flip A y)).card)
    {Q : Finset V} (sq : Q ⊆ S.filter (A y) \ {z,x,y}) (eq : Q.card = q)
    (space : c ≤ ((S.filter (flip A z) \ {z,x,y}) \ Q).card) :
    SourceRealized A S 0 q 0 a b c := by
  have rev : Asym (flip A) := fun i j => o j i
  have cx : q+(a+b+c) ≤ (S.filter (flip A x) \ {z,x,y}).card := roomTwo rev _ dx
  have cy : q+(a+b+c) ≤ (S.filter (flip A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo rev _ dy
  obtain ⟨K,h,ck⟩ := exists_subset_card_eq space
  have dis : Disjoint Q K := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (h j)).2 i
  have cl := card_union_of_disjoint dis
  obtain ⟨I,si,ai,j⟩ := selectBlock (S.filter (flip A x) \ {z,x,y}) (Q ∪ K) a (by omega)
  obtain ⟨J,sj,bj,l⟩ := selectBlock (S.filter (flip A y) \ {z,x,y}) (Q ∪ K ∪ I) b (by omega)
  refine ⟨x,u,y,v,z,t,d,e,g,∅,Q,∅,I,J,K,empty_subset _,sq,empty_subset _,si,sj,
    h.trans sdiff_subset,rfl,eq,rfl,ai,bj,ck,?_⟩
  simp only [empty_union,union_empty]
  rw [show Q ∪ I ∪ J ∪ K = Q ∪ K ∪ I ∪ J by ac_rfl]
  omega

theorem fullTriple (o : Asym A)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : q+(a+b+c)+2 ≤ (S.filter (flip A x)).card)
    (dy : q+(a+b+c)+2 ≤ (S.filter (flip A y)).card)
    (dz : q+(a+b+c)+2 ≤ (S.filter (flip A z)).card)
    (hi : q+2 ≤ (S.filter (A y)).card) :
    SourceRealized A S 0 q 0 a b c := by
  have cap : q ≤ (S.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o _ hi
  obtain ⟨Q,sq,eq⟩ := exists_subset_card_eq cap
  apply highCenterIn o u v t d e g dx dy sq eq
  have h : q+(a+b+c) ≤ (S.filter (flip A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact roomTwo (A := flip A) (fun i j => o j i) _ dz
  have := card_sdiff_add_card_inter (S.filter (flip A z) \ {z,x,y}) Q
  have := card_le_card (show (S.filter (flip A z) \ {z,x,y}) ∩ Q ⊆ Q from inter_subset_right)
  omega

theorem unitContact (o : Asym A) (ha : 0 < a) (hb : 0 < b)
    (u : x ∈ S) (v : y ∈ S) (t : z ∈ S) (d : x ≠ z) (e : A y x) (g : A y z)
    (dx : 1+(a+b+c)+2 ≤ (S.filter (flip A x)).card)
    (dy : 1+(a+b+c)+2 ≤ (S.filter (flip A y)).card)
    (dz : a+b+c ≤ (S.filter (flip A z)).card)
    (l : w ∈ S) (f : A y w) (wx : w ≠ x) (wz : w ≠ z) (nz : ¬A w z) :
    SourceRealized A S 0 1 0 a b c := by
  have sq : ({w} : Finset V) ⊆ S.filter (A y) \ {z,x,y} :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,f⟩,
      by simp [wx,wz,(o.ne f).symm]⟩)
  apply highCenterIn o u v t d e g dx dy sq (card_singleton _)
  have dis : Disjoint (S.filter (flip A z) \ {z,x,y}) ({w} : Finset V) := by
    apply disjoint_left.mpr
    intro j i k
    obtain rfl := mem_singleton.mp k
    exact nz (mem_filter.mp (mem_sdiff.mp i).1).2
  rw [sdiff_eq_self_of_disjoint dis,insert_comm z x]
  exact roomTwo (A := flip A) (fun i j => o j i) c (by omega)

/-- With no copy, three common colors suffice for R. A vertex of U with
two successors in U has low global outdegree. The one-leaf tie is broken
by choosing the two contacts in the order allowed by asymmetry. -/
theorem sharedSource (o : Asym A) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (us : U ⊆ S) (rs : R ⊆ S) (dis : Disjoint U R)
    (hi : ∀ i ∈ U, q+(a+b+c)+2 ≤ (S.filter (flip A i)).card)
    (lo : ∀ i ∈ R, a+b+c ≤ (S.filter (flip A i)).card)
    (col : Paint A R 3) (away : ∀ i ∈ R, ∀ j ∈ U, ¬A i j)
    (no : ¬SourceRealized A S 0 q 0 a b c) :
    Paint A (U ∪ R) (2*q+3) := by
  apply shareColors o col (by omega) dis away
  intro y v
  by_cases many : 2 ≤ (U.filter (A y)).card
  · obtain ⟨x,m,z,j,d⟩ := doublePick many
    obtain ⟨u,e⟩ := mem_filter.mp m
    obtain ⟨t,g⟩ := mem_filter.mp j
    have bd : ¬q+2 ≤ (S.filter (A y)).card := fun h =>
      no (fullTriple o (us u) (us v) (us t) d.symm e g (hi _ u) (hi _ v) (hi _ t) h)
    have dj : Disjoint (U.filter (A y)) (R.filter (A y)) :=
      dis.mono (filter_subset _ _) (filter_subset _ _)
    have sub := union_subset (filter_subset_filter (A y) us) (filter_subset_filter (A y) rs)
    have sum := card_le_card sub
    rw [card_union_of_disjoint dj] at sum
    omega
  by_cases extra : q = 1
  case neg => omega
  subst q
  by_cases empty : (U.filter (A y)).card = 0
  · omega
  obtain ⟨x,m⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨u,e⟩ := mem_filter.mp m
  by_contra! bad
  obtain ⟨z,j,w,l,d⟩ := doublePick (show 2 ≤ (R.filter (A y)).card by omega)
  obtain ⟨t,g⟩ := mem_filter.mp j
  obtain ⟨i,f⟩ := mem_filter.mp l
  have xz : x ≠ z := by rintro rfl; exact disjoint_left.mp dis u t
  have xw : x ≠ w := by rintro rfl; exact disjoint_left.mp dis u i
  by_cases z1 : A w z
  · exact no (unitContact o ha hb (us u) (us v) (rs i) xw e f (hi _ u) (hi _ v)
      (lo _ i) (rs t) g xz.symm d.symm (o _ _ z1))
  exact no (unitContact o ha hb (us u) (us v) (rs t) xz e g (hi _ u) (hi _ v)
    (lo _ t) (rs i) f xw.symm d z1)

/-- Separate the vertices of low indegree. Among the remaining vertices
whose outdegree is large, only those pointing to U need an exclusive color. -/
theorem extraSpine (o : Asym A) (q a b c : ℕ)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (high : ¬Paint A S (2*(0+q+0+(a+b+c))+3)) :
    SourceRealized A S 0 q 0 a b c := by
  obtain ⟨D,s,h,deg⟩ := colorCore o high
  let K := D.filter fun i => a+b+c ≤ (S.filter (flip A i)).card
  let U := K.filter fun i => q+(a+b+c)+2 ≤ (S.filter (flip A i)).card
  let W := K \ U
  have kd : K ⊆ D := filter_subset _ _
  have uk : U ⊆ K := filter_subset _ _
  have wk : W ⊆ K := sdiff_subset
  have ks : K ⊆ S := kd.trans s
  have lo (i) (v : i ∈ K) : a+b+c ≤ (S.filter (flip A i)).card := (mem_filter.mp v).2
  have hi (i) (v : i ∈ U) : q+(a+b+c)+2 ≤ (S.filter (flip A i)).card := (mem_filter.mp v).2
  have rev : Asym (flip A) := fun i j => o j i
  have low : Paint (flip A) (D \ K) (2*(a+b+c-1)+1) := by
    apply boundedOutPaint rev
    intro i v
    obtain ⟨j,t⟩ := mem_sdiff.mp v
    have l : ¬a+b+c ≤ (S.filter (flip A i)).card := fun e => t (mem_filter.mpr ⟨j,e⟩)
    exact (card_le_card (filter_subset_filter (flip A i) (sdiff_subset.trans s))).trans
      (by omega)
  by_contra no
  have scarce (y) (v : y ∈ W) : (K.filter (A y)).card ≤ 1 := by
    by_contra! many
    obtain ⟨x,l,z,j,d⟩ := doublePick (show 2 ≤ (K.filter (A y)).card from many)
    obtain ⟨u,e⟩ := mem_filter.mp l
    obtain ⟨t,g⟩ := mem_filter.mp j
    have highOut : q+(a+b+c)+2 ≤ (S.filter (A y)).card := by
      have m := deg _ (kd (wk v))
      have l := card_le_card (filter_subset_filter (flip A y) s)
      have r := card_le_card (filter_subset_filter (A y) s)
      have fail : ¬q+(a+b+c)+2 ≤ (S.filter (flip A y)).card :=
        fun d => (mem_sdiff.mp v).2 (mem_filter.mpr ⟨wk v,d⟩)
      unfold bothDeg at m
      omega
    exact no (highCenterOut o ha hb hc (ks u) (ks (wk v)) (ks t) d.symm e g
      (lo _ u) (lo _ (wk v)) (lo _ t) highOut)
  let B := W.filter fun i => ∃ j ∈ U, A i j
  let R := W \ B
  have bw : B ⊆ W := filter_subset _ _
  have rw' : R ⊆ W := sdiff_subset
  have single : Paint A B 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro i v j t e
    obtain ⟨x,u,g⟩ := (mem_filter.mp v).2
    have eq := card_le_one.mp (scarce i (bw v)) j (mem_filter.mpr ⟨wk (bw t),e⟩)
      x (mem_filter.mpr ⟨uk u,g⟩)
    exact ((mem_sdiff.mp (bw t)).2 (eq.symm ▸ u)).elim
  have col : Paint A R 3 := boundedOutPaint (m := 1) o fun i v =>
    (card_le_card (filter_subset_filter (A i) (rw'.trans wk))).trans (scarce i (rw' v))
  have dis : Disjoint U R :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp (rw' j)).2 i
  have away (i) (v : i ∈ R) (j) (t : j ∈ U) (e : A i j) : False :=
    (mem_sdiff.mp v).2 (mem_filter.mpr ⟨rw' v,j,t,e⟩)
  have common := sharedSource o hq ha hb (uk.trans ks) (rw'.trans (wk.trans ks))
    dis hi (fun i m => lo i (wk (rw' m))) col away no
  have sub : K \ B ⊆ U ∪ R := by
    intro i v
    by_cases t : i ∈ U
    · exact mem_union_left _ t
    obtain ⟨m,w⟩ := mem_sdiff.mp v
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,t⟩,w⟩)
  have top := splitColors single (common.mono sub le_rfl)
  exact h ((splitColors top low.rev).mono Subset.rfl (by omega))

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

/-- The four vertices are in path order. The first four requests are
outgoing and the remaining four incoming. -/
def QuadRealized (A : V → V → Prop) (S : Finset V) (p q r s a b c d : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
    ∃ P Q R T I J K L : Finset V,
      P ⊆ S.filter (A x) \ {x,y,z,w} ∧ Q ⊆ S.filter (A y) \ {x,y,z,w} ∧
      R ⊆ S.filter (A z) \ {x,y,z,w} ∧ T ⊆ S.filter (A w) \ {x,y,z,w} ∧
      I ⊆ S.filter (flip A x) \ {x,y,z,w} ∧ J ⊆ S.filter (flip A y) \ {x,y,z,w} ∧
      K ⊆ S.filter (flip A z) \ {x,y,z,w} ∧ L ⊆ S.filter (flip A w) \ {x,y,z,w} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ T.card = s ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ L.card = d ∧
      (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K ∪ L).card = p+q+r+s+(a+b+c+d)

def QuadBlocks (X Y Z W : Finset V) (p q r s : ℕ) : Prop :=
  ∃ P Q R T : Finset V, P ⊆ X ∧ Q ⊆ Y ∧ R ⊆ Z ∧ T ⊆ W ∧
    P.card = p ∧ Q.card = q ∧ R.card = r ∧ T.card = s ∧
    (P ∪ Q ∪ R ∪ T).card = p+q+r+s

def OutQuad (A : V → V → Prop) (U : Finset V) (p q r s : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
    QuadBlocks (U.filter (A x) \ {x,y,z,w}) (U.filter (A y) \ {x,y,z,w})
      (U.filter (A z) \ {x,y,z,w}) (U.filter (A w) \ {x,y,z,w}) p q r s

theorem QuadBlocks.choose (hx : p ≤ X.card) (hy : p+q ≤ Y.card)
    (hz : p+q+r ≤ Z.card) (hw : p+q+r+s ≤ W.card) : QuadBlocks X Y Z W p q r s := by
  obtain ⟨P,i,l⟩ := exists_subset_card_eq hx
  obtain ⟨Q,j,k,e⟩ := selectBlock Y P q (by omega)
  obtain ⟨R,f,g,t⟩ := selectBlock Z (P ∪ Q) r (by omega)
  obtain ⟨T,u,v,h⟩ := selectBlock W (P ∪ Q ∪ R) s (by omega)
  exact ⟨P,Q,R,T,i,j,f,u,l,k,g,v,by omega⟩

theorem quadRoom {D T : Finset V}
    (d : n + T.card ≤ (U.filter (A x)).card)
    (cut : ∀ u ∈ D, A x u → u ∈ T) : n ≤ (U.filter (A x) \ D).card := by
  have h : U.filter (A x) ∩ D ⊆ T := by
    intro u m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact cut _ b (mem_filter.mp a).2
  have := card_le_card h
  have := card_sdiff_add_card_inter (U.filter (A x)) D
  omega

theorem highQuad (o : Asym A) (sum : p+q+r+s = m) (hs : 0 < s)
    (u : x ∈ U) (v : y ∈ U) (t : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w) (ne : x ≠ w)
    (dx : p = 0 ∨ p+3 ≤ (U.filter (A x)).card)
    (dy : m+1 ≤ (U.filter (A y)).card)
    (dz : m+1 ≤ (U.filter (A z)).card ∨ m ≤ (U.filter (A z)).card ∧ ¬A z x)
    (dw : m ≤ (U.filter (A w) \ {x,y,z,w}).card) : OutQuad A U p q r s := by
  refine ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,QuadBlocks.choose ?_ ?_ ?_ (sum.le.trans dw)⟩
  · rcases dx with rfl|dx
    · exact Nat.zero_le _
    apply quadRoom (T := {y,z,w})
    · have := card_insert_le y {z,w}
      have := card_insert_le z {w}
      rw [card_singleton] at this
      omega
    intro j a g
    exact (mem_insert.mp a).resolve_left (o.ne g).symm
  · apply quadRoom (T := {z,w})
    · have := card_insert_le z {w}
      rw [card_singleton] at this
      omega
    intro j a g
    rcases mem_insert.mp a with rfl | h
    · exact (o _ _ xy g).elim
    exact (mem_insert.mp h).resolve_left (o.ne g).symm
  rcases dz with k | ⟨k,b⟩
  · apply quadRoom (T := {x,w})
    · have := card_insert_le x {w}
      rw [card_singleton] at this
      omega
    intro j a g
    simp only [mem_insert,mem_singleton] at a ⊢
    rcases a with h|rfl|rfl|h
    · exact .inl h
    · exact (o _ _ yz g).elim
    · exact (o.ne g rfl).elim
    exact .inr h
  apply quadRoom (T := {w})
  · rw [card_singleton]; omega
  intro j a g
  simp only [mem_insert,mem_singleton] at a ⊢
  rcases a with rfl|rfl|rfl|h
  · exact (b g).elim
  · exact (o _ _ yz g).elim
  · exact (o.ne g rfl).elim
  exact h

theorem lastQuadRoom (o : Asym A) (zw : A z w)
    (dw : m+1 ≤ (U.filter (A w)).card) (miss : ¬A w x ∨ ¬A w y) :
    m ≤ (U.filter (A w) \ {x,y,z,w}).card := by
  rcases miss with h|h
  · apply quadRoom (T := {y}) (by rwa [card_singleton])
    intro j a g
    simp only [mem_insert,mem_singleton] at a ⊢
    rcases a with rfl|e|rfl|rfl
    · exact (h g).elim
    · exact e
    · exact (o _ _ zw g).elim
    exact (o.ne g rfl).elim
  apply quadRoom (T := {x}) (by rwa [card_singleton])
  intro j a g
  simp only [mem_insert,mem_singleton] at a ⊢
  rcases a with e|rfl|rfl|rfl
  · exact e
  · exact (h g).elim
  · exact (o _ _ zw g).elim
  exact (o.ne g rfl).elim

theorem quadTurn (o : Asym A) (sum : p+q+r+s = m) (hs : 0 < s)
    (sub : B ⊆ U) (big : ∀ x ∈ B, m+1 ≤ (U.filter (A x)).card)
    (start : ∀ x ∈ B, p = 0 ∨ p+3 ≤ (U.filter (A x)).card)
    (u : x ∈ B) (v : y ∈ B) (t : z ∈ B) (l : w ∈ B)
    (xy : A x y) (yz : A y z) (zw : A z w) (ne : x ≠ w) : OutQuad A U p q r s := by
  by_cases back : A w x ∧ A w y
  · exact highQuad o sum hs (sub t) (sub l) (sub u) (sub v) zw back.1 xy
        (o.ne yz).symm (start _ t) (big _ l) (.inl (big _ u))
        (lastQuadRoom o xy (big _ v) (.inr (o _ _ back.2)))
  exact highQuad o sum hs (sub u) (sub v) (sub t) (sub l) xy yz zw ne
    (start _ u) (big _ v) (.inl (big _ t))
    (lastQuadRoom o zw (big _ l) (not_and_or.mp back))


/-- A three-coloring in which each higher color carries a certificate
of an incoming walk. Remove sinks. In the sinkless case each walk of
length three closes, forcing each vertex to have a unique successor. -/
theorem quadClasses (o : Asym A)
    (close : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, A x y → A y z → A z w → x = w) :
    ∃ f : V → ℕ, (∀ x ∈ B, f x < 3) ∧
      (∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y) ∧
      (∀ y ∈ B, 1 ≤ f y → ∃ x ∈ B, A x y) ∧
      (∀ z ∈ B, 2 ≤ f z → ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z) := by
  induction B using Finset.strongInduction with
  | H B ih =>
  by_cases live : ∀ x ∈ B, ∃ y ∈ B, A x y
  · have back (x) (u : x ∈ B) : ∃ y ∈ B, ∃ z ∈ B, A y z ∧ A z x := by
      obtain ⟨y,v,e⟩ := live x u
      obtain ⟨z,t,g⟩ := live y v
      obtain ⟨w,l,i⟩ := live z t
      obtain rfl := close x u y v z t w l e g i
      exact ⟨y,v,z,t,g,i⟩
    have small (x) (u : x ∈ B) : (B.filter (A x)).card ≤ 1 := by
      obtain ⟨y,v,z,t,g,i⟩ := back x u
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ma,ea⟩ := mem_filter.mp ha
      obtain ⟨mb,eb⟩ := mem_filter.mp hb
      exact (close y v z t x u a ma g i ea).symm.trans (close y v z t x u b mb g i eb)
    obtain ⟨f,b,h⟩ := boundedOutPaint o small
    refine ⟨f,b,h,?_,fun x u _ => back x u⟩
    intro x u _
    obtain ⟨y,_,z,t,_,e⟩ := back x u
    exact ⟨z,t,e⟩
  push Not at live
  obtain ⟨w,t,sink⟩ := live
  let D := B.erase w
  have sub : D ⊆ B := erase_subset _ _
  obtain ⟨f,b,h,i,j⟩ := ih D (erase_ssubset t)
    (fun x u y v z r a l => close x (sub u) y (sub v) z (sub r) a (sub l))
  let k : ℕ := if ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y w then 2
    else if ∃ y ∈ B, A y w then 1 else 0
  have lim : k < 3 := by unfold k; split_ifs <;> omega
  have avoid (y) (v : y ∈ D) (e : A y w) : f y ≠ k := by
    intro eq
    by_cases high : 2 ≤ f y
    · obtain ⟨a,u,z,l,az,zy⟩ := j y v high
      have aw := close a (sub u) z (sub l) y (sub v) w t az zy e
      exact sink z (sub l) (aw ▸ az)
    unfold k at eq
    split at eq
    · omega
    next no =>
      rw [if_pos ⟨y,sub v,e⟩] at eq
      obtain ⟨a,u,g⟩ := i y v (by omega)
      exact no ⟨a,sub u,y,sub v,g,e⟩
  refine ⟨Function.update f w k,?_,?_,?_,?_⟩
  · intro y v
    by_cases d : y = w
    · subst y; rwa [Function.update_self]
    rw [Function.update_of_ne d]
    exact b y (mem_erase.mpr ⟨d,v⟩)
  · intro x u y v e
    have d : x ≠ w := fun a => sink y v (a ▸ e)
    have l : x ∈ D := mem_erase.mpr ⟨d,u⟩
    rw [Function.update_of_ne d]
    by_cases a : y = w
    · subst y; rw [Function.update_self]; exact avoid _ l e
    rw [Function.update_of_ne a]
    exact h _ l _ (mem_erase.mpr ⟨a,v⟩) e
  · intro y v e
    by_cases a : y = w
    · subst y
      rw [Function.update_self] at e
      unfold k at e
      split at e
      next g =>
        obtain ⟨_,_,z,l,_,r⟩ := g
        exact ⟨z,l,r⟩
      split at e
      · assumption
      omega
    rw [Function.update_of_ne a] at e
    obtain ⟨z,l,r⟩ := i y (mem_erase.mpr ⟨a,v⟩) e
    exact ⟨z,sub l,r⟩
  intro y v e
  by_cases a : y = w
  · subst y
    rw [Function.update_self] at e
    unfold k at e
    split_ifs at e <;> first | assumption | omega
  rw [Function.update_of_ne a] at e
  obtain ⟨x,u,z,l,r,g⟩ := j y (mem_erase.mpr ⟨a,v⟩) e
  exact ⟨x,sub u,z,sub l,r,g⟩


/-- If every vertex of a set of maximum out-degree m with all m exits
internal avoids contact with the third color, failure of 2m+2 colors
forces a closed m-regular set fed by the second color. -/
theorem quadContact (o : Asym A) (pos : 0 < m) (sub : B ⊆ U)
    {f : V → ℕ} (lim : ∀ x ∈ B, f x < 3)
    (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m)
    (safe : ∀ w ∈ U \ B, m ≤ ((U \ B).filter (A w)).card →
      ∀ z ∈ B, 2 ≤ f z → ¬ A z w)
    (bad : ¬Paint A U (2*m+2)) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ z ∈ K,
      (K.filter (A z)).card = m ∧ ∃ y ∈ B, 1 ≤ f y ∧ A y z := by
  let C := U \ B
  let touch (x : V) (k : ℕ) := ∃ y ∈ B, k ≤ f y ∧ (A x y ∨ A y x)
  let L (x : V) := if touch x 2 then 2*m-1 else if touch x 1 then 2*m else 2*m+1
  have no : ¬RestrictedColor A C L := by
    rintro ⟨g,b,h⟩
    have diff (x) (u : x ∈ C) (y) (v : y ∈ B) (e : A x y ∨ A y x) :
        g x ≠ 2*m+1-f y := by
      have := lim _ v
      have t := b _ u
      unfold L at t
      by_cases d : 2 ≤ f y
      · rw [if_pos (show touch x 2 from ⟨y,v,d,e⟩)] at t; omega
      by_cases i : 1 ≤ f y
      · rw [if_pos (show touch x 1 from ⟨y,v,i,e⟩)] at t
        split at t <;> omega
      split_ifs at t <;> omega
    apply bad
    refine ⟨fun x => if x ∈ B then 2*m+1-f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      · omega
      next a =>
        have := b x (mem_sdiff.mpr ⟨u,a⟩)
        unfold L at this
        split_ifs at this <;> omega
    intro x u y v e
    dsimp only
    split_ifs with a d d
    · have := good x a y d e
      have := lim x a
      have := lim y d
      omega
    · exact (diff y (mem_sdiff.mpr ⟨v,d⟩) x a (.inr e)).symm
    · exact diff x (mem_sdiff.mpr ⟨u,a⟩) y d (.inl e)
    exact h _ (mem_sdiff.mpr ⟨u,a⟩) _ (mem_sdiff.mpr ⟨v,d⟩) e
  obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
  have ku : K ⊆ U := s.trans sdiff_subset
  have cap (x) (u : x ∈ K) : (K.filter (A x)).card ≤ m :=
    (card_le_card (filter_subset_filter _ ku)).trans (low _ (s u))
  have away (x) (u : x ∈ K) (full : m ≤ (K.filter (A x)).card)
      (z) (v : z ∈ B) : ¬A x z := by
    intro e
    have same := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
      ((low _ (s u)).trans full)
    have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub v,e⟩
    rw [← same] at t
    exact (mem_sdiff.mp (s (mem_filter.mp t).1)).2 v
  have weak (x) (u : x ∈ K) (h : touch x 2) : (K.filter (A x)).card < m := by
    by_contra! full
    obtain ⟨z,v,r,e|e⟩ := h
    · exact away x u full z v e
    exact safe _ (s u) (full.trans (card_le_card (filter_subset_filter _ s))) z v r e
  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    apply le_trans _ (deg x u)
    have := cap x u
    unfold L
    split
    next a => have := weak x u a; omega
    split <;> omega
  refine ⟨K,s,?_,?_⟩
  · by_contra! empty
    subst K
    exact hard ⟨fun _ => 0,by simp,by simp⟩
  intro x u
  have eq : 2*(K.filter (A x)).card = bothDeg A K x := by
    apply (sum_eq_sum_iff_of_le le).mp _ x u
    rw [← mul_sum,bothMass]
    rfl
  have h := deg x u
  have l := cap x u
  unfold L at h
  split at h
  next a => have := weak x u a; omega
  split at h
  next a =>
    have full : (K.filter (A x)).card = m := by omega
    obtain ⟨y,v,i,e⟩ := a
    exact ⟨full,y,v,i,e.resolve_left (away x u full.symm.le y v)⟩
  omega

theorem outerRoom {K : Finset V} (o : Asym A) (g : K ⊆ U) (u : x ∉ K) (v : y ∉ K)
    (t : z ∉ K ∨ A z w) (full : m ≤ (K.filter (A w)).card) :
    m ≤ (U.filter (A w) \ {x,y,z,w}).card := by
  apply full.trans
  apply card_le_card
  intro a h
  obtain ⟨l,e⟩ := mem_filter.mp h
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨g l,e⟩,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl)
  · exact u l
  · exact v l
  · exact t.elim (fun b => b l) (fun b => o _ _ e b)
  exact o.ne e rfl


theorem quadWidePaint (o : Asym A) (sum : p+q+r+s = m) (hs : 0 < s)
    (hp : p = 0 ∨ p+2 ≤ m) (miss : ¬OutQuad A U p q r s) :
    Paint A U (2*m+2) := by
  let B := U.filter fun x => m+1 ≤ (U.filter (A x)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (u : x ∈ B) : m+1 ≤ (U.filter (A x)).card := (mem_filter.mp u).2
  have start (x) (u : x ∈ B) : p = 0 ∨ p+3 ≤ (U.filter (A x)).card := by
    have := big _ u
    omega
  have low (x) (u : x ∈ U \ B) : (U.filter (A x)).card ≤ m := by
    obtain ⟨a,b⟩ := mem_sdiff.mp u
    by_contra! e
    exact b (mem_filter.mpr ⟨a,e⟩)
  have close (x) (u : x ∈ B) (y) (v : y ∈ B) (z) (t : z ∈ B) (w) (l : w ∈ B)
      (xy : A x y) (yz : A y z) (zw : A z w) : x = w := by
    by_contra ne
    exact miss (quadTurn o sum hs sub big start u v t l xy yz zw ne)
  obtain ⟨f,lim,good,one,two⟩ := quadClasses o close
  have safe (w) (l : w ∈ U \ B) (full : m ≤ ((U \ B).filter (A w)).card)
      (z) (t : z ∈ B) (h : 2 ≤ f z) (zw : A z w) : False := by
    obtain ⟨x,u,y,v,xy,yz⟩ := two z t h
    have ne : x ≠ w := fun e => (mem_sdiff.mp l).2 (e ▸ u)
    exact miss (highQuad o sum hs (sub u) (sub v) (sub t) (mem_sdiff.mp l).1
      xy yz zw ne (start _ u) (big _ v) (.inl (big _ t))
      (outerRoom o sdiff_subset (fun h => (mem_sdiff.mp h).2 u)
        (fun h => (mem_sdiff.mp h).2 v) (.inr zw) full))
  by_contra bad
  obtain ⟨K,ku,⟨z,t⟩,reg⟩ := quadContact o (by omega) sub lim good low safe bad
  obtain ⟨size,y,v,l,yz⟩ := reg z t
  obtain ⟨x,u,xy⟩ := one y v l
  obtain ⟨w,r⟩ := card_pos.mp (show 0 < (K.filter (A z)).card by omega)
  obtain ⟨a,zw⟩ := mem_filter.mp r
  have subK : K ⊆ U := ku.trans sdiff_subset
  have away {x} (u : x ∈ B) : x ∉ K := fun b => (mem_sdiff.mp (ku b)).2 u
  have same := eq_of_subset_of_card_le (filter_subset_filter (A z) subK)
    ((low _ (ku t)).trans size.ge)
  have zx : ¬A z x := by
    intro e
    have j : x ∈ U.filter (A z) := mem_filter.mpr ⟨sub u,e⟩
    rw [← same] at j
    exact away u (mem_filter.mp j).1
  exact miss (highQuad o sum hs (sub u) (sub v) (subK t) (subK a) xy yz zw
    (fun e => away u (e.symm ▸ a)) (start _ u) (big _ v)
    (.inr ⟨size.ge.trans (card_le_card (filter_subset_filter _ subK)),zx⟩)
    (outerRoom o subK (away u) (away v) (.inr zw) (reg w a).1.ge))


/-- Three independent sets cost only one color for the vertices with
m remaining exits, provided they only see the first of the three sets. -/
theorem quadShare (o : Asym A) (pos : 0 < m)
    (FI : ∀ x ∈ F, ∀ y ∈ F, ¬A x y) (GI : ∀ x ∈ G, ∀ y ∈ G, ¬A x y)
    (HI : ∀ x ∈ H, ∀ y ∈ H, ¬A x y)
    (cap : ∀ x ∈ U \ (F ∪ G ∪ H), m ≤ ((U \ (F ∪ G ∪ H)).filter (A x)).card →
      (U.filter (A x)).card ≤ m ∧ ∀ y ∈ G ∪ H, ¬A y x) :
    Paint A U (2*m+2) := by
  let D := F ∪ G ∪ H
  let C := U \ D
  let L (x : V) := if m ≤ (C.filter (A x)).card then 2*m+1 else 2*m-1
  have col : RestrictedColor A C L := by
    by_contra no
    obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
    have live : K.Nonempty := by
      by_contra! empty
      subst K
      exact hard ⟨fun _ => 0,by simp,by simp⟩
    have strict (x) (u : x ∈ K) : 2*(K.filter (A x)).card < bothDeg A K x := by
      apply lt_of_lt_of_le _ (deg x u)
      have a := card_le_card (filter_subset_filter (A x) s)
      unfold L
      split
      next h =>
        have t := (cap _ (s u) h).1
        have := card_le_card (filter_subset_filter (A x) (show C ⊆ U from sdiff_subset))
        omega
      omega
    have h := sum_lt_sum_of_nonempty live strict
    rw [← mul_sum,bothMass] at h
    exact (lt_irrefl _ h)
  obtain ⟨f,lim,good⟩ := col
  have base (x) (u : x ∈ C) : f x < 2*m+1 := by
    have := lim x u
    unfold L at this
    split at this <;> omega
  have away (x) (u : x ∈ C) (y) (v : y ∈ U) (i : y ∈ G ∪ H)
      (e : A x y ∨ A y x) : f x < 2*m-1 := by
    have h := lim x u
    unfold L at h
    split at h
    next a =>
      obtain ⟨l,k⟩ := cap x u a
      have sub : C ⊆ U := sdiff_subset
      have same := eq_of_subset_of_card_le (filter_subset_filter (A x) sub) (l.trans a)
      have t : y ∈ U.filter (A x) := mem_filter.mpr ⟨v,e.resolve_right (k y i)⟩
      rw [← same] at t
      exact ((mem_sdiff.mp (mem_filter.mp t).1).2 (by
        rcases mem_union.mp i with g|g
        · exact mem_union_left _ (mem_union_right _ g)
        exact mem_union_right _ g)).elim
    exact h
  have rest (x) (u : x ∈ U) (a : x ∉ F) (b : x ∉ G) (c : x ∉ H) : x ∈ C := by
    exact mem_sdiff.mpr ⟨u,by simp [D,a,b,c]⟩
  refine ⟨fun x => if x ∈ F then 2*m+1 else if x ∈ G then 2*m else
      if x ∈ H then 2*m-1 else f x,?_,?_⟩
  · intro x u
    dsimp only
    split_ifs with a b c <;> try omega
    exact (base _ (rest _ u a b c)).trans (by omega)
  intro x u y v e
  dsimp only
  split_ifs with a d g h b d g h c d g h d g h <;> try omega
  · exact (FI _ a _ d e).elim
  · exact (base _ (rest _ v d g h)).ne.symm
  · exact (GI _ b _ g e).elim
  · have := away _ (rest _ v d g h) _ u (mem_union_left _ b) (.inr e)
    omega
  · exact (HI _ c _ h e).elim
  · exact (away _ (rest _ v d g h) _ u (mem_union_right _ c) (.inr e)).ne.symm
  · exact (base _ (rest _ u a b c)).ne
  · have := away _ (rest _ u a b c) _ v (mem_union_left _ g) (.inl e)
    omega
  · exact (away _ (rest _ u a b c) _ v (mem_union_right _ h) (.inl e)).ne
  exact good _ (rest _ u a b c) _ (rest _ v d g h) e


theorem QuadRealized.rev (h : QuadRealized A S p q r s a b c d) :
    QuadRealized (flip A) S d c b a s r q p := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i,j,k,hT,f,g,h,hL,hp,hq,hr,hs,ha,hb,hc,hd,size⟩ := h
  refine ⟨w,l,z,t,y,v,x,u,zw,yz,xy,ne.symm,L,K,J,I,T,R,Q,P,?_⟩
  rw [show ({w,z,y,x} : Finset V) = {x,y,z,w} by ext; simp; tauto]
  refine ⟨hL,h,g,f,hT,k,j,i,hd,hc,hb,ha,hs,hr,hq,hp,?_⟩
  rw [show L ∪ K ∪ J ∪ I ∪ T ∪ R ∪ Q ∪ P = P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K ∪ L by
    ac_rfl, size]
  omega

theorem OutQuad.complete (o : Asym A) (sub : U ⊆ S) (h : OutQuad A U p q r s)
    (deg : ∀ i ∈ U, p+q+r+s+(a+b+c+d)+3 ≤ (S.filter (flip A i)).card) :
    QuadRealized A S p q r s a b c d := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  let D : Finset V := {x,y,z,w}
  have inc (a) : U.filter (A a) \ D ⊆ S.filter (A a) \ D := by
    intro b h
    obtain ⟨r,g⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub r,g⟩
  have room (b') (t' : b' ∈ U) (e : b' ∈ D) :
      p+q+r+s+(a+b+c+d) ≤ (S.filter (flip A b') \ D).card := by
    apply quadRoom (T := D.erase b')
    · have := deg b' t'
      rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    intro j l e
    exact mem_erase.mpr ⟨o.ne e,l⟩
  have dx := room x u (by simp [D])
  have dy := room y v (by simp [D])
  have dz := room z t (by simp [D])
  have dw := room w l (by simp [D])
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ D) (P ∪ Q ∪ R ∪ T) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ D) (P ∪ Q ∪ R ∪ T ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J) c (by omega)
  obtain ⟨L,hL,sL,dL⟩ := selectBlock (S.filter (flip A w) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K) d
    (by omega)
  exact ⟨x,sub u,y,sub v,z,sub t,w,sub l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i.trans (inc x),j.trans (inc y),k.trans (inc z),hT.trans (inc w),hI,hJ,hK,hL,
    hp,hq,hr,hs,sI,sJ,sK,sL,by omega⟩

theorem QuadRealized.out (h : QuadRealized A S p q r s a b c d) :
    OutQuad A S p q r s := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i,j,k,hT,_,_,_,_,hp,hq,hr,hs,ha,hb,hc,hd,size⟩ := h
  refine ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,?_⟩
  have := card_union_le P Q
  have := card_union_le (P ∪ Q) R
  have := card_union_le (P ∪ Q ∪ R) T
  have := card_union_le (P ∪ Q ∪ R ∪ T) I
  have := card_union_le (P ∪ Q ∪ R ∪ T ∪ I) J
  have := card_union_le (P ∪ Q ∪ R ∪ T ∪ I ∪ J) K
  have := card_union_le (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K) L
  omega

/-- A terminal vertex without requests may be taken from its predecessor's
outgoing block. This works even for an empty profile elsewhere. -/
theorem AllRealized.takeLast (h : AllRealized A S (r+1) q p c b a) :
    QuadRealized A S p q r 0 a b c 0 := by
  obtain ⟨z,t,y,v,x,u,xy,yz,R,Q,P,K,J,I,k,j,i,hK,hJ,hI,hr,hq,hp,hc,hb,ha,size⟩ := h
  obtain ⟨w,l⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨mt,away⟩ := mem_sdiff.mp (k l)
  obtain ⟨mw,zw⟩ := mem_filter.mp mt
  have ne : x ≠ w := by rintro rfl; exact away (by simp)
  let B := P ∪ Q ∪ I ∪ J ∪ K
  have du : R ∪ Q ∪ P ∪ K ∪ J ∪ I = B ∪ R := by unfold B; ac_rfl
  rw [du] at size
  have bd : B.card ≤ p+q+a+b+c := by
    unfold B
    have := card_union_le P Q
    have := card_union_le (P ∪ Q) I
    have := card_union_le (P ∪ Q ∪ I) J
    have := card_union_le (P ∪ Q ∪ I ∪ J) K
    omega
  have ds : Disjoint B R := card_union_eq_card_add_card.mp
    (by have := card_union_le B R; omega)
  have cut {E Y : Finset V} (sub : E ⊆ B) (h : E ⊆ Y \ {x,z,y}) : E ⊆ Y \ {x,y,z,w} := by
    intro j a
    obtain ⟨m,n⟩ := mem_sdiff.mp (h a)
    have f : j ≠ w := by rintro rfl; exact disjoint_left.mp ds (sub a) l
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have cutR : R.erase w ⊆ S.filter (A z) \ {x,y,z,w} := by
    intro j a
    obtain ⟨f,g⟩ := mem_erase.mp a
    obtain ⟨m,n⟩ := mem_sdiff.mp (k g)
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have red : (R.erase w).card = r := by rw [card_erase_of_mem l,hr]; omega
  refine ⟨x,u,y,v,z,t,w,mw,xy,yz,zw,ne,P,Q,R.erase w,∅,I,J,K,∅,
    cut ?_ i,cut ?_ j,cutR,empty_subset _,cut ?_ hI,cut ?_ hJ,cut ?_ hK,
    empty_subset _,hp,hq,red,rfl,ha,hb,hc,rfl,?_⟩
  all_goals try intro a g; simp [B,g]
  rw [union_empty,union_empty,show P ∪ Q ∪ R.erase w ∪ I ∪ J ∪ K = B ∪ R.erase w by
    unfold B; ac_rfl,card_union_of_disjoint (ds.mono_right (erase_subset _ _)),red]
  have := card_union_le B R
  omega

theorem quadEndPaint (o : Asym A) (miss : ¬OutQuad A U p q r 0) :
    Paint A U (2*(p+q+r)+3) := by
  have no : ¬OutChain A U (r+1) q p := by
    rintro ⟨z,t,y,v,x,u,xy,yz,R,Q,P,k,j,i,hr,hq,hp,size⟩
    have h : AllRealized A U (r+1) q p 0 0 0 :=
      ⟨z,t,y,v,x,u,xy,yz,R,Q,P,∅,∅,∅,k,j,i,empty_subset _,empty_subset _,empty_subset _,
        hr,hq,hp,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
    exact miss h.takeLast.out
  exact (outPaint o (by omega) no).mono Subset.rfl (by omega)


theorem OutQuad.trimLast (h : OutQuad A U p q r (s+1)) : OutQuad A U p q r s := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  obtain ⟨a,b⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T.erase a,i,j,k,(erase_subset _ _).trans hT,
    hp,hq,hr,by rw [card_erase_of_mem b]; omega,?_⟩
  have := card_union_le P Q
  have := card_union_le (P ∪ Q) R
  have := card_union_le (P ∪ Q ∪ R) (T.erase a)
  have := card_insert_le a (P ∪ Q ∪ R ∪ T.erase a)
  rw [← union_insert,insert_erase b] at this
  have := card_erase_of_mem b
  omega

theorem quadAnyPaint (o : Asym A) (miss : ¬OutQuad A U p q r s) :
    Paint A U (2*(p+q+r+s)+4) := by
  by_cases h : s = 0
  · subst s
    exact (quadEndPaint o miss).mono Subset.rfl (by omega)
  have no : ¬OutQuad A U p q r (s+1) := fun t => miss t.trimLast
  exact (quadWidePaint o rfl (by omega) (.inr (by omega)) no).mono Subset.rfl (by omega)

theorem quadAlone (o : Asym A) (p q r s : ℕ)
    (high : ¬Paint A S (2*(p+q+r+s)+4)) : QuadRealized A S p q r s 0 0 0 0 := by
  have h : OutQuad A S p q r s := by
    by_contra miss
    exact high (quadAnyPaint o miss)
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  exact ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,∅,∅,∅,∅,i,j,k,hT,
    empty_subset _,empty_subset _,empty_subset _,empty_subset _,hp,hq,hr,hs,
    rfl,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩

/-- Any two one-sided bounds whose sum fits the budget can be used in
the degree partition. Each side completes one fixed realization. -/
theorem quadLayer (o : Asym A)
    (first : ∀ U, ¬OutQuad A U p q r s → Paint A U m)
    (second : ∀ U, ¬OutQuad (flip A) U d c b a → Paint (flip A) U n)
    (budget : m+n ≤ 2*(p+q+r+s+(a+b+c+d))+5)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    QuadRealized A S p q r s a b c d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+s+(a+b+c+d)+2)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have start : Paint A U m := by
    apply first
    intro copied
    apply no
    apply OutQuad.complete o ((filter_subset _ _).trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_filter.mp l
    have i := deg x u
    unfold bothDeg at i
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have finish : Paint (flip A) (D \ U) n := by
    apply second
    intro copied
    apply no
    apply QuadRealized.rev (A := flip A)
    apply OutQuad.complete rev (sdiff_subset.trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_sdiff.mp l
    have i : ¬(D.filter (A x)).card ≤ p+q+r+s+(a+b+c+d)+2 :=
      fun e => t (mem_filter.mpr ⟨u,e⟩)
    have := card_le_card (filter_subset_filter (A x) sub)
    change d+c+b+a+(s+r+q+p)+3 ≤ (S.filter (A x)).card
    omega
  exact h ((splitColors start finish.rev).mono Subset.rfl budget)

def QuadStrong (p q r s : ℕ) : Prop := 0 < s ∧ (p = 0 ∨ p+2 ≤ p+q+r+s)

def QuadKnown (p q r s a b c d : ℕ) : Prop :=
  (QuadStrong p q r s ∧ (a = 0 ∨ QuadStrong d c b a)) ∨
  (QuadStrong d c b a ∧ s = 0) ∨
  p+q+r+s = 0 ∨ a+b+c+d = 0 ∨ p+a = 0 ∨ s+d = 0

theorem quadStrongPaint (o : Asym A) (h : QuadStrong p q r s)
    (miss : ¬OutQuad A U p q r s) : Paint A U (2*(p+q+r+s)+2) :=
  quadWidePaint o rfl h.1 h.2 miss

theorem quadSpine (o : Asym A) (p q r s a b c d : ℕ)
    (ok : QuadKnown p q r s a b c d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    QuadRealized A S p q r s a b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  rcases ok with ⟨h,u|u⟩|⟨h,u⟩|u|u|u|u
  · subst a
    exact quadLayer o (fun _ => quadStrongPaint o h) (fun _ => quadEndPaint rev)
      (by omega) high
  · exact quadLayer o (fun _ => quadStrongPaint o h) (fun _ => quadStrongPaint rev u)
      (by omega) high
  · subst s
    exact quadLayer o (fun _ => quadEndPaint o) (fun _ => quadStrongPaint rev h)
      (by omega) high
  · obtain ⟨l,rfl⟩ := Nat.add_eq_zero_iff.mp u
    obtain ⟨l₁,rfl⟩ := Nat.add_eq_zero_iff.mp l
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp l₁
    exact (quadAlone rev d c b a (S := S) (fun h => high (h.rev.mono Subset.rfl
      (by omega)))).rev
  · obtain ⟨l,rfl⟩ := Nat.add_eq_zero_iff.mp u
    obtain ⟨l₁,rfl⟩ := Nat.add_eq_zero_iff.mp l
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp l₁
    exact quadAlone o p q r s fun h => high (h.mono Subset.rfl (by omega))
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp u
    exact (uniformSpine rev (b+1) c d q r s (S := S)
      (fun h => high (h.rev.mono Subset.rfl (by omega)))).takeLast.rev
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp u
  exact (uniformSpine o (r+1) q p c b a (S := S)
    (fun h => high (h.mono Subset.rfl (by omega)))).takeLast

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C K X Y Z : Finset V}
 {x y z w t u : V} {p q r s a b c d m n : ℕ}

/-- A distinguished point of X not available to either other request
can be used first, even if Y is short by one. -/
theorem Blocks.firstFree (hx : p ≤ X.card) (hy : p+q ≤ Y.card+1)
    (hz : p+q+r ≤ Z.card+1) (hp : 0 < p) (i : w ∈ X) (j : w ∉ Y) (k : w ∉ Z) :
    Blocks Z Y X r q p := by
  have u : Blocks Z Y (X.erase w) r q (p-1) := Blocks.greedy (by omega)
    (by omega) (by rw [card_erase_of_mem i]; omega)
  obtain ⟨R,Q,P,l,t,h,d,f,g,e⟩ := u
  have miss : w ∉ R ∪ Q ∪ P := by
    have a : w ∉ R := fun v => k (l v)
    have b : w ∉ Q := fun v => j (t v)
    have c : w ∉ P := fun v => (mem_erase.mp (h v)).1 rfl
    simp [a,b,c]
  have a : w ∉ P := fun v => (mem_erase.mp (h v)).1 rfl
  refine ⟨R,Q,insert w P,l,t,insert_subset i (h.trans (erase_subset _ _)),d,f,?_,?_⟩
  · rw [card_insert_of_notMem a]; omega
  rw [union_insert,card_insert_of_notMem miss]
  omega

theorem OutChain.addLast (h : OutChain A U (r+1) q p) : OutQuad A U p q r 0 := by
  obtain ⟨z,t,y,v,x,u,xy,yz,R,Q,P,k,j,i,hr,hq,hp,size⟩ := h
  have l : AllRealized A U (r+1) q p 0 0 0 :=
    ⟨z,t,y,v,x,u,xy,yz,R,Q,P,∅,∅,∅,k,j,i,empty_subset _,empty_subset _,empty_subset _,
      hr,hq,hp,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
  exact l.takeLast.out

/-- A finite support with a forbidden mixed request and a chosen high set. -/
structure Mixed (A : V → V → Prop) (U B : Finset V) (p q r m : ℕ) : Prop where
  ori : Asym A
  hp : 0 < p
  mix : p < m
  sum : p+q+r = m
  miss : ¬OutChain A U (r+1) q p
  sub : B ⊆ U
  high : ∀ x ∈ B, m+1 ≤ (U.filter (A x)).card
  low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m

theorem mixedSetup (o : Asym A) (hp : 0 < p) (mix : 0 < q+r)
    (miss : ¬OutQuad A U p q r 0) :
    ∃ B, Mixed A U B p q r (p+q+r) := by
  refine ⟨U.filter (fun x => p+q+r+1 ≤ (U.filter (A x)).card),
    o,hp,by omega,rfl,fun h => miss h.addLast,filter_subset _ _,
    fun _ h => (mem_filter.mp h).2,?_⟩
  intro x h
  obtain ⟨v,i⟩ := mem_sdiff.mp h
  by_contra! j
  exact i (mem_filter.mpr ⟨v,j⟩)

namespace Mixed
variable (h : Mixed A U B p q r m)
include h

theorem firstCapacity (hx : x ∈ B) :
    m-1 ≤ (U.filter (A x) \ {x,z,y}).card := by
  rw [insert_comm x z]
  have := h.high _ hx
  have := h.hp
  have := h.mix
  exact roomTwo h.ori _ (by omega)

theorem middleCapacity (hy : y ∈ B) (xy : A x y) :
    m ≤ (U.filter (A y) \ {x,z,y}).card := by
  rw [show ({x,z,y} : Finset V) = {z,y,x} by ext; simp; tauto]
  have := h.high _ hy
  exact threeRoom h.ori xy (by omega) (by omega)

theorem closes (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z) : A z x := by
  by_contra back
  have a := h.firstCapacity (z := z) (y := y) hx
  have b := h.middleCapacity (z := z) hy xy
  have c : m+1 ≤ (U.filter (A z) \ {x,z,y}).card :=
    threeRoom h.ori yz (h.high z hz) (fun _ => back)
  have := h.sum
  have := h.mix
  exact h.miss ⟨z,h.sub hz,y,h.sub hy,x,h.sub hx,xy,yz,
    Blocks.greedy (by omega) (by omega) (by omega)⟩

theorem contains (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ U) (xy : A x y) (yz : A y z)
    (full : m ≤ (U.filter (A z) \ {x,z,y}).card) :
    U.filter (A x) \ {x,z,y} ⊆ U.filter (A z) \ {x,z,y} := by
  intro w i
  by_contra v
  have a := h.firstCapacity (z := z) (y := y) hx
  have b := h.middleCapacity (z := z) hy xy
  have := h.sum
  have := h.mix
  have l : Blocks (U.filter (A y) \ {x,z,y}) (U.filter (A z) \ {x,z,y})
      (U.filter (A x) \ {x,z,y}) q (r+1) p :=
    Blocks.reserve (by omega) (by omega) (by omega) h.hp i v
  exact h.miss ⟨z,hz,y,h.sub hy,x,h.sub hx,xy,yz,l.rotate.rotate.swapXZ⟩

theorem triangle (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : A x y) (yz : A y z) :
    (U.filter (A z) \ {x,z,y}).card = m ∧
    U.filter (A x) \ {x,z,y} = U.filter (A z) \ {x,z,y} := by
  have zx := h.closes hx hy hz xy yz
  have a : m ≤ (U.filter (A x) \ {x,z,y}).card := by
    rw [show ({x,z,y} : Finset V) = {y,x,z} by ext; simp; tauto]
    have := h.high _ hx
    exact threeRoom h.ori zx (by omega) (by omega)
  have b := h.middleCapacity (z := z) hy xy
  have c : m ≤ (U.filter (A z) \ {x,z,y}).card := by
    have := h.high _ hz
    exact threeRoom h.ori yz (by omega) (by omega)
  have d : (U.filter (A z) \ {x,z,y}).card ≤ m := by
    by_contra! big
    have := h.sum
    exact h.miss ⟨z,h.sub hz,y,h.sub hy,x,h.sub hx,xy,yz,
      Blocks.greedy (by omega) (by omega) (by omega)⟩
  exact ⟨le_antisymm d c,eq_of_subset_of_card_le (h.contains hx hy (h.sub hz) xy yz c)
    (d.trans a)⟩

theorem short (x) (hx : x ∈ B) (y) (hy : y ∈ B) (z) (hz : z ∈ B) (w) (hw : w ∈ B)
    (xy : A x y) (yz : A y z) (zw : A z w) : x = w := by
  by_contra ne
  have zx := h.closes hx hy hz xy yz
  have wy := h.closes hy hz hw yz zw
  have hit : w ∈ U.filter (A z) \ {z,y,x} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.sub hw,zw⟩,by
      simp [Ne.symm ne,h.ori.ne wy,(h.ori.ne zw).symm]⟩
  rw [(h.triangle hz hx hy zx xy).2] at hit
  exact h.ori _ _ wy (mem_filter.mp (mem_sdiff.mp hit).1).2


theorem internal (ku : K ⊆ U \ B) (ht : t ∈ K) (full : m ≤ (K.filter (A t)).card) :
    U.filter (A t) ⊆ K := by
  have sub : K ⊆ U := ku.trans sdiff_subset
  have eq := eq_of_subset_of_card_le (filter_subset_filter (A t) sub)
    ((h.low _ (ku ht)).trans full)
  rw [← eq]
  exact filter_subset _ _

theorem lastCapacity (ku : K ⊆ U \ B) (hx : x ∈ B) (hz : z ∈ K)
    (yz : A y z) (full : m ≤ (K.filter (A z)).card) :
    m ≤ (U.filter (A z) \ {x,z,y}).card := by
  have off : x ∉ K := fun e => (mem_sdiff.mp (ku e)).2 hx
  have zx : ¬A z x := fun e => off (h.internal ku hz full (mem_filter.mpr ⟨h.sub hx,e⟩))
  exact threeRoom h.ori yz (full.trans (card_le_card (filter_subset_filter _
    (ku.trans sdiff_subset)))) (fun _ => zx)

theorem follow (ku : K ⊆ U \ B) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ K)
    (xy : A x y) (yz : A y z) (full : m ≤ (K.filter (A z)).card) :
    ∃ t ∈ K, A z t ∧ A x t := by
  have a := h.firstCapacity (z := z) (y := y) hx
  have := h.mix
  have := h.hp
  obtain ⟨t,i⟩ := card_pos.mp (show 0 < (U.filter (A x) \ {x,z,y}).card by omega)
  have j := h.contains hx hy (mem_sdiff.mp (ku hz)).1 xy yz
    (h.lastCapacity ku hx hz yz full) i
  exact ⟨t,h.internal ku hz full (mem_sdiff.mp j).1,(mem_filter.mp (mem_sdiff.mp j).1).2,
    (mem_filter.mp (mem_sdiff.mp i).1).2⟩

/-- A high successor y can be reserved as a leaf at x when walking instead
from x through t to u. All requests at t are selected inside K. -/
theorem escapes (ku : K ⊆ U \ B) (hx : x ∈ B) (hy : y ∈ B) (ht : t ∈ K) (hu : u ∈ K)
    (xy : A x y) (xt : A x t) (tu : A t u)
    (enough : p+q ≤ (K.filter (A t)).card) (full : m ≤ (K.filter (A u)).card) : False := by
  have sub : K ⊆ U := ku.trans sdiff_subset
  have off {i} (v : i ∈ B) : i ∉ K := fun e => (mem_sdiff.mp (ku e)).2 v
  let Y := K.filter (A t) \ {x,u,t}
  have cap : p+q ≤ Y.card+1 := by
    have := h.hp
    have f : p+q-1 ≤ Y.card := by
      unfold Y
      apply quadRoom (T := {u})
      · rw [card_singleton]; omega
      intro i l e
      simp only [mem_insert,mem_singleton] at l ⊢
      rcases l with rfl|g|rfl
      · exact (h.ori _ _ xt e).elim
      · exact g
      exact (h.ori.ne e rfl).elim
    omega
  have a := h.firstCapacity (z := u) (y := t) hx
  have c := h.lastCapacity ku hx hu tu full
  have yx : y ∈ U.filter (A x) \ {x,u,t} := by
    have yu : y ≠ u := fun e => off hy (e.symm ▸ hu)
    have yt : y ≠ t := fun e => off hy (e.symm ▸ ht)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.sub hy,xy⟩,by simp [yu,yt,(h.ori.ne xy).symm]⟩
  have yt : y ∉ Y := fun e => off hy (mem_filter.mp (mem_sdiff.mp e).1).1
  have yu : y ∉ U.filter (A u) \ {x,u,t} :=
    fun e => off hy (h.internal ku hu full (mem_sdiff.mp e).1)
  have := h.mix
  have := h.sum
  have copy : Blocks (U.filter (A u) \ {x,u,t}) Y (U.filter (A x) \ {x,u,t}) (r+1) q p :=
    Blocks.firstFree (by omega) cap (by omega) h.hp yx yt yu
  obtain ⟨R,Q,P,i,j,k,l,f,g,size⟩ := copy
  refine h.miss ⟨u,sub hu,t,sub ht,x,h.sub hx,xt,tu,R,Q,P,i,?_,k,l,f,g,size⟩
  intro v e
  obtain ⟨m,n⟩ := mem_sdiff.mp (j e)
  exact mem_sdiff.mpr ⟨filter_subset_filter _ sub m,n⟩

theorem noRegular (ku : K ⊆ U \ B) (live : K.Nonempty)
    (reg : ∀ z ∈ K, (K.filter (A z)).card = m ∧
      ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z) : False := by
  obtain ⟨z,v⟩ := live
  obtain ⟨full,x,hx,y,hy,xy,yz⟩ := reg z v
  obtain ⟨t,ht,_,xt⟩ := h.follow ku hx hy v xy yz full.ge
  have sz := (reg _ ht).1
  have := h.mix
  have := h.sum
  obtain ⟨u,g⟩ := card_pos.mp (show 0 < (K.filter (A t)).card by omega)
  obtain ⟨hu,tu⟩ := mem_filter.mp g
  exact h.escapes ku hx hy ht hu xy xt tu (by omega) (reg _ hu).1.ge

theorem noMiddleContact (hq : 0 < q) (z) (hz : z ∈ U \ B)
    (full : m ≤ ((U \ B).filter (A z)).card)
    (hx : x ∈ B) (hy : y ∈ B) (hv : w ∈ B)
    (xy : A x y) (yw : A y w) (wx : A w x) (yz : A y z) : False := by
  have a := h.firstCapacity (z := z) (y := y) hx
  have b := h.middleCapacity (z := z) hy xy
  have c := h.lastCapacity Subset.rfl hx hz yz full
  have wz : w ≠ z := fun e => (mem_sdiff.mp hz).2 (e ▸ hv)
  have wy : w ∈ U.filter (A y) \ {x,z,y} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.sub hv,yw⟩,by
      simp [h.ori.ne wx,wz,(h.ori.ne yw).symm]⟩
  have nox : w ∉ U.filter (A x) \ {x,z,y} :=
    fun e => h.ori _ _ wx (mem_filter.mp (mem_sdiff.mp e).1).2
  have noz : w ∉ U.filter (A z) \ {x,z,y} :=
    fun e => (mem_sdiff.mp (h.internal Subset.rfl hz full (mem_sdiff.mp e).1)).2 hv
  have := h.sum
  have := h.mix
  have copy : Blocks (U.filter (A y) \ {x,z,y}) (U.filter (A x) \ {x,z,y})
      (U.filter (A z) \ {x,z,y}) q p (r+1) :=
    Blocks.extra (by omega) (by omega) (by omega) hq wy nox noz
  exact h.miss ⟨z,(mem_sdiff.mp hz).1,y,h.sub hy,x,h.sub hx,xy,yz,copy.rotate.rotate⟩

theorem middlePaint (hq : 0 < q) : Paint A U (2*m+2) := by
  obtain ⟨f,lim,good,one,two⟩ := quadClasses h.ori h.short
  by_contra bad
  have := h.mix
  have safe (z) (hz : z ∈ U \ B) (full : m ≤ ((U \ B).filter (A z)).card)
      (y) (hy : y ∈ B) (color : 2 ≤ f y) (yz : A y z) : False := by
    obtain ⟨w,hv,x,hx,wx,xy⟩ := two y hy color
    exact h.noMiddleContact hq z hz full hx hy hv xy (h.closes hv hx hy wx xy) wx yz
  obtain ⟨K,ku,live,reg⟩ := quadContact h.ori (by omega) h.sub lim good h.low safe bad
  apply h.noRegular ku live
  intro z hz
  obtain ⟨l,y,hy,e,yz⟩ := reg z hz
  obtain ⟨x,hx,xy⟩ := one y hy e
  exact ⟨l,x,hx,y,hy,xy,yz⟩

end Mixed


/-- Weight each arc by a function of its head. If every vertex sends at
most the weight that it receives, equality holds at each vertex. -/
theorem weightBalance (A : V → V → Prop) (K : Finset V) (W : V → ℕ)
    (le : ∀ x ∈ K, (∑ y ∈ K.filter (A x), W y) ≤ (K.filter (flip A x)).card * W x) :
    ∀ x ∈ K, (∑ y ∈ K.filter (A x), W y) = (K.filter (flip A x)).card * W x := by
  apply (sum_eq_sum_iff_of_le le).mp
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter]
  exact sum_const_nat (fun _ _ => rfl)

/-- In minimum degree 2m-1 and maximum outdegree m, assume that a full
vertex of minimum degree has no full successor. Then every nonfull vertex
sends exactly m-1 arcs, all to full vertices. -/
theorem fullBalance (A : V → V → Prop) (K : Finset V) (size : 2 ≤ m)
    (cap : ∀ x ∈ K, (K.filter (A x)).card ≤ m)
    (deg : ∀ x ∈ K, 2*m-1 ≤ bothDeg A K x)
    (avoid : ∀ x ∈ K, m ≤ (K.filter (A x)).card → bothDeg A K x < 2*m →
      ∀ y ∈ K, A x y → (K.filter (A y)).card < m) :
    ∀ x ∈ K, (K.filter (A x)).card < m →
      (K.filter (A x)).card = m-1 ∧ ∀ y ∈ K, A x y → m ≤ (K.filter (A y)).card := by
  let W (y : V) := if m ≤ (K.filter (A y)).card then m else m-1
  have bound (x) (y) (_ : y ∈ K.filter (A x)) : W y ≤ m := by
    unfold W
    split <;> omega
  have out (x) : (∑ y ∈ K.filter (A x), W y) ≤ (K.filter (A x)).card * m := by
    exact (sum_le_sum (bound x)).trans_eq (by rw [sum_const,smul_eq_mul])
  have wt (x) (hx : x ∈ K) :
      (∑ y ∈ K.filter (A x), W y) ≤ (K.filter (flip A x)).card * W x := by
    have a := cap x hx
    have b := deg x hx
    unfold bothDeg at b
    by_cases c : m ≤ (K.filter (A x)).card
    · rw [show W x = m from if_pos c]
      by_cases low : bothDeg A K x < 2*m
      · have t : (∑ y ∈ K.filter (A x), W y) = (K.filter (A x)).card * (m-1) := by
          apply sum_const_nat
          intro y v
          obtain ⟨hy,e⟩ := mem_filter.mp v
          exact if_neg (not_le.mpr (avoid x hx c low y hy e))
        rw [t,mul_comm]
        exact Nat.mul_le_mul (by omega) a
      unfold bothDeg at low
      exact (out x).trans (Nat.mul_le_mul_right _ (by omega))
    rw [show W x = m-1 from if_neg c,mul_comm (K.filter (flip A x)).card]
    exact (out x).trans (Nat.mul_le_mul (by omega) (by omega))
  intro x hx low
  have eq := weightBalance A K W wt x hx
  have b := deg x hx
  unfold bothDeg at b
  have ge : (m-1)*m ≤ ∑ y ∈ K.filter (A x), W y := by
    rw [eq,show W x = m-1 from if_neg (not_le.mpr low),mul_comm (K.filter (flip A x)).card]
    exact Nat.mul_le_mul_left _ (by omega)
  have g : m-1 ≤ (K.filter (A x)).card :=
    Nat.le_of_mul_le_mul_right (ge.trans (out x)) (by omega)
  refine ⟨by omega,?_⟩
  intro y hy e
  have t : W y = m := by
    apply (sum_eq_sum_iff_of_le (bound x)).mp _ y (mem_filter.mpr ⟨hy,e⟩)
    rw [sum_const,smul_eq_mul]
    exact (out x).antisymm ((Nat.mul_le_mul_right _ (by omega)).trans ge)
  unfold W at t
  split at t <;> omega


/-- The same lists as in quadContact, retaining vertices of internal
degree 2m-1 and recording the colors that can account for this deficit. -/
theorem mixedCore (o : Asym A) (pos : 0 < m) (sub : B ⊆ U)
    {f : V → ℕ} (lim : ∀ x ∈ B, f x < 3)
    (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m)
    (bad : ¬Paint A U (2*m+2)) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K, 2*m-1 ≤ bothDeg A K x ∧
      (m ≤ (K.filter (A x)).card → bothDeg A K x ≤ 2*m →
        ∃ y ∈ B, 1 ≤ f y ∧ A y x ∧ (bothDeg A K x < 2*m → 2 ≤ f y)) := by
  let C := U \ B
  let touch (x : V) (k : ℕ) := ∃ y ∈ B, k ≤ f y ∧ (A x y ∨ A y x)
  let L (x : V) := if touch x 2 then 2*m-1 else if touch x 1 then 2*m else 2*m+1
  have no : ¬RestrictedColor A C L := by
    rintro ⟨g,b,h⟩
    have diff (x) (u : x ∈ C) (y) (v : y ∈ B) (e : A x y ∨ A y x) :
        g x ≠ 2*m+1-f y := by
      have := lim _ v
      have t := b _ u
      unfold L at t
      by_cases d : 2 ≤ f y
      · rw [if_pos (show touch x 2 from ⟨y,v,d,e⟩)] at t; omega
      by_cases i : 1 ≤ f y
      · rw [if_pos (show touch x 1 from ⟨y,v,i,e⟩)] at t
        split at t <;> omega
      split_ifs at t <;> omega
    apply bad
    refine ⟨fun x => if x ∈ B then 2*m+1-f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      · omega
      next a =>
        have := b x (mem_sdiff.mpr ⟨u,a⟩)
        unfold L at this
        split_ifs at this <;> omega
    intro x u y v e
    dsimp only
    split_ifs with a d d
    · have := good x a y d e
      have := lim x a
      have := lim y d
      omega
    · exact (diff y (mem_sdiff.mpr ⟨v,d⟩) x a (.inr e)).symm
    · exact diff x (mem_sdiff.mpr ⟨u,a⟩) y d (.inl e)
    exact h _ (mem_sdiff.mpr ⟨u,a⟩) _ (mem_sdiff.mpr ⟨v,d⟩) e
  obtain ⟨K,s,hard,deg⟩ := restrictedCore o no
  have ku : K ⊆ U := s.trans sdiff_subset
  have away (x) (u : x ∈ K) (full : m ≤ (K.filter (A x)).card)
      (z) (v : z ∈ B) : ¬A x z := by
    intro e
    have same := eq_of_subset_of_card_le (filter_subset_filter (A x) ku)
      ((low _ (s u)).trans full)
    have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub v,e⟩
    rw [← same] at t
    exact (mem_sdiff.mp (s (mem_filter.mp t).1)).2 v
  refine ⟨K,s,?_,?_⟩
  · by_contra! empty
    subst K
    exact hard ⟨fun _ => 0,by simp,by simp⟩
  intro x u
  have h := deg x u
  unfold L at h
  constructor
  · split_ifs at h <;> omega
  intro full small
  split at h
  next a =>
    obtain ⟨y,v,i,e⟩ := a
    exact ⟨y,v,by omega,e.resolve_left (away x u full y v),fun _ => i⟩
  split at h
  next a =>
    obtain ⟨y,v,i,e⟩ := a
    exact ⟨y,v,i,e.resolve_left (away x u full y v),by omega⟩
  omega

theorem Mixed.lastPaint (h : Mixed A U B p q r m) (hr : 0 < r) : Paint A U (2*m+2) := by
  obtain ⟨f,lim,good,one,two⟩ := quadClasses h.ori h.short
  have hp := h.hp
  have hm := h.sum
  by_contra bad
  obtain ⟨K,ku,live,core⟩ := mixedCore h.ori (by omega) h.sub lim good h.low bad
  have sub : K ⊆ U := ku.trans sdiff_subset
  have cap (z) (hz : z ∈ K) : (K.filter (A z)).card ≤ m :=
    (card_le_card (filter_subset_filter _ sub)).trans (h.low _ (ku hz))
  have cert (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card)
      (low : bothDeg A K z < 2*m) :
      ∃ w ∈ B, ∃ x ∈ B, ∃ y ∈ B, A w x ∧ A x y ∧ A y w ∧ A y z := by
    obtain ⟨y,hy,_,yz,col⟩ := (core _ hz).2 full low.le
    obtain ⟨w,hw,x,hx,wx,xy⟩ := two y hy (col low)
    exact ⟨w,hw,x,hx,y,hy,wx,xy,h.closes hw hx hy wx xy,yz⟩
  have avoid (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card)
      (low : bothDeg A K z < 2*m) (t) (ht : t ∈ K) (zt : A z t) :
      (K.filter (A t)).card < m := by
    obtain ⟨w,hw,_,_,y,hy,_,_,yw,yz⟩ := cert z hz full low
    by_contra! ft
    exact h.escapes ku hy hw hz ht yw yz zt (by omega) ft
  have force := fullBalance A K (by omega : 2 ≤ m) cap (fun _ hz => (core _ hz).1) avoid
  have safe (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card) :
      2*m ≤ bothDeg A K z := by
    by_contra! low
    obtain ⟨_,_,x,hx,y,hy,_,xy,_,yz⟩ := cert z hz full low
    obtain ⟨t,ht,zt,xt⟩ := h.follow ku hx hy hz xy yz full
    obtain ⟨out,hits⟩ := force t ht (avoid z hz full low t ht zt)
    obtain ⟨u,i⟩ := card_pos.mp (show 0 < (K.filter (A t)).card by omega)
    obtain ⟨hu,tu⟩ := mem_filter.mp i
    exact h.escapes ku hx hy ht hu xy xt tu (by omega) (hits u hu tu)
  have le (z) (hz : z ∈ K) : 2*(K.filter (A z)).card ≤ bothDeg A K z := by
    have := cap z hz
    have := safe z hz
    have := (core z hz).1
    omega
  apply h.noRegular ku live
  intro z hz
  have eq : 2*(K.filter (A z)).card = bothDeg A K z := by
    apply (sum_eq_sum_iff_of_le le).mp _ z hz
    rw [← mul_sum,bothMass]
    rfl
  have := cap z hz
  have := (core z hz).1
  obtain ⟨y,hy,v,yz,_⟩ := (core z hz).2 (by omega) (by omega)
  obtain ⟨x,hx,xy⟩ := one y hy v
  exact ⟨by omega,x,hx,y,hy,xy,yz⟩

/-- Save one color whenever the initial and at least one intermediate
vertex carry a positive outgoing request and the last carries none. -/
theorem quadMixedPaint (o : Asym A) (hp : 0 < p) (mix : 0 < q+r)
    (miss : ¬OutQuad A U p q r 0) : Paint A U (2*(p+q+r)+2) := by
  obtain ⟨B,h⟩ := mixedSetup o hp mix miss
  by_cases hq : 0 < q
  · exact h.middlePaint hq
  exact h.lastPaint (by omega)

/-- At the Burr threshold, the mixed case permits arbitrary incoming
requests except at the initial vertex. -/
theorem quadMixedSpine (o : Asym A) (p q r b c d : ℕ) (hp : 0 < p) (mix : 0 < q+r)
    (high : ¬Paint A S (2*(p+q+r+(b+c+d))+5)) :
    QuadRealized A S p q r 0 0 b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  exact quadLayer o (fun _ => quadMixedPaint o hp mix) (fun _ => quadEndPaint rev)
    (by omega) (fun e => high (e.mono Subset.rfl (by omega)))

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S W : Finset V} {p q r d : ℕ}

/-- A length-two path in the high outdegree part can be replaced by
a length-three path ending at a vertex with enough predecessors. -/
theorem highTail {n : ℕ} (sub : W ⊆ S)
    (hi : ∀ z ∈ W, n+2 ≤ (S.filter (A z)).card)
    (lo : ∀ z ∈ S, (S.filter (flip A z)).card ≤ n → z ∈ W)
    (bad : ¬Paint A W 2) :
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, ∃ w ∈ S, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
      n+1 ≤ (S.filter (flip A w)).card := by
  let E (z : V) := ∃ x ∈ W, ∃ y ∈ W, A x y ∧ A y z
  let L := W.filter (fun z => E z ∧ (S.filter (flip A z)).card ≤ n)
  by_contra no
  have grow (z) (hz : z ∈ W) (e : E z) : n+1 ≤ (L.filter (A z)).card := by
    obtain ⟨x,u,y,v,xy,yz⟩ := e
    have inc : S.filter (A z) ⊆ insert x (L.filter (A z)) := by
      intro w i
      obtain ⟨j,zw⟩ := mem_filter.mp i
      by_cases h : x = w
      · exact mem_insert.mpr (.inl h.symm)
      have small : (S.filter (flip A w)).card ≤ n := by
        by_contra! t
        exact no ⟨x,u,y,v,z,hz,w,j,xy,yz,zw,h,t⟩
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨lo w j small,⟨y,v,z,hz,yz,zw⟩,small⟩,zw⟩))
    have := (hi z hz).trans ((card_le_card inc).trans (card_insert_le _ _))
    omega
  have start : ∃ z ∈ W, E z := by
    by_contra none
    apply bad
    refine ⟨fun y => if ∃ x ∈ W, A x y then 1 else 0, fun x _ => ?_, ?_⟩
    · dsimp only; split <;> decide
    intro y v z t yz
    have h : ¬∃ x ∈ W, A x y := fun ⟨x,u,xy⟩ => none ⟨z,t,x,u,y,v,xy,yz⟩
    simp [h,show ∃ x ∈ W, A x z from ⟨y,v,yz⟩]
  obtain ⟨z,t,e⟩ := start
  obtain ⟨w,i⟩ := card_pos.mp (show 0 < (L.filter (A z)).card from
    lt_of_lt_of_le (Nat.succ_pos n) (grow z t e))
  have less : arcs (flip A) L L < arcs A L L := by
    apply sum_lt_sum_of_nonempty (show L.Nonempty from ⟨w,(mem_filter.mp i).1⟩)
    intro a ha
    obtain ⟨u,v,g⟩ := mem_filter.mp ha
    exact lt_of_le_of_lt ((card_le_card (filter_subset_filter (flip A a)
      ((show L ⊆ W from filter_subset _ _).trans sub))).trans g) (grow a u v)
  exact (reverseCount A L L).symm.not_lt less


theorem tailSpine (o : Asym A) (p q r d : ℕ) (pos : 0 < p+q+r)
    (high : ¬Paint A S (2*(p+q+r+d)+5)) :
    QuadRealized A S p q r 0 0 0 0 d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+d+2)
  let W := D \ U
  have sw : W ⊆ D := sdiff_subset
  have big (x) (u : x ∈ W) : p+q+r+d+3 ≤ (D.filter (A x)).card := by
    obtain ⟨i,j⟩ := mem_sdiff.mp u
    exact Nat.lt_of_not_ge (fun t => j (mem_filter.mpr ⟨i,t⟩))
  by_contra miss
  have bad : ¬Paint A W 2 := by
    intro f
    have col : Paint A U (2*(p+q+r)+3) := by
      apply quadEndPaint (p := p) (q := q) (r := r) o
      intro copy
      apply miss
      apply OutQuad.complete o ((filter_subset _ _).trans sub) copy
      intro x i
      obtain ⟨u,t⟩ := mem_filter.mp i
      have j := deg x u
      unfold bothDeg at j
      have := card_le_card (filter_subset_filter (flip A x) sub)
      omega
    exact h ((splitColors col f).mono Subset.rfl (by omega))
  have lo (x) (i : x ∈ D) (g : (D.filter (flip A x)).card ≤ d+2) : x ∈ W := by
    have j := deg x i
    unfold bothDeg at j
    exact mem_sdiff.mpr ⟨i,fun e => by have := (mem_filter.mp e).2; omega⟩
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,b⟩ :=
    highTail sw (fun a i => by have := big a i; omega) lo bad
  let F : Finset V := {x,y,z,w}
  have room {a : V} {R : V → V → Prop} {n : ℕ} (o' : Asym R) (i : a ∈ F)
      (g : n+3 ≤ (D.filter (R a)).card) : n ≤ (S.filter (R a) \ F).card := by
    apply quadRoom (T := F.erase a)
    · have := card_le_card (filter_subset_filter (R a) sub)
      rw [card_erase_of_mem i]
      have bound : F.card ≤ 4 := by
        unfold F
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    exact fun j k e => mem_erase.mpr ⟨(o'.ne e).symm,k⟩
  have dx := room o (by simp [F] : x ∈ F) (big x u)
  have dy := room o (by simp [F] : y ∈ F) (big y v)
  have dz := room o (by simp [F] : z ∈ F) (big z t)
  have dw := room (R := flip A) (n := d) (fun i j => o j i) (by simp [F] : w ∈ F) b
  obtain ⟨L,hL,sL⟩ := exists_subset_card_eq dw
  obtain ⟨P,hP,sP,cP⟩ := selectBlock (S.filter (A x) \ F) L p (by omega)
  obtain ⟨Q,hQ,sQ,cQ⟩ := selectBlock (S.filter (A y) \ F) (L ∪ P) q (by omega)
  obtain ⟨R,hR,sR,cR⟩ := selectBlock (S.filter (A z) \ F) (L ∪ P ∪ Q) r (by omega)
  apply miss
  refine ⟨x,sub (sw u),y,sub (sw v),z,sub (sw t),w,sub l,xy,yz,zw,ne,P,Q,R,∅,∅,∅,∅,L,
    hP,hQ,hR,empty_subset _,empty_subset _,empty_subset _,empty_subset _,hL,
    sP,sQ,sR,rfl,rfl,rfl,rfl,sL,?_⟩
  simp only [union_empty,Nat.add_zero]
  rw [union_comm _ L, ← union_assoc, ← union_assoc]
  omega

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U B K : Finset V}
  {x y z w t : V} {p m : ℕ}

theorem edgeLock (o : Asym A) (miss : ¬OutQuad A U p 0 0 1)
    (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U) (k : t ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w) (wt : A w t)
    (xw : x ≠ w) (xt : x ≠ t) (yt : y ≠ t)
    (big : p+3 ≤ (U.filter (A x)).card) :
    A x z ∧ A x w ∧ A x t ∧ (U.filter (A x)).card = p+3 := by
  have fail : ¬p ≤ (U.filter (A x) \ {x,y,z,w,t}).card := by
    intro h
    obtain ⟨P,s,c⟩ := exists_subset_card_eq h
    have a : t ∉ P := fun j => (mem_sdiff.mp (s j)).2 (by simp)
    have b : t ∈ U.filter (A w) \ {x,y,z,w} := by
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨k,wt⟩,by
        simp [xt.symm,yt.symm,(o.ne wt).symm,show t ≠ z from fun e => o _ _ zw (e ▸ wt)]⟩
    apply miss
    refine ⟨x,u,y,v,z,i,w,l,xy,yz,zw,xw,P,∅,∅,{t},?_,empty_subset _,empty_subset _,
      singleton_subset_iff.mpr b,c,rfl,rfl,card_singleton _,?_⟩
    · intro j h'
      obtain ⟨g,r⟩ := mem_sdiff.mp (s h')
      exact mem_sdiff.mpr ⟨g,fun e => r (by simp at e ⊢; tauto)⟩
    simp [a,c]
  have useT (T : Finset V) (bound : p+T.card ≤ (U.filter (A x)).card)
      (a : y ∈ T) (b : A x z → z ∈ T) (c : A x w → w ∈ T) (d : A x t → t ∈ T) : False := by
    apply fail
    apply quadRoom bound
    intro j h g
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact (o.ne g rfl).elim
    · exact a
    · exact b g
    · exact c g
    · exact d g
  have three (a b c : V) : p+({a,b,c} : Finset V).card ≤ (U.filter (A x)).card := by
    have := card_insert_le a {b,c}
    have := card_insert_le b {c}
    rw [card_singleton] at this
    omega
  refine ⟨?_,?_,?_,?_⟩
  · by_contra e
    exact useT _ (three y w t) (by simp) (fun h => (e h).elim) (by simp) (by simp)
  · by_contra e
    exact useT _ (three y z t) (by simp) (by simp) (fun h => (e h).elim) (by simp)
  · by_contra e
    exact useT _ (three y z w) (by simp) (by simp) (by simp) (fun h => (e h).elim)
  by_contra e
  apply useT {y,z,w,t} _ (by simp) (by simp) (by simp) (by simp)
  have := card_insert_le y {z,w,t}
  have := card_insert_le z {w,t}
  have := card_insert_le w {t}
  rw [card_singleton] at this
  omega

theorem edgeClose (o : Asym A) (miss : ¬OutQuad A U p 0 0 1)
    (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w)
    (big : p+3 ≤ (U.filter (A x)).card)
    (last : p+3 ≤ (U.filter (A w)).card) : x = w := by
  by_contra ne
  have get (j : V) (e : j ∈ U.filter (A w)) (a : x ≠ j) (b : y ≠ j) :=
    edgeLock o miss u v i l (mem_filter.mp e).1 xy yz zw (mem_filter.mp e).2 ne a b big
  obtain ⟨j,h,g⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (U.filter (A w)).card by
      have := card_insert_le x {y}; rw [card_singleton] at this; omega)
  obtain ⟨_,xw,_,sz⟩ := get j h (fun e => g (by simp [e])) (fun e => g (by simp [e]))
  have sub : U.filter (A w) ⊆ U.filter (A x) := by
    intro b r
    by_cases e : y = b
    · subst b
      exact mem_filter.mpr ⟨v,xy⟩
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,(get b r
      (fun a => o _ _ xw (a.symm ▸ (mem_filter.mp r).2)) e).2.2.1⟩
  have eq := eq_of_subset_of_card_le sub (by omega)
  have a : w ∈ U.filter (A x) := mem_filter.mpr ⟨l,xw⟩
  rw [← eq] at a
  exact o.ne (mem_filter.mp a).2 rfl


theorem fixedCore (o : Asym A) {f : V → ℕ} {n : ℕ}
    (lim : ∀ x ∈ B, f x < n) (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (bad : ¬Paint A U n) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K, ∀ T : Finset ℕ,
      (∀ y ∈ B, A x y ∨ A y x → f y ∈ T) → n ≤ bothDeg A K x + T.card := by
  let col (C : Finset V) := ∃ g : V → ℕ, (∀ x ∈ C, g x < n) ∧
    (∀ x ∈ C, ∀ y ∈ C, A x y → g x ≠ g y) ∧
    ∀ x ∈ C, ∀ y ∈ B, A x y ∨ A y x → g x ≠ f y
  have no : ¬col (U \ B) := by
    rintro ⟨g,h,e,b⟩
    apply bad
    refine ⟨fun x => if x ∈ B then f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      next i => exact lim x i
      next i => exact h x (mem_sdiff.mpr ⟨u,i⟩)
    intro x u y v a
    dsimp only
    split_ifs with i j j
    · exact good x i y j a
    · exact (b y (mem_sdiff.mpr ⟨v,j⟩) x i (.inr a)).symm
    · exact b x (mem_sdiff.mpr ⟨u,i⟩) y j (.inl a)
    exact e x (mem_sdiff.mpr ⟨u,i⟩) y (mem_sdiff.mpr ⟨v,j⟩) a
  obtain ⟨C,u,mini⟩ := exists_min_image ((U \ B).powerset.filter fun Z => ¬col Z)
    Finset.card ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have inc := mem_powerset.mp s
  refine ⟨C,inc,?_,?_⟩
  · by_contra! h
    subst C
    exact q ⟨fun _ => 0,by simp,by simp,by simp⟩
  intro x m T cover
  have small : col (C.erase x) := by
    by_contra h
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),h⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  obtain ⟨g,b,h,e⟩ := small
  let D := C.filter (A x) ∪ C.filter (flip A x)
  by_contra! a
  have bound : (D.image g ∪ T).card < (range n).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _)) a
  obtain ⟨j,t,k⟩ := exists_mem_notMem_of_card_lt_card bound
  have ok (z) (v : z ∈ D) : g z ≠ j := fun eq =>
    k (mem_union_left _ (mem_image.mpr ⟨z,v,eq⟩))
  apply q
  refine ⟨Function.update g x j,?_,?_,?_⟩
  · intro y u
    by_cases d : y = x
    · subst y; rw [Function.update_self]; exact mem_range.mp t
    rw [Function.update_of_ne d]
    exact b _ (mem_erase.mpr ⟨d,u⟩)
  · intro y u z v r
    by_cases d : y = x
    · subst y
      rw [Function.update_self,Function.update_of_ne (o.ne r).symm]
      exact (ok z (mem_union_left _ (mem_filter.mpr ⟨v,r⟩))).symm
    rw [Function.update_of_ne d]
    by_cases i : z = x
    · subst z
      rw [Function.update_self]
      exact ok y (mem_union_right _ (mem_filter.mpr ⟨u,r⟩))
    rw [Function.update_of_ne i]
    exact h _ (mem_erase.mpr ⟨d,u⟩) _ (mem_erase.mpr ⟨i,v⟩) r
  intro y u z v r
  by_cases d : y = x
  · subst y
    rw [Function.update_self]
    exact fun eq => k (mem_union_right _ (eq.symm ▸ cover z v r))
  rw [Function.update_of_ne d]
  exact e _ (mem_erase.mpr ⟨d,u⟩) z v r


/-- In a deficient vertex all outgoing arcs lead to light vertices and
at least one to a sink. Weight an arc by the type of its head. -/
theorem edgeBalance (A : V → V → Prop) (K : Finset V) (hm : 2 ≤ m)
    (deg : ∀ z ∈ K, 2*m ≤ bothDeg A K z)
    (cap : ∀ z ∈ K, (K.filter (A z)).card ≤ m+1)
    (drop : ∀ z ∈ K, bothDeg A K z < 2*(K.filter (A z)).card →
      (∀ w ∈ K, A z w → (K.filter (A w)).card < m) ∧
       ∃ w ∈ K, (K.filter (A w)).card = 0) :
    ∀ z ∈ K, bothDeg A K z = 2*(K.filter (A z)).card := by
  let W (x : V) := if (K.filter (A x)).card < m then m-1 else m+1
  let O (x : V) := ∑ y ∈ K.filter (A x), W y
  let I (x : V) := (K.filter (flip A x)).card * W x
  have top (x : V) : O x ≤ (K.filter (A x)).card * (m+1) := by
    calc
      _ ≤ ∑ _y ∈ K.filter (A x), (m+1) := by
        apply sum_le_sum
        intro y _
        unfold W
        split <;> omega
      _ = _ := by rw [sum_const,smul_eq_mul]
  have light (x) (u : x ∈ K) (l : (K.filter (A x)).card < m) :
      O x ≤ I x ∧ (O x = I x → 0 < (K.filter (A x)).card) := by
    have h := deg x u
    unfold bothDeg at h
    unfold I W
    rw [if_pos l]
    have i := Nat.mul_le_mul_right (m-1) (show m+1 ≤ (K.filter (flip A x)).card by omega)
    rw [mul_comm (m+1)] at i
    refine ⟨(top x).trans ((Nat.mul_le_mul_right _ (by omega : (K.filter (A x)).card ≤ m-1)).trans i),?_⟩
    intro e
    have j := top x
    have := Nat.mul_pos (by omega : 0 < m-1) (by omega : 0 < m+1)
    by_contra! t
    rw [show (K.filter (A x)).card = 0 by omega,zero_mul] at j
    omega
  have le (x) (u : x ∈ K) : O x ≤ I x := by
    by_cases l : (K.filter (A x)).card < m
    · exact (light x u l).1
    unfold I W
    rw [if_neg l]
    by_cases b : bothDeg A K x < 2*(K.filter (A x)).card
    · have h := deg x u
      have c := cap x u
      unfold bothDeg at h b
      have a : O x = (K.filter (A x)).card * (m-1) := by
        unfold O W
        rw [← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro y v
        exact if_pos ((drop x u b).1 _ (mem_filter.mp v).1 (mem_filter.mp v).2)
      rw [a]
      apply (Nat.mul_le_mul_right _ c).trans
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    unfold bothDeg at b
    exact (top x).trans (Nat.mul_le_mul_right _ (by omega))
  have eq := weightBalance A K W le
  have ok (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    by_contra! b
    obtain ⟨y,v,j⟩ := (drop x u b).2
    have := (light y v (by omega)).2 (eq y v)
    omega
  intro z t
  symm
  apply (sum_eq_sum_iff_of_le ok).mp _ z t
  rw [← mul_sum,bothMass]
  rfl


theorem edgePaint (o : Asym A) (hp : 0 < p) (miss : ¬OutQuad A U p 0 0 1) :
    Paint A U (2*(p+1)+3) := by
  let m := p+1
  have hm : 2 ≤ m := by omega
  let B := U.filter fun x => p+3 ≤ (U.filter (A x)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (i : x ∈ B) : p+3 ≤ (U.filter (A x)).card := (mem_filter.mp i).2
  obtain ⟨f,lim,good,one,_⟩ := quadClasses (B := B) o
    (fun x u y v z i w l xy yz zw => edgeClose o miss (sub u) (sub v) (sub i) (sub l)
      xy yz zw (big x u) (big w l))
  by_contra bad
  obtain ⟨K,s,⟨z₀,g₀⟩,list⟩ := fixedCore o (fun x i => (lim x i).trans_le
    (show 3 ≤ 2*(p+1)+3 by omega)) good bad
  have ku : K ⊆ U := s.trans sdiff_subset
  have diff {x y} (u : x ∈ B) (v : y ∈ K) : x ≠ y := fun e => (mem_sdiff.mp (s v)).2 (e ▸ u)
  have deg (z) (i : z ∈ K) : 2*m ≤ bothDeg A K z := by
    have := list z i (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at this
    omega
  have cap (z) (i : z ∈ K) : (U.filter (A z)).card ≤ m+1 := by
    by_contra! e
    exact (mem_sdiff.mp (s i)).2 (mem_filter.mpr ⟨ku i,by omega⟩)
  have small (z) (i : z ∈ K) := (card_le_card (filter_subset_filter (A z) ku)).trans (cap z i)
  have hit (z) (i : z ∈ K) (g : bothDeg A K z + (m+1-(K.filter (A z)).card) ≤ 2*m+1) :
      ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
    let D := (U.filter (A z)) \ (K.filter (A z))
    have h : D.card = (U.filter (A z)).card - (K.filter (A z)).card :=
      card_sdiff_of_subset (filter_subset_filter _ ku)
    by_contra no
    have b := list z i (insert 0 (D.image f)) (by
      intro y v a
      rcases a with e|e
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨y,mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨sub v,e⟩,fun j => diff v (mem_filter.mp j).1 rfl⟩,rfl⟩))
      by_cases t : 1 ≤ f y
      · obtain ⟨x,u,xy⟩ := one y v t
        exact (no ⟨x,u,y,v,xy,e⟩).elim
      exact mem_insert.mpr (.inl (by omega)))
    have := card_insert_le 0 (D.image f)
    have : (D.image f).card ≤ D.card := card_image_le
    have := cap z i
    omega
  have lock (x) (u : x ∈ B) (y) (v : y ∈ B) (z) (i : z ∈ K)
      (xy : A x y) (yz : A y z) (w) (l : w ∈ K) (zw : A z w)
      (live : 0 < (K.filter (A w)).card) :
      (K.filter (A w)).card < m ∧ A x w ∧ A x z ∧ (U.filter (A x)).card = p+3 := by
    have get (t) (a : t ∈ K.filter (A w)) :=
      edgeLock o miss (sub u) (sub v) (ku i) (ku l) (ku (mem_filter.mp a).1) xy yz zw
        (mem_filter.mp a).2 (diff u l) (diff u (mem_filter.mp a).1)
        (diff v (mem_filter.mp a).1) (big x u)
    obtain ⟨t,a⟩ := card_pos.mp live
    obtain ⟨xz,xw,_,sz⟩ := get t a
    refine ⟨?_,xw,xz,sz⟩
    have inc : insert y (insert z (insert w (K.filter (A w)))) ⊆ U.filter (A x) := by
      apply insert_subset (mem_filter.mpr ⟨sub v,xy⟩)
      apply insert_subset (mem_filter.mpr ⟨ku i,xz⟩)
      apply insert_subset (mem_filter.mpr ⟨ku l,xw⟩)
      exact fun t r => mem_filter.mpr ⟨ku (mem_filter.mp r).1,(get t r).2.2.1⟩
    have b := card_le_card inc
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem] at b
    · omega
    · exact fun j => o.ne (mem_filter.mp j).2 rfl
    · simp only [mem_insert,not_or]
      exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩
    simp only [mem_insert,not_or]
    exact ⟨diff v i,diff v l,fun h => diff v (mem_filter.mp h).1 rfl⟩
  have drop (z) (i : z ∈ K) (b : bothDeg A K z < 2*(K.filter (A z)).card) :
      (∀ w ∈ K, A z w → (K.filter (A w)).card < m) ∧
       ∃ w ∈ K, (K.filter (A w)).card = 0 := by
    have := small z i
    have := deg z i
    obtain ⟨x,u,y,v,xy,yz⟩ := hit z i (by omega)
    constructor
    · intro w l zw
      by_cases a : 0 < (K.filter (A w)).card
      · exact (lock x u y v z i xy yz w l zw a).1
      omega
    by_contra! all
    have h (w) (j : w ∈ K.filter (A z)) :=
      lock x u y v z i xy yz w (mem_filter.mp j).1 (mem_filter.mp j).2
        (Nat.pos_of_ne_zero (all w (mem_filter.mp j).1))
    obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (A z)).card by omega)
    obtain ⟨_,_,xz,sz⟩ := h w j
    have inc : insert y (insert z (K.filter (A z))) ⊆ U.filter (A x) := by
      apply insert_subset (mem_filter.mpr ⟨sub v,xy⟩)
      apply insert_subset (mem_filter.mpr ⟨ku i,xz⟩)
      exact fun t r => mem_filter.mpr ⟨ku (mem_filter.mp r).1,(h t r).2.1⟩
    have e := card_le_card inc
    rw [card_insert_of_notMem,card_insert_of_notMem] at e
    · omega
    · exact fun j => o.ne (mem_filter.mp j).2 rfl
    simp only [mem_insert,not_or]
    exact ⟨diff v i,fun r => diff v (mem_filter.mp r).1 rfl⟩
  have eq := edgeBalance A K hm deg small drop
  have full (z) (i : z ∈ K) : (K.filter (A z)).card = m+1 := by
    have := deg z i
    have := small z i
    have := eq z i
    by_contra b
    obtain ⟨x,u,y,v,xy,yz⟩ := hit z i (by omega)
    obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (A z)).card by omega)
    obtain ⟨l,zw⟩ := mem_filter.mp j
    have := deg w l
    have := eq w l
    have := (lock x u y v z i xy yz w l zw (by omega)).1
    omega

  have first : ∃ x ∈ B, A x z₀ := by
    by_contra none
    have same := eq_of_subset_of_card_le (filter_subset_filter (A z₀) ku)
      ((cap z₀ g₀).trans (full z₀ g₀).ge)
    have e := list z₀ g₀ ∅ (by
      intro y v r
      rcases r with a|a
      · have j : y ∈ U.filter (A z₀) := mem_filter.mpr ⟨sub v,a⟩
        rw [← same] at j
        exact (diff v (mem_filter.mp j).1 rfl).elim
      exact (none ⟨y,v,a⟩).elim)
    rw [card_empty,eq z₀ g₀,full z₀ g₀] at e
    omega
  obtain ⟨x,u,xz⟩ := first
  obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (A z₀)).card by rw [full z₀ g₀]; omega)
  obtain ⟨l,zw⟩ := mem_filter.mp j
  have get (t) (a : t ∈ K.filter (A w)) :
      A x w ∧ A x t ∧ (U.filter (A x)).card = p+3 := by
    obtain ⟨i,wt⟩ := mem_filter.mp a
    obtain ⟨r,b,c⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z₀} : Finset V).card < (K.filter (A t)).card by rw [card_singleton,full t i]; omega)
    obtain ⟨v,tr⟩ := mem_filter.mp b
    obtain ⟨xw,xt,_,sz⟩ := edgeLock o miss (sub u) (ku g₀) (ku l) (ku i) (ku v)
      xz zw wt tr (diff u i) (diff u v) (fun e => c (by simp [e])) (big x u)
    exact ⟨xw,xt,sz⟩
  obtain ⟨t,a⟩ := card_pos.mp (show 0 < (K.filter (A w)).card by rw [full w l]; omega)
  obtain ⟨xw,_,sz⟩ := get t a
  have inc : insert z₀ (insert w (K.filter (A w))) ⊆ U.filter (A x) := by
    apply insert_subset (mem_filter.mpr ⟨ku g₀,xz⟩)
    apply insert_subset (mem_filter.mpr ⟨ku l,xw⟩)
    exact fun r e => mem_filter.mpr ⟨ku (mem_filter.mp e).1,(get r e).2.1⟩
  have e := card_le_card inc
  rw [card_insert_of_notMem,card_insert_of_notMem,full w l] at e
  · omega
  · exact fun j => o.ne (mem_filter.mp j).2 rfl
  simp only [mem_insert,not_or]
  exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B K : Finset V}
  {x y z w t : V} {p m : ℕ}

theorem fixedLists (o : Asym A) {f : V → ℕ} {R : V → ℕ}
    (lim : ∀ x ∈ B, f x < R x) (good : ∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y)
    (bad : ¬RestrictedColor A U R) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ x ∈ K, ∀ T : Finset ℕ,
      (∀ y ∈ B, A x y ∨ A y x → f y ∈ T) → R x ≤ bothDeg A K x + T.card := by
  let col (C : Finset V) := ∃ g : V → ℕ, (∀ x ∈ C, g x < R x) ∧
    (∀ x ∈ C, ∀ y ∈ C, A x y → g x ≠ g y) ∧
    ∀ x ∈ C, ∀ y ∈ B, A x y ∨ A y x → g x ≠ f y
  have no : ¬col (U \ B) := by
    rintro ⟨g,h,e,b⟩
    apply bad
    refine ⟨fun x => if x ∈ B then f x else g x,?_,?_⟩
    · intro x u
      dsimp only
      split
      next i => exact lim x i
      next i => exact h x (mem_sdiff.mpr ⟨u,i⟩)
    intro x u y v a
    dsimp only
    split_ifs with i j j
    · exact good x i y j a
    · exact (b y (mem_sdiff.mpr ⟨v,j⟩) x i (.inr a)).symm
    · exact b x (mem_sdiff.mpr ⟨u,i⟩) y j (.inl a)
    exact e x (mem_sdiff.mpr ⟨u,i⟩) y (mem_sdiff.mpr ⟨v,j⟩) a
  obtain ⟨C,u,mini⟩ := exists_min_image ((U \ B).powerset.filter fun Z => ¬col Z)
    Finset.card ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have inc := mem_powerset.mp s
  refine ⟨C,inc,?_,?_⟩
  · by_contra! h
    subst C
    exact q ⟨fun _ => 0,by simp,by simp,by simp⟩
  intro x m T cover
  have small : col (C.erase x) := by
    by_contra h
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),h⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  obtain ⟨g,b,h,e⟩ := small
  let D := C.filter (A x) ∪ C.filter (flip A x)
  by_contra! a
  have bound : (D.image g ∪ T).card < (range (R x)).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _)) a
  obtain ⟨j,t,k⟩ := exists_mem_notMem_of_card_lt_card bound
  have ok (z) (v : z ∈ D) : g z ≠ j := fun eq =>
    k (mem_union_left _ (mem_image.mpr ⟨z,v,eq⟩))
  apply q
  refine ⟨Function.update g x j,?_,?_,?_⟩
  · intro y u
    by_cases d : y = x
    · subst y; rw [Function.update_self]; exact mem_range.mp t
    rw [Function.update_of_ne d]
    exact b _ (mem_erase.mpr ⟨d,u⟩)
  · intro y u z v r
    by_cases d : y = x
    · subst y
      rw [Function.update_self,Function.update_of_ne (o.ne r).symm]
      exact (ok z (mem_union_left _ (mem_filter.mpr ⟨v,r⟩))).symm
    rw [Function.update_of_ne d]
    by_cases i : z = x
    · subst z
      rw [Function.update_self]
      exact ok y (mem_union_right _ (mem_filter.mpr ⟨u,r⟩))
    rw [Function.update_of_ne i]
    exact h _ (mem_erase.mpr ⟨d,u⟩) _ (mem_erase.mpr ⟨i,v⟩) r
  intro y u z v r
  by_cases d : y = x
  · subst y
    rw [Function.update_self]
    exact fun eq => k (mem_union_right _ (eq.symm ▸ cover z v r))
  rw [Function.update_of_ne d]
  exact e _ (mem_erase.mpr ⟨d,u⟩) z v r



def Secure (A : V → V → Prop) (S U : Finset V) (x : V) : Prop :=
  (∀ y ∈ S, A x y → y ∈ U) ∧ ∃ y ∈ U, ∃ z ∈ U, A x y ∧ A y z

noncomputable def Highest (A : V → V → Prop) (S U : Finset V) (m : ℕ) :=
  U.filter fun x => m+2 ≤ (S.filter (A x)).card ∧ m+1 ≤ (U.filter (A x)).card

def PureLock (A : V → V → Prop) (S U : Finset V) (m : ℕ) : Prop :=
  ∀ x ∈ Highest A S U m, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
    A x y → A y z → A z w → x ≠ w →
    A x z ∧ A x w ∧ (S.filter (A x)).card = m+2

def LastLock (A : V → V → Prop) (S U : Finset V) (m : ℕ) : Prop :=
  ∀ x ∈ Highest A S U m, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U, ∀ t ∈ S,
    A x y → A y z → A z w → A w t → x ≠ w → x ≠ t → y ≠ t →
    A x z ∧ A x w ∧ A x t ∧ (S.filter (A x)).card = m+2

theorem shareClose (hm : 0 < m) (o : Asym A) (sub : U ⊆ S)
    (rule : PureLock A S U m ∨ LastLock A S U m)
    (u : x ∈ Highest A S U m) (v : y ∈ Highest A S U m)
    (i : z ∈ Highest A S U m) (l : w ∈ Highest A S U m)
    (xy : A x y) (yz : A y z) (zw : A z w) : x = w := by
  by_contra ne
  have bu : Highest A S U m ⊆ U := filter_subset _ _
  have last := (mem_filter.mp l).2.1
  rcases rule with h|h
  · obtain ⟨xz,_,sz⟩ := h x u y (bu v) z (bu i) w (bu l) xy yz zw ne
    have inc : insert y (insert z (U.filter (A z))) ⊆ S.filter (A x) := by
      apply insert_subset (mem_filter.mpr ⟨sub (bu v),xy⟩)
      apply insert_subset (mem_filter.mpr ⟨sub (bu i),xz⟩)
      intro b j
      obtain ⟨a,e⟩ := mem_filter.mp j
      exact mem_filter.mpr ⟨sub a,(h x u y (bu v) z (bu i) b a xy yz e
        (fun t => o _ _ xz (t.symm ▸ e))).2.1⟩
    have a := card_le_card inc
    rw [card_insert_of_notMem,card_insert_of_notMem] at a
    · have := (mem_filter.mp i).2.2; omega
    · exact fun j => o.ne (mem_filter.mp j).2 rfl
    simp only [mem_insert,not_or]
    exact ⟨o.ne yz,fun j => o _ _ yz (mem_filter.mp j).2⟩
  have get (j : V) (e : j ∈ S.filter (A w)) (a : x ≠ j) (b : y ≠ j) :=
    h x u y (bu v) z (bu i) w (bu l) j (mem_filter.mp e).1 xy yz zw (mem_filter.mp e).2 ne a b
  obtain ⟨j,h,g⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < (S.filter (A w)).card by
      have := card_insert_le x {y}; rw [card_singleton] at this; omega)
  obtain ⟨_,xw,_,sz⟩ := get j h (fun e => g (by simp [e])) (fun e => g (by simp [e]))
  have sub2 : S.filter (A w) ⊆ S.filter (A x) := by
    intro b r
    by_cases e : y = b
    · subst b
      exact mem_filter.mpr ⟨sub (bu v),xy⟩
    exact mem_filter.mpr ⟨(mem_filter.mp r).1,(get b r
      (fun a => o _ _ xw (a.symm ▸ (mem_filter.mp r).2)) e).2.2.1⟩
  have eq := eq_of_subset_of_card_le sub2 (by omega)
  have a : w ∈ S.filter (A x) := mem_filter.mpr ⟨sub (bu l),xw⟩
  rw [← eq] at a
  exact o.ne (mem_filter.mp a).2 rfl

theorem relay (sub : U ⊆ S)
    (rule : PureLock A S U m ∨ LastLock A S U m)
    (u : x ∈ Highest A S U m) (v : y ∈ Highest A S U m)
    (i : z ∈ U) (l : w ∈ U) (k : t ∈ U)
    (xy : A x y) (yz : A y z) (zw : A z w) (wt : A w t)
    (xw : x ≠ w) (xt : x ≠ t) (yt : y ≠ t) :
    A x z ∧ A x w ∧ A x t ∧ (S.filter (A x)).card = m+2 := by
  have j := (mem_filter.mp v).1
  rcases rule with h|h
  · obtain ⟨xz,xw',sz⟩ := h x u y j z i w l xy yz zw xw
    have yw := (h y v z i w l t k yz zw wt yt).1
    have xw'' := (h x u y j w l t k xy yw wt xt).2.1
    exact ⟨xz,xw',xw'',sz⟩
  exact h x u y j z i w l t (sub k) xy yz zw wt xw xt yt

theorem relayLimit (o : Asym A) (sub : U ⊆ S)
    (rule : PureLock A S U m ∨ LastLock A S U m)
    (u : x ∈ Highest A S U m) (v : y ∈ Highest A S U m)
    (i : z ∈ U) (l : w ∈ U) (xy : A x y) (yz : A y z) (zw : A z w)
    (xw : x ≠ w) (yw : y ≠ w) (k : K ⊆ U)
    (avoid : ∀ t ∈ K, x ≠ t ∧ y ≠ t)
    (live : 0 < (K.filter (A w)).card) :
    (K.filter (A w)).card < m ∧ A x w ∧ A x z ∧ (S.filter (A x)).card = m+2 := by
  have get (t) (a : t ∈ K.filter (A w)) :=
    relay sub rule u v i l (k (mem_filter.mp a).1) xy yz zw (mem_filter.mp a).2 xw
      (avoid t (mem_filter.mp a).1).1 (avoid t (mem_filter.mp a).1).2
  obtain ⟨t,a⟩ := card_pos.mp live
  obtain ⟨xz,xw',_,sz⟩ := get t a
  refine ⟨?_,xw',xz,sz⟩
  have inc : insert y (insert z (insert w (K.filter (A w)))) ⊆ S.filter (A x) := by
    apply insert_subset (mem_filter.mpr ⟨sub (mem_filter.mp v).1,xy⟩)
    apply insert_subset (mem_filter.mpr ⟨sub i,xz⟩)
    apply insert_subset (mem_filter.mpr ⟨sub l,xw'⟩)
    exact fun t r => mem_filter.mpr ⟨sub (k (mem_filter.mp r).1),(get t r).2.2.1⟩
  have b := card_le_card inc
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem] at b
  · omega
  · exact fun j => o.ne (mem_filter.mp j).2 rfl
  · simp only [mem_insert,not_or]
    exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩
  simp only [mem_insert,not_or]
  exact ⟨o.ne yz,yw,fun h => (avoid _ (mem_filter.mp h).1).2 rfl⟩

noncomputable def Tint (A : V → V → Prop) (S U : Finset V) (m : ℕ) (x : V) : ℕ :=
  if Secure A S U x then 2*m+3 else 2*m+2

theorem sharedList (sz : PureLock A S U m ∨ 2 ≤ m) (o : Asym A) (sub : U ⊆ S) (hm : 0 < m)
    (rule : PureLock A S U m ∨ LastLock A S U m) :
    RestrictedColor A U (Tint A S U m) := by
  let B := Highest A S U m
  have bu : B ⊆ U := filter_subset _ _
  obtain ⟨f,lim,good,one,two⟩ := quadClasses (B := B) o
    (fun _ u _ v _ i _ l => shareClose hm o sub rule u v i l)
  by_contra bad
  obtain ⟨K,s,live,list⟩ := fixedLists o (fun x i => (lim x i).trans_le
    (show 3 ≤ Tint A S U m x by unfold Tint; split <;> omega)) good bad
  have ku : K ⊆ U := s.trans sdiff_subset
  have diff {x y} (u : x ∈ B) (v : y ∈ K) : x ≠ y := fun e => (mem_sdiff.mp (s v)).2 (e ▸ u)
  let d (z : V) := (K.filter (A z)).card
  have deg (z) (i : z ∈ K) : 2*m ≤ bothDeg A K z + 1 := by
    have a := list z i (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at a
    unfold Tint at a
    split at a <;> omega
  have ext (z) (i : z ∈ K) (g : m+1 ≤ (U.filter (A z)).card) :
      (U.filter (A z)).card ≤ m+1 ∧ ∀ y ∈ S, A z y → y ∈ U := by
    have h : (S.filter (A z)).card ≤ m+1 := by
      by_contra! e
      exact (mem_sdiff.mp (s i)).2 (mem_filter.mpr ⟨ku i,by omega,g⟩)
    have inc := filter_subset_filter (A z) sub
    have eq := eq_of_subset_of_card_le inc (h.trans g)
    refine ⟨(card_le_card inc).trans h,?_⟩
    intro y v a
    have j : y ∈ S.filter (A z) := mem_filter.mpr ⟨v,a⟩
    rw [← eq] at j
    exact (mem_filter.mp j).1
  have cap (z) (i : z ∈ K) : (U.filter (A z)).card ≤ m+1 := by
    by_contra! h
    exact h.not_ge (ext z i h.le).1
  have small (z) (i : z ∈ K) : d z ≤ m+1 :=
    (card_le_card (filter_subset_filter _ ku)).trans (cap z i)
  have away (z) (i : z ∈ K) (h : m+1 ≤ d z) (y) (v : y ∈ B) (a : A z y) : False := by
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A z) ku) ((cap z i).trans h)
    have j : y ∈ U.filter (A z) := mem_filter.mpr ⟨bu v,a⟩
    rw [← eq] at j
    exact diff v (mem_filter.mp j).1 rfl
  have noTwo (z) (i : z ∈ K) (h : m ≤ d z) (y) (v : y ∈ B) (a : A y z) (b : 2 ≤ f y) : False := by
    obtain ⟨x,u,t,j,xt,ty⟩ := two y v b
    have := (relayLimit o sub rule u j (bu v) (ku i) xt ty a (diff u i) (diff j i)
      ku (fun _ l => ⟨diff u l,diff j l⟩) (lt_of_lt_of_le hm h)).1
    exact h.not_gt this
  have hard (z) (i : z ∈ K) (h : m ≤ d z) : 2*m ≤ bothDeg A K z := by
    have a := list z i (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at a
    by_cases b : m+1 ≤ (U.filter (A z)).card
    · by_cases e : ∃ y ∈ U, ∃ t ∈ U, A z y ∧ A y t
      · rw [Tint,if_pos (show Secure A S U z from ⟨(ext z i b).2,e⟩)] at a
        omega
      have g := list z i (range 2) (by
        intro y v r
        apply mem_range.mpr
        by_contra! t
        rcases r with r|r
        · obtain ⟨w,j⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos m) (mem_filter.mp v).2.2)
          exact e ⟨y,bu v,w,(mem_filter.mp j).1,r,(mem_filter.mp j).2⟩
        exact noTwo z i h y v r t)
      rw [card_range] at g
      unfold Tint at g
      split at g <;> omega
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A z) ku)
      ((show (U.filter (A z)).card ≤ m by omega).trans h)
    have g := list z i (range 2) (by
      intro y v r
      apply mem_range.mpr
      by_contra! t
      rcases r with r|r
      · have j : y ∈ U.filter (A z) := mem_filter.mpr ⟨bu v,r⟩
        rw [← eq] at j
        exact diff v (mem_filter.mp j).1 rfl
      exact noTwo z i h y v r t)
    rw [card_range] at g
    unfold Tint at g
    split at g <;> omega

  let W (x : V) := if 0 < d x then 1 else 0
  let out (x : V) := ∑ y ∈ K.filter (A x), W y
  let inn (x : V) := (K.filter (flip A x)).card
  have cnt (x) : out x = ((K.filter (A x)).filter (fun y => 0 < d y)).card := by
    simp only [out,W,card_filter]
  have weak (x) : out x ≤ d x := by rw [cnt]; exact card_filter_le _ _
  have strict (z) (i : z ∈ K) (b : d z = m+1) (a : inn z ≤ m) :
      0 < inn z ∧ out z ≤ inn z ∧
      (out z = inn z → ∃ w ∈ K, 0 < d w ∧ d w < m) := by
    have hi : m+1 ≤ (U.filter (A z)).card := b.ge.trans (card_le_card (filter_subset_filter _ ku))
    have h := list z i (range 2) (by
      intro y v e
      apply mem_range.mpr
      by_contra! g
      exact noTwo z i (by omega) y v (e.resolve_left (away z i b.ge y v)) g)
    rw [card_range] at h
    change Tint A S U m z ≤ d z + inn z + 2 at h
    have contact (g : Tint A S U m z > d z + inn z + 1) :
        ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
      by_contra none
      have l := list z i (range 1) (by
        intro y v e
        apply mem_range.mpr
        by_contra! t
        obtain ⟨x,u,xy⟩ := one y v t
        exact none ⟨x,u,y,v,xy,e.resolve_left (away z i b.ge y v)⟩)
      rw [card_range] at l
      exact g.not_ge l
    let J := (K.filter (A z)).filter (fun w => 0 < d w)
    have key (g : Tint A S U m z > d z + inn z + 1) (e : 0 < out z ∨ PureLock A S U m) :
        out z ≤ m ∧ (0 < out z → ∃ w ∈ K, 0 < d w ∧ d w < m) ∧ ¬PureLock A S U m := by
      obtain ⟨x,u,y,v,xy,yz⟩ := contact g
      have bound (T : Finset V) (f : T ⊆ K.filter (A z))
          (r : ∀ w ∈ T, A x w) (xz : A x z) (q : (S.filter (A x)).card = m+2) : T.card ≤ m := by
        have inc : insert y (insert z T) ⊆ S.filter (A x) := by
          apply insert_subset (mem_filter.mpr ⟨sub (bu v),xy⟩)
          apply insert_subset (mem_filter.mpr ⟨sub (ku i),xz⟩)
          exact fun t j => mem_filter.mpr ⟨sub (ku (mem_filter.mp (f j)).1),r t j⟩
        have c := card_le_card inc
        rw [card_insert_of_notMem,card_insert_of_notMem] at c
        · omega
        · exact fun j => o.ne (mem_filter.mp (f j)).2 rfl
        simp only [mem_insert,not_or]
        exact ⟨diff v i,fun j => diff v (mem_filter.mp (f j)).1 rfl⟩
      have nope : ¬PureLock A S U m := by
        intro pure
        have hit (w) (j : w ∈ K.filter (A z)) := pure x u y (bu v) z (ku i) w
          (ku (mem_filter.mp j).1) xy yz (mem_filter.mp j).2 (diff u (mem_filter.mp j).1)
        obtain ⟨w,j⟩ := card_pos.mp (show 0 < d z by omega)
        obtain ⟨xz,_,q⟩ := hit w j
        have l : d z ≤ m := bound _ Subset.rfl (fun t k => (hit t k).2.1) xz q
        omega
      have hit (w) (j : w ∈ J) :=
        relayLimit o sub rule u v (ku i) (ku (mem_filter.mp (mem_filter.mp j).1).1)
          xy yz (mem_filter.mp (mem_filter.mp j).1).2
          (diff u (mem_filter.mp (mem_filter.mp j).1).1) (diff v (mem_filter.mp (mem_filter.mp j).1).1)
          ku (fun _ t => ⟨diff u t,diff v t⟩) (mem_filter.mp j).2
      have jpos : 0 < J.card := by rw [← show out z = J.card from cnt z]; exact e.resolve_right nope
      obtain ⟨w,j⟩ := card_pos.mp jpos
      obtain ⟨l,_,xz,q⟩ := hit w j
      rw [cnt]
      exact ⟨bound J (filter_subset _ _) (fun t k => (hit t k).2.1) xz q,
        fun _ => ⟨w,(mem_filter.mp (mem_filter.mp j).1).1,(mem_filter.mp j).2,l⟩,nope⟩
    by_cases j : 0 < out z
    · obtain ⟨w,r⟩ := card_pos.mp (show 0 < J.card by rw [← show out z = J.card from cnt z]; exact j)
      obtain ⟨l,g⟩ := mem_filter.mp r
      obtain ⟨t,k⟩ := card_pos.mp g
      have sec : Secure A S U z := ⟨(ext z i hi).2,w,ku (mem_filter.mp l).1,t,ku (mem_filter.mp k).1,
        (mem_filter.mp l).2,(mem_filter.mp k).2⟩
      have val : Tint A S U m z = 2*m+3 := if_pos sec
      obtain ⟨q,ex,_⟩ := key (by omega) (.inl j)
      exact ⟨by omega,by omega,fun _ => ex j⟩
    have min : 2*m+2 ≤ Tint A S U m z := by unfold Tint; split <;> omega
    have ip : 0 < inn z := by
      by_contra! b'
      have pure := sz.resolve_right (by omega)
      exact (key (by omega) (.inr pure)).2.2 pure
    exact ⟨ip,by omega,by intro; omega⟩
  have le (x) (i : x ∈ K) : out x ≤ inn x * W x := by
    unfold W
    have h := weak x
    split
    · rw [mul_one]
      have g : 2*m ≤ d x + inn x + 1 := deg x i
      by_cases b : m ≤ d x
      · have : 2*m ≤ d x + inn x := hard x i b
        have := small x i
        by_cases j : inn x < d x
        · exact (strict x i (by omega) (by omega)).2.1
        omega
      omega
    omega
  have eq (x) (i : x ∈ K) (a : 0 < d x) : out x = inn x := by
    have e : out x = inn x * W x := weightBalance A K W le x i
    simpa [W,a] using e
  have heavy (x) (i : x ∈ K) (a : 0 < d x) : m ≤ d x := by
    have g : 2*m ≤ d x + inn x + 1 := deg x i
    have := eq x i a
    have := weak x
    omega
  have bal (x) (i : x ∈ K) (a : 0 < d x) : d x = inn x := by
    have g : 2*m ≤ d x + inn x := hard x i (heavy x i a)
    have h := small x i
    have e := eq x i a
    have := weak x
    by_contra b
    obtain ⟨w,v,l,r⟩ := (strict x i (by omega) (by omega)).2.2 e
    exact r.not_ge (heavy w v l)
  have pos (x) (i : x ∈ K) : 0 < d x := by
    by_contra! h
    have g : 2*m ≤ d x + inn x + 1 := deg x i
    obtain ⟨y,j⟩ := card_pos.mp (show 0 < inn x by omega)
    obtain ⟨v,yx⟩ := mem_filter.mp j
    have a : 0 < d y := card_pos.mpr ⟨x,mem_filter.mpr ⟨i,yx⟩⟩
    have q := (eq y v a).trans (bal y v a).symm
    rw [cnt] at q
    have same := eq_of_subset_of_card_le (filter_subset _ (K.filter (A y))) q.ge
    have l : x ∈ K.filter (A y) := mem_filter.mpr ⟨i,yx⟩
    rw [← same] at l
    exact h.not_gt (mem_filter.mp l).2

  have full (z) (i : z ∈ K) : d z = m+1 := by
    have g := heavy z i (pos z i)
    have l := small z i
    have e := bal z i (pos z i)
    by_contra b
    have val : bothDeg A K z = 2*m := show d z + inn z = 2*m by omega
    have hit : ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
      by_contra none
      let D := (U.filter (A z)) \ (K.filter (A z))
      have j : D.card = (U.filter (A z)).card - d z :=
        card_sdiff_of_subset (filter_subset_filter _ ku)
      have t := list z i (insert 0 (D.image f)) (by
        intro y v a
        rcases a with a|a
        · exact mem_insert.mpr (.inr (mem_image.mpr ⟨y,mem_sdiff.mpr
            ⟨mem_filter.mpr ⟨bu v,a⟩,fun k => diff v (mem_filter.mp k).1 rfl⟩,rfl⟩))
        by_cases h : 1 ≤ f y
        · obtain ⟨x,u,xy⟩ := one y v h
          exact (none ⟨x,u,y,v,xy,a⟩).elim
        exact mem_insert.mpr (.inl (by omega)))
      have := card_insert_le 0 (D.image f)
      have : (D.image f).card ≤ D.card := card_image_le
      have := cap z i
      by_cases h : m+1 ≤ (U.filter (A z)).card
      · obtain ⟨w,v⟩ := card_pos.mp (pos z i)
        obtain ⟨a,r⟩ := mem_filter.mp v
        obtain ⟨y,u⟩ := card_pos.mp (pos w a)
        rw [Tint,if_pos (show Secure A S U z from
          ⟨(ext z i h).2,w,ku a,y,ku (mem_filter.mp u).1,r,(mem_filter.mp u).2⟩)] at t
        omega
      unfold Tint at t
      split at t <;> omega
    obtain ⟨x,u,y,v,xy,yz⟩ := hit
    obtain ⟨w,j⟩ := card_pos.mp (pos z i)
    obtain ⟨a,zw⟩ := mem_filter.mp j
    exact (relayLimit o sub rule u v (ku i) (ku a) xy yz zw (diff u a) (diff v a)
      ku (fun _ t => ⟨diff u t,diff v t⟩) (pos w a)).1.not_ge (heavy w a (pos w a))
  obtain ⟨z,i⟩ := live
  obtain ⟨w,j⟩ := card_pos.mp (pos z i)
  obtain ⟨l,zw⟩ := mem_filter.mp j
  have first : ∃ x ∈ B, A x z := by
    by_contra none
    have e := list z i ∅ (by
      intro y v r
      exact (none ⟨y,v,r.resolve_left (away z i (full z i).ge y v)⟩).elim)
    obtain ⟨t,k⟩ := card_pos.mp (pos w l)
    have hi := (full z i).ge.trans (card_le_card (filter_subset_filter (A z) ku))
    rw [Tint,if_pos (show Secure A S U z from ⟨(ext z i hi).2,w,ku l,t,ku (mem_filter.mp k).1,
      zw,(mem_filter.mp k).2⟩),card_empty] at e
    change 2*m+3 ≤ d z + inn z + 0 at e
    have := bal z i (pos z i)
    have := full z i
    omega
  obtain ⟨x,u,xz⟩ := first
  have get (t) (a : t ∈ K.filter (A w)) :
      A x w ∧ A x t ∧ (S.filter (A x)).card = m+2 := by
    obtain ⟨v,wt⟩ := mem_filter.mp a
    rcases rule with h|h
    · exact h x u z (ku i) w (ku l) t (ku v) xz zw wt (diff u v)
    obtain ⟨r,b,c⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z} : Finset V).card < (K.filter (A t)).card by
        rw [card_singleton]; exact lt_of_lt_of_eq (by omega : 1 < m+1) (full t v).symm)
    obtain ⟨a,tr⟩ := mem_filter.mp b
    obtain ⟨xw,xt,_,q⟩ := h x u z (ku i) w (ku l) t (ku v) r (sub (ku a))
      xz zw wt tr (diff u v) (diff u a) (fun e => c (by simp [e]))
    exact ⟨xw,xt,q⟩
  obtain ⟨t,a⟩ := card_pos.mp (pos w l)
  obtain ⟨xw,_,q⟩ := get t a
  have inc : insert z (insert w (K.filter (A w))) ⊆ S.filter (A x) := by
    apply insert_subset (mem_filter.mpr ⟨sub (ku i),xz⟩)
    apply insert_subset (mem_filter.mpr ⟨sub (ku l),xw⟩)
    exact fun r e => mem_filter.mpr ⟨sub (ku (mem_filter.mp e).1),(get r e).2.1⟩
  have e := card_le_card inc
  rw [card_insert_of_notMem,card_insert_of_notMem] at e
  · change d w + 1 + 1 ≤ _ at e
    rw [full w l] at e
    omega
  · exact fun j => o.ne (mem_filter.mp j).2 rfl
  simp only [mem_insert,not_or]
  exact ⟨o.ne zw,fun h => o _ _ zw (mem_filter.mp h).2⟩

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

def LocalQuad (A : V → V → Prop) (S U : Finset V) (p q r s : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U, A x y ∧ A y z ∧ A z w ∧ x ≠ w ∧
    QuadBlocks (S.filter (A x) \ {x,y,z,w}) (S.filter (A y) \ {x,y,z,w})
      (S.filter (A z) \ {x,y,z,w}) (S.filter (A w) \ {x,y,z,w}) p q r s

theorem LocalQuad.complete (o : Asym A) (sub : U ⊆ S) (h : LocalQuad A S U p q r s)
    (deg : ∀ i ∈ U, p+q+r+s+(a+b+c+d)+3 ≤ (S.filter (flip A i)).card) :
    QuadRealized A S p q r s a b c d := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  let D : Finset V := {x,y,z,w}
  have room (b') (t' : b' ∈ U) (e : b' ∈ D) :
      p+q+r+s+(a+b+c+d) ≤ (S.filter (flip A b') \ D).card := by
    apply quadRoom (T := D.erase b')
    · have := deg b' t'
      rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    intro j l e
    exact mem_erase.mpr ⟨o.ne e,l⟩
  have dx := room x u (by simp [D])
  have dy := room y v (by simp [D])
  have dz := room z t (by simp [D])
  have dw := room w l (by simp [D])
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ D) (P ∪ Q ∪ R ∪ T) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ D) (P ∪ Q ∪ R ∪ T ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J) c (by omega)
  obtain ⟨L,hL,sL,dL⟩ := selectBlock (S.filter (flip A w) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K) d
    (by omega)
  exact ⟨x,sub u,y,sub v,z,sub t,w,sub l,xy,yz,zw,ne,P,Q,R,T,I,J,K,L,
    i,j,k,hT,hI,hJ,hK,hL,
    hp,hq,hr,hs,sI,sJ,sK,sL,by omega⟩

theorem localLast (o : Asym A) (miss : ¬LocalQuad A S U p 0 0 1)
    (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U) (k : t ∈ S)
    (xy : A x y) (yz : A y z) (zw : A z w) (wt : A w t)
    (xw : x ≠ w) (xt : x ≠ t) (yt : y ≠ t)
    (big : p+3 ≤ (S.filter (A x)).card) :
    A x z ∧ A x w ∧ A x t ∧ (S.filter (A x)).card = p+3 := by
  have fail : ¬p ≤ (S.filter (A x) \ {x,y,z,w,t}).card := by
    intro h
    obtain ⟨P,s,c⟩ := exists_subset_card_eq h
    have a : t ∉ P := fun j => (mem_sdiff.mp (s j)).2 (by simp)
    have b : t ∈ S.filter (A w) \ {x,y,z,w} := by
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨k,wt⟩,by
        simp [xt.symm,yt.symm,(o.ne wt).symm,show t ≠ z from fun e => o _ _ zw (e ▸ wt)]⟩
    apply miss
    refine ⟨x,u,y,v,z,i,w,l,xy,yz,zw,xw,P,∅,∅,{t},?_,empty_subset _,empty_subset _,
      singleton_subset_iff.mpr b,c,rfl,rfl,card_singleton _,?_⟩
    · intro j h'
      obtain ⟨g,r⟩ := mem_sdiff.mp (s h')
      exact mem_sdiff.mpr ⟨g,fun e => r (by simp at e ⊢; tauto)⟩
    simp [a,c]
  have useT (T : Finset V) (bound : p+T.card ≤ (S.filter (A x)).card)
      (a : y ∈ T) (b : A x z → z ∈ T) (c : A x w → w ∈ T) (d : A x t → t ∈ T) : False := by
    apply fail
    apply quadRoom bound
    intro j h g
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact (o.ne g rfl).elim
    · exact a
    · exact b g
    · exact c g
    · exact d g
  have three (a b c : V) : p+({a,b,c} : Finset V).card ≤ (S.filter (A x)).card := by
    have := card_insert_le a {b,c}
    have := card_insert_le b {c}
    rw [card_singleton] at this
    omega
  refine ⟨?_,?_,?_,?_⟩
  · by_contra e
    exact useT _ (three y w t) (by simp) (fun h => (e h).elim) (by simp) (by simp)
  · by_contra e
    exact useT _ (three y z t) (by simp) (by simp) (fun h => (e h).elim) (by simp)
  · by_contra e
    exact useT _ (three y z w) (by simp) (by simp) (by simp) (fun h => (e h).elim)
  by_contra e
  apply useT {y,z,w,t} _ (by simp) (by simp) (by simp) (by simp)
  have := card_insert_le y {z,w,t}
  have := card_insert_le z {w,t}
  have := card_insert_le w {t}
  rw [card_singleton] at this
  omega


theorem localPure (o : Asym A) (miss : ¬LocalQuad A S U p 0 0 0) :
    PureLock A S U p := by
  intro x u y v z i w l xy yz zw xw
  have big := (mem_filter.mp u).2.1
  have fail : ¬p ≤ (S.filter (A x) \ {x,y,z,w}).card := by
    intro h
    obtain ⟨P,k,e⟩ := exists_subset_card_eq h
    exact miss ⟨x,(mem_filter.mp u).1,y,v,z,i,w,l,xy,yz,zw,xw,P,∅,∅,∅,k,
      empty_subset _,empty_subset _,empty_subset _,e,rfl,rfl,rfl,by simp [e]⟩
  have useT (T : Finset V) (g : p+T.card ≤ (S.filter (A x)).card)
      (a : y ∈ T) (b : A x z → z ∈ T) (c : A x w → w ∈ T) : False := by
    apply fail
    apply quadRoom g
    intro j h e
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact (o.ne e rfl).elim
    · exact a
    · exact b e
    · exact c e
  refine ⟨?_,?_,?_⟩
  · by_contra h
    apply useT {y,w} _ (by simp) (fun e => (h e).elim) (by simp)
    have := card_insert_le y {w}; rw [card_singleton] at this; omega
  · by_contra h
    apply useT {y,z} _ (by simp) (by simp) (fun e => (h e).elim)
    have := card_insert_le y {z}; rw [card_singleton] at this; omega
  by_contra h
  apply useT {y,z,w} _ (by simp) (by simp) (by simp)
  have := card_insert_le y {z,w}
  have := card_insert_le z {w}; rw [card_singleton] at this; omega

theorem noEnds (o : Asym A) (sub : U ⊆ S) (hp : 0 < p) (hs : s ≤ 1)
    (deg : ∀ i ∈ U, p+s+(a+d)+3 ≤ (S.filter (flip A i)).card)
    (miss : ¬QuadRealized A S p 0 0 s a 0 0 d) :
    RestrictedColor A U (Tint A S U (p+s)) := by
  have no : ¬LocalQuad A S U p 0 0 s := fun h => miss
    (h.complete o sub (fun i u => by have := deg i u; omega))
  rcases (by omega : s = 0 ∨ s = 1) with rfl|rfl
  · exact sharedList (.inl (localPure o no)) o sub hp (.inl (localPure o no))
  apply sharedList (.inr (by omega)) o sub (by omega)
  right
  intro x u y v z i w l t k xy yz zw wt xw xt yt
  exact localLast o no (mem_filter.mp u).1 v i l k xy yz zw wt xw xt yt (mem_filter.mp u).2.1


theorem crossEnds (o : Asym A) (sub : U ⊆ S) (sub' : W ⊆ S) (dis : Disjoint U W)
    (hs : s ≤ 1) (ha : a ≤ 1)
    (out : ∀ i ∈ W, p+s+(a+d)+3 ≤ (S.filter (A i)).card)
    (inn : ∀ i ∈ U, p+s+(a+d)+3 ≤ (S.filter (flip A i)).card)
    (v : y ∈ W) (i : z ∈ U) (sy : Secure (flip A) S W y) (sz : Secure A S U z)
    (yz : A y z) : QuadRealized A S p 0 0 s a 0 0 d := by
  obtain ⟨x,u,t,j,xy,tx⟩ := sy.2
  obtain ⟨w,l,r,k,zw,wr⟩ := sz.2
  change A x y at xy
  change A t x at tx
  have diff {b c : V} (h : b ∈ W) (g : c ∈ U) : b ≠ c :=
    fun e => disjoint_left.mp dis g (e ▸ h)
  let D : Finset V := {x,y,z,w}
  have t' : t ∈ S.filter (flip A x) \ D := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub' j,tx⟩,?_⟩
    simp [D,o.ne tx,show t ≠ y from fun e => o _ _ xy (e ▸ tx),diff j i,diff j l]
  have r' : r ∈ S.filter (A w) \ D := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub k,wr⟩,?_⟩
    simp [D,(diff u k).symm,(diff v k).symm,show r ≠ z from fun e => o _ _ zw (e ▸ wr),
      (o.ne wr).symm]
  have room {b : V} {R : V → V → Prop} {n : ℕ} (o' : Asym R) (e : b ∈ D)
      (g : n+3 ≤ (S.filter (R b)).card) : n ≤ (S.filter (R b) \ D).card := by
    apply quadRoom (T := D.erase b)
    · rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    exact fun j k e => mem_erase.mpr ⟨(o'.ne e).symm,k⟩
  have dx := room o (by simp [D] : x ∈ D) (out x u)
  have dw := room (R := flip A) (fun i j => o j i) (by simp [D] : w ∈ D) (inn w l)
  obtain ⟨I,hI,cI⟩ := exists_subset_card_eq (show a ≤ ({t} : Finset V).card by simpa using ha)
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq (show s ≤ ({r} : Finset V).card by simpa using hs)
  have dis' : Disjoint T I := Disjoint.mono hT hI (by simp [(diff j k).symm])
  have c := card_union_of_disjoint dis'
  obtain ⟨P,hP,cP,lP⟩ := selectBlock (S.filter (A x) \ D) (T ∪ I) p (by omega)
  obtain ⟨L,hL,cL,lL⟩ := selectBlock (S.filter (flip A w) \ D) (T ∪ I ∪ P) d (by omega)
  refine ⟨x,sub' u,y,sub' v,z,sub i,w,sub l,xy,yz,zw,diff u l,P,∅,∅,T,I,∅,∅,L,
    hP,empty_subset _,empty_subset _,hT.trans (singleton_subset_iff.mpr r'),
    hI.trans (singleton_subset_iff.mpr t'),empty_subset _,empty_subset _,hL,
    cP,rfl,rfl,cT,cI,rfl,rfl,cL,?_⟩
  simp only [union_empty,Nat.add_zero]
  rw [union_assoc P T I,union_comm P (T ∪ I)]
  omega

theorem endSpine (o : Asym A) (p s a d : ℕ) (hp : 0 < p) (hd : 0 < d)
    (hs : s ≤ 1) (ha : a ≤ 1) (high : ¬Paint A S (2*(p+s+(a+d))+5)) :
    QuadRealized A S p 0 0 s a 0 0 d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+s+(a+d)+2)
  let W := D \ U
  have us : U ⊆ S := (filter_subset _ _).trans sub
  have ws : W ⊆ S := sdiff_subset.trans sub
  have inn (x) (i : x ∈ U) : p+s+(a+d)+3 ≤ (S.filter (flip A x)).card := by
    obtain ⟨u,t⟩ := mem_filter.mp i
    have j := deg x u
    unfold bothDeg at j
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have out (x) (i : x ∈ W) : p+s+(a+d)+3 ≤ (S.filter (A x)).card := by
    obtain ⟨u,t⟩ := mem_sdiff.mp i
    have j : ¬(D.filter (A x)).card ≤ p+s+(a+d)+2 := fun l => t (mem_filter.mpr ⟨u,l⟩)
    have := card_le_card (filter_subset_filter (A x) sub)
    omega
  by_contra miss
  have rev : Asym (flip A) := fun x y => o y x
  obtain ⟨f,b,c⟩ := noEnds o us hp hs inn miss
  have no : ¬QuadRealized (flip A) S d 0 0 a s 0 0 p := fun r => miss r.rev
  obtain ⟨g,e,j⟩ := noEnds rev ws hd ha (fun x u => by
    change d+a+(s+p)+3 ≤ (S.filter (A x)).card
    have := out x u
    omega) no
  have bound (x) (i : x ∈ U) : f x ≤ 2*(p+s)+2 := by
    have k := b x i; unfold Tint at k; split at k <;> omega
  have bound' (x) (i : x ∈ W) : g x ≤ 2*(d+a)+2 := by
    have k := e x i; unfold Tint at k; split at k <;> omega
  let N := 2*(p+s+(a+d))+4
  have separate (y) (v : y ∈ W) (z) (i : z ∈ U) (adj : A y z ∨ A z y) :
      N - g y ≠ f z := by
    intro eq
    have := bound z i
    have := bound' y v
    unfold N at eq
    have sy : Secure (flip A) S W y := by
      by_contra t
      have r := e y v; rw [Tint,if_neg t] at r; omega
    have sz : Secure A S U z := by
      by_contra t
      have r := b z i; rw [Tint,if_neg t] at r; omega
    rcases adj with r|r
    · exact miss (crossEnds o us ws (disjoint_left.mpr (fun _ t l => (mem_sdiff.mp l).2 t)) hs ha out inn v i sy sz r)
    exact (mem_sdiff.mp v).2 (sz.1 y (ws v) r)
  apply h
  refine ⟨fun x => if x ∈ U then f x else N - g x,?_,?_⟩
  · intro x i
    dsimp only
    split
    next a => have := bound x a; omega
    unfold N; omega
  intro x i y l r
  dsimp only
  split_ifs with u v v
  · exact c x u y v r
  · exact (separate y (mem_sdiff.mpr ⟨l,v⟩) x u (.inr r)).symm
  · exact separate x (mem_sdiff.mpr ⟨i,u⟩) y v (.inl r)
  have xw : x ∈ W := mem_sdiff.mpr ⟨i,u⟩
  have yw : y ∈ W := mem_sdiff.mpr ⟨l,v⟩
  have := j y yw x xw r
  have := bound' x xw
  have := bound' y yw
  unfold N
  omega

theorem sourcePalette (o : Asym A) (sz : 0 < n)
    (miss : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, A y x → A z y →
      n < (U.filter (A y)).card → n < (U.filter (A z)).card →
      (U.filter (A x)).card ≤ n ∧ (n ≤ (U.filter (A x)).card → A x z))
    (stop : ∀ K ⊆ U, LeafCore A K K n n → False) :
    ∃ F : Finset V, (∀ x ∈ F, n < (U.filter (A x)).card) ∧ Paint A F 1 ∧
      Paint A (U \ F) (2*n) := by
  let B := U.filter (fun x => n < (U.filter (A x)).card)
  let F := B.filter (fun x => ∀ y ∈ B, ¬A y x)
  let H := B \ F
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro _ u _ v e
    exact ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim
  have pre (x) (m : x ∈ H) : ∃ y ∈ B, A y x := by
    obtain ⟨u,b⟩ := mem_sdiff.mp m
    by_contra! z
    exact b (mem_filter.mpr ⟨u,z⟩)
  have hb : H ⊆ B := sdiff_subset
  have sub : B ⊆ U := filter_subset _ _
  have ind (x) (m : x ∈ H) (y) (v : y ∈ H) (e : A x y) : False := by
    obtain ⟨z,w,g⟩ := pre x m
    exact (mem_filter.mp (hb v)).2.not_ge (miss y (sub (hb v)) x (sub (hb m)) z (sub w) e g
      (mem_filter.mp (hb m)).2 (mem_filter.mp w).2).1
  refine ⟨F,fun x u => (mem_filter.mp (mem_filter.mp u).1).2,first,?_⟩
  by_contra failed
  let C := (U \ F) \ H
  have small : C ⊆ U := sdiff_subset.trans sdiff_subset
  have away (x) (m : x ∈ C) (v : x ∈ B) : False :=
    (mem_sdiff.mp m).2 (mem_sdiff.mpr ⟨v,(mem_sdiff.mp (mem_sdiff.mp m).1).2⟩)
  have cap (x) (m : x ∈ C) : (U.filter (A x)).card ≤ n :=
    le_of_not_gt fun h => away x m (mem_filter.mpr ⟨small m,h⟩)
  have loss (x) (m : x ∈ C) (y) (v : y ∈ H) (e : A x y ∨ A y x) :
      (C.filter (A x)).card < n := by
    by_contra! h
    have eq := eq_of_subset_of_card_le (filter_subset_filter (A x) small) ((cap x m).trans h)
    have no (z) (w : z ∈ B) (g : A x z) : False := by
      have t : z ∈ U.filter (A x) := mem_filter.mpr ⟨sub w,g⟩
      rw [← eq] at t
      exact away z (mem_filter.mp t).1 w
    rcases e with e|e
    · exact no y (hb v) e
    obtain ⟨z,w,g⟩ := pre y v
    apply no z w
    apply (miss x (small m) y (sub (hb v)) z (sub w) e g (mem_filter.mp (hb v)).2
      (mem_filter.mp w).2).2
    rwa [← eq]
  obtain ⟨_,K,hK,core⟩ := layerPalette o sz le_rfl ind
    (fun x m => (card_le_card (filter_subset_filter _ small)).trans (cap x m)) loss failed
  exact stop K (hK.trans small) core


theorem centerPalette (o : Asym A) (m₀ : 0 < q+r) (miss : ¬OutQuad A U 0 q r 0) :
    RestrictedColor A U (fun x => if q+r+1 < (U.filter (A x)).card then 2*(q+r)+3 else 2*(q+r)+2) := by
  have no : ¬OutChain A U (r+1) q 0 := by
    rintro ⟨z,t,y,v,x,u,xy,yz,R,Q,P,k,j,i,hr,hq,hp,size⟩
    have h : AllRealized A U (r+1) q 0 0 0 0 :=
      ⟨z,t,y,v,x,u,xy,yz,R,Q,P,∅,∅,∅,k,j,i,empty_subset _,empty_subset _,empty_subset _,
        hr,hq,hp,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
    exact miss h.takeLast.out
  have stop (K) (inc : K ⊆ U) (c : LeafCore A K K (q+r+1) (q+r+1)) : False := by
    obtain ⟨x,u,y,v,z,w,e,f,h⟩ := c.backward o (by omega) (by omega)
    have l := (c.regular u).1
    have t := (c.regular v).1
    have back : ¬A x z := h.elim (by omega) (fun i => i.2)
    have xc : q+r+1 ≤ (K.filter (A x) \ {z,x,y}).card := threeRoom o e l.ge (fun _ => back)
    have yc : q ≤ (K.filter (A y) \ {z,x,y}).card := by
      rw [show ({z,x,y} : Finset V) = {x,y,z} by ext; simp; tauto]
      exact threeRoom o f (by omega) (by omega)
    apply no
    apply OutChain.mono _ inc
    exact ⟨x,u,y,v,z,w,f,e,Blocks.greedy (by omega) (by omega) (by omega)⟩
  obtain ⟨F,lim,⟨f,b,h⟩,g,c,j⟩ := sourcePalette o (by omega : 0 < q+r+1)
    (sparseOutRule o (by omega : r+1+q+0 = q+r+1) (by omega) no) stop
  refine ⟨fun x => if x ∈ F then 2*(q+r)+2 else g x,?_,?_⟩
  · intro x u
    dsimp only
    split
    next i => rw [if_pos (lim x i)]; omega
    next i =>
      have := c x (mem_sdiff.mpr ⟨u,i⟩)
      split <;> omega
  intro x u y v xy
  dsimp only
  split_ifs with i l l
  · have := h x i y l xy; have := b x i; have := b y l; omega
  · have := c y (mem_sdiff.mpr ⟨v,l⟩); omega
  · have := c x (mem_sdiff.mpr ⟨u,i⟩); omega
  exact j x (mem_sdiff.mpr ⟨u,i⟩) y (mem_sdiff.mpr ⟨v,l⟩) xy

theorem crossCenter (o : Asym A) (sub : U ⊆ S) (sub' : W ⊆ S) (dis : Disjoint U W)
    (out : ∀ i ∈ W, p+1+(b+c)+3 ≤ (S.filter (A i)).card)
    (inn : ∀ i ∈ U, p+1+(b+c)+3 ≤ (S.filter (flip A i)).card)
    (v : y ∈ W) (i : z ∈ U) (sy : c+b+1 < (W.filter (flip A y)).card)
    (sz : Secure A S U z) (yz : A y z) : QuadRealized A S p 0 0 1 0 b c 0 := by
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < (W.filter (flip A y)).card by omega)
  obtain ⟨u,xy⟩ := mem_filter.mp j
  obtain ⟨w,l,r,k,zw,wr⟩ := sz.2
  change A x y at xy
  have diff {b c : V} (h : b ∈ W) (g : c ∈ U) : b ≠ c :=
    fun e => disjoint_left.mp dis g (e ▸ h)
  let D : Finset V := {x,y,z,w}
  have r' : r ∈ S.filter (A w) \ D := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub k,wr⟩,?_⟩
    simp [D,(diff u k).symm,(diff v k).symm,show r ≠ z from fun e => o _ _ zw (e ▸ wr),
      (o.ne wr).symm]
  have room {b : V} {R : V → V → Prop} {n : ℕ} (o' : Asym R) (e : b ∈ D)
      (g : n+3 ≤ (S.filter (R b)).card) : n ≤ (S.filter (R b) \ D).card := by
    apply quadRoom (T := D.erase b)
    · rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    exact fun j k e => mem_erase.mpr ⟨(o'.ne e).symm,k⟩
  have dx := room o (by simp [D] : x ∈ D) (out x u)
  have dz := room (R := flip A) (fun i j => o j i) (by simp [D] : z ∈ D) (inn z i)
  obtain ⟨J,hJ,cJ⟩ := exists_subset_card_eq (show b ≤ ((W.filter (flip A y)).erase x).card by
    rw [card_erase_of_mem j]; omega)
  have hJ' : J ⊆ S.filter (flip A y) \ D := by
    intro t a
    obtain ⟨ne,e⟩ := mem_erase.mp (hJ a)
    obtain ⟨m,g⟩ := mem_filter.mp e
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub' m,g⟩,by
      simp [D,ne,o.ne (show A t y from g),diff m i,diff m l]⟩
  have no : r ∉ J := fun e => diff (mem_filter.mp (mem_erase.mp (hJ e)).2).1 k rfl
  have e : (({r} : Finset V) ∪ J).card = b+1 := by simp [no,cJ]
  obtain ⟨P,hP,cP,lP⟩ := selectBlock (S.filter (A x) \ D) ({r} ∪ J) p (by omega)
  obtain ⟨L,hL,cL,lL⟩ := selectBlock (S.filter (flip A z) \ D) ({r} ∪ J ∪ P) c (by omega)
  refine ⟨x,sub' u,y,sub' v,z,sub i,w,sub l,xy,yz,zw,diff u l,P,∅,∅,{r},∅,J,L,∅,
    hP,empty_subset _,empty_subset _,singleton_subset_iff.mpr r',
    empty_subset _,hJ',hL,empty_subset _,cP,rfl,rfl,card_singleton _,rfl,cJ,cL,rfl,?_⟩
  simp only [union_empty,Nat.add_zero]
  rw [union_assoc P {r} J,union_comm P ({r} ∪ J)]
  omega

theorem centerSpine (o : Asym A) (p b c : ℕ) (hp : 0 < p) (pos : 0 < b+c)
    (high : ¬Paint A S (2*(p+1+(b+c))+5)) :
    QuadRealized A S p 0 0 1 0 b c 0 := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+1+(b+c)+2)
  let W := D \ U
  have us : U ⊆ S := (filter_subset _ _).trans sub
  have ws : W ⊆ S := sdiff_subset.trans sub
  have inn (x) (i : x ∈ U) : p+1+(b+c)+3 ≤ (S.filter (flip A x)).card := by
    obtain ⟨u,t⟩ := mem_filter.mp i
    have j := deg x u
    unfold bothDeg at j
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have out (x) (i : x ∈ W) : p+1+(b+c)+3 ≤ (S.filter (A x)).card := by
    obtain ⟨u,t⟩ := mem_sdiff.mp i
    have j : ¬(D.filter (A x)).card ≤ p+1+(b+c)+2 := fun l => t (mem_filter.mpr ⟨u,l⟩)
    have := card_le_card (filter_subset_filter (A x) sub)
    omega
  by_contra miss
  have rev : Asym (flip A) := fun x y => o y x
  have no : ¬LocalQuad A S U p 0 0 1 := fun g => miss
    (g.complete o us (fun i u => by have := inn i u; omega))
  have rule : LastLock A S U (p+1) := by
    intro x u y v z i w l t k xy yz zw wt xw xt yt
    exact localLast o no (mem_filter.mp u).1 v i l k xy yz zw wt xw xt yt (mem_filter.mp u).2.1
  obtain ⟨f,bnd,col⟩ := sharedList (.inr (by omega)) o us (by omega) (.inr rule)
  have no' : ¬OutQuad (flip A) W 0 c b 0 := fun g => miss
    (OutQuad.complete (a := 1) (b := 0) (c := 0) (d := p) rev ws g
      (fun i u => by have := out i u; change _ ≤ (S.filter (A i)).card; omega)).rev
  obtain ⟨g,e,j⟩ := centerPalette rev (by omega : 0 < c+b) no'
  have bound (x) (i : x ∈ U) : f x ≤ 2*(p+1)+2 := by
    have k := bnd x i; unfold Tint at k; split at k <;> omega
  have bound' (x) (i : x ∈ W) : g x ≤ 2*(c+b)+2 := by
    have k := e x i; dsimp only at k; split at k <;> omega
  let N := 2*(p+1+(b+c))+4
  have separate (y) (v : y ∈ W) (z) (i : z ∈ U) (adj : A y z ∨ A z y) :
      N - g y ≠ f z := by
    intro eq
    have := bound z i
    have := bound' y v
    unfold N at eq
    have sy : c+b+1 < (W.filter (flip A y)).card := by
      by_contra t
      have r := e y v; dsimp only at r; rw [if_neg t] at r; omega
    have sz : Secure A S U z := by
      by_contra t
      have r := bnd z i; rw [Tint,if_neg t] at r; omega
    rcases adj with r|r
    · exact miss (crossCenter o us ws (disjoint_left.mpr (fun _ t l => (mem_sdiff.mp l).2 t)) out inn v i sy sz r)
    exact (mem_sdiff.mp v).2 (sz.1 y (ws v) r)
  apply h
  refine ⟨fun x => if x ∈ U then f x else N - g x,?_,?_⟩
  · intro x i
    dsimp only
    split
    next a => have := bound x a; omega
    unfold N; omega
  intro x i y l r
  dsimp only
  split_ifs with u v v
  · exact col x u y v r
  · exact (separate y (mem_sdiff.mpr ⟨l,v⟩) x u (.inr r)).symm
  · exact separate x (mem_sdiff.mpr ⟨i,u⟩) y v (.inl r)
  have xw : x ∈ W := mem_sdiff.mpr ⟨i,u⟩
  have yw : y ∈ W := mem_sdiff.mpr ⟨l,v⟩
  have := j y yw x xw r
  have := bound' x xw
  have := bound' y yw
  unfold N
  omega


def CheapFour (p q r s : ℕ) : Prop :=
  QuadStrong p q r s ∨ (0 < p ∧ 0 < q+r ∧ s = 0)

theorem fourBudget (o : Asym A) (no : ¬OutQuad A U p q r s) :
    Paint A U (2*(p+q+r+s)+3) := by
  by_cases t : QuadStrong p q r s
  · exact (quadStrongPaint o t no).mono Subset.rfl (by omega)
  unfold QuadStrong at t
  by_cases u : s = 0
  · subst s; exact quadEndPaint (p := p) (q := q) (r := r) o no
  have : q = 0 := by omega
  subst q
  have : r = 0 := by omega
  subst r
  have : s = 1 := by omega
  subst s
  exact edgePaint o (by omega) no

theorem cheapBudget (o : Asym A) (l : CheapFour p q r s) (no : ¬OutQuad A U p q r s) :
    Paint A U (2*(p+q+r+s)+2) := by
  rcases l with h|⟨u,v,rfl⟩
  · exact quadStrongPaint o h no
  exact quadMixedPaint (p := p) (q := q) (r := r) o u v no

/-- Burr's bound for every directed spine on four positions.
The order is p+q+r+s+a+b+c+d+4, the color threshold twice the order minus two. -/
theorem directedFour (o : Asym A) (p q r s a b c d : ℕ)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    QuadRealized A S p q r s a b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  by_cases ok : QuadKnown p q r s a b c d
  · exact quadSpine o p q r s a b c d ok high
  by_cases left : CheapFour p q r s
  · exact quadLayer o (fun _ => cheapBudget o left) (fun _ => fourBudget rev) (by omega) high
  by_cases right : CheapFour d c b a
  · exact quadLayer o (fun _ => fourBudget o) (fun _ => cheapBudget rev right) (by omega) high
  have nz : 0 < p+q+r+s ∧ 0 < a+b+c+d ∧ 0 < p+a ∧ 0 < s+d := by
    unfold QuadKnown at ok
    omega
  unfold CheapFour QuadStrong at left right
  by_cases hp : p = 0
  · subst p
    have : s = 0 := by omega
    subst s
    have : a = 1 := by omega
    subst a
    have : b = 0 := by omega
    subst b
    have : c = 0 := by omega
    subst c
    exact (centerSpine rev d r q (by omega) (by omega) (S := S)
      (fun e => high (e.rev.mono Subset.rfl (by omega)))).rev
  by_cases hd : d = 0
  · subst d
    have : a = 0 := by omega
    subst a
    have : s = 1 := by omega
    subst s
    have : q = 0 := by omega
    subst q
    have : r = 0 := by omega
    subst r
    exact centerSpine o p b c (by omega) (by omega) (fun e => high (e.mono Subset.rfl (by omega)))
  have : q = 0 := by omega
  subst q
  have : r = 0 := by omega
  subst r
  have : b = 0 := by omega
  subst b
  have : c = 0 := by omega
  subst c
  exact endSpine o p s a d (by omega) (by omega) (by omega) (by omega) high

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

/-- The four vertices are in path order. The first four requests are
outgoing and the remaining four incoming. -/
def BendRealized (A : V → V → Prop) (S : Finset V) (p q r s a b c d : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, A x y ∧ A y z ∧ A w z ∧ x ≠ w ∧ y ≠ w ∧
    ∃ P Q R T I J K L : Finset V,
      P ⊆ S.filter (A x) \ {x,y,z,w} ∧ Q ⊆ S.filter (A y) \ {x,y,z,w} ∧
      R ⊆ S.filter (A z) \ {x,y,z,w} ∧ T ⊆ S.filter (A w) \ {x,y,z,w} ∧
      I ⊆ S.filter (flip A x) \ {x,y,z,w} ∧ J ⊆ S.filter (flip A y) \ {x,y,z,w} ∧
      K ⊆ S.filter (flip A z) \ {x,y,z,w} ∧ L ⊆ S.filter (flip A w) \ {x,y,z,w} ∧
      P.card = p ∧ Q.card = q ∧ R.card = r ∧ T.card = s ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ L.card = d ∧
      (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K ∪ L).card = p+q+r+s+(a+b+c+d)

abbrev turn (A : V → V → Prop) (rev : Bool) := if rev then flip A else A

def BendOut (A : V → V → Prop) (U : Finset V) (rev : Bool) (p q r s : ℕ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U, turn A rev x y ∧ turn A rev y z ∧ turn A rev w z ∧ x ≠ w ∧ y ≠ w ∧
    QuadBlocks (U.filter (A x) \ {x,y,z,w}) (U.filter (A y) \ {x,y,z,w})
      (U.filter (A z) \ {x,y,z,w}) (U.filter (A w) \ {x,y,z,w}) p q r s

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {B : Finset V}

theorem bendClasses (o : Asym A)
    (miss : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B,
      A x y → A y z → A w z → x ≠ w → y ≠ w → False) :
    ∃ f : V → ℕ, (∀ x ∈ B, f x < 3) ∧
      (∀ x ∈ B, ∀ y ∈ B, A x y → f x ≠ f y) ∧
      (∀ y ∈ B, 1 ≤ f y → ∃ x ∈ B, A x y) ∧
      (∀ z ∈ B, 2 ≤ f z → ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z) := by
  induction B using Finset.strongInduction with
  | H B ih =>
  by_cases live : ∀ x ∈ B, ∃ y ∈ B, A x y
  · let R := B.filter fun y => ∃ x ∈ B, A x y
    have sub : R ⊆ B := filter_subset _ _
    have unique (z) (t : z ∈ R) : (R.filter (flip A z)).card ≤ 1 := by
      apply card_le_one.mpr
      intro y j w k
      obtain ⟨v,yz⟩ := mem_filter.mp j
      obtain ⟨l,wz⟩ := mem_filter.mp k
      obtain ⟨_,x,u,xy⟩ := mem_filter.mp v
      obtain ⟨_,a,b,aw⟩ := mem_filter.mp l
      by_contra ne
      have xw : x = w := Classical.byContradiction fun e => miss x u y (sub v) z (sub t) w (sub l) xy yz wz e ne
      have ay : a = y := Classical.byContradiction fun e => miss a b w (sub l) z (sub t) y (sub v) aw wz yz e (Ne.symm ne)
      subst x a
      exact o _ _ xy aw
    have bound (z) (t : z ∈ R) : (R.filter (flip A z)).card ≤ (R.filter (A z)).card := by
      obtain ⟨y,v,e⟩ := live z (sub t)
      exact (unique z t).trans (card_pos.mpr ⟨y,mem_filter.mpr
        ⟨mem_filter.mpr ⟨v,z,sub t,e⟩,e⟩⟩)
    have eq := (sum_eq_sum_iff_of_le bound).mp (reverseCount A R R).symm
    have predR (z) (t : z ∈ R) : ∃ y ∈ R, A y z := by
      obtain ⟨y,v,e⟩ := live z (sub t)
      have pos : 0 < (R.filter (flip A z)).card := by
        rw [eq z t]
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨v,z,sub t,e⟩,e⟩⟩
      obtain ⟨i,l⟩ := card_pos.mp pos
      exact ⟨i,(mem_filter.mp l).1,(mem_filter.mp l).2⟩
    have all : B ⊆ R := by
      intro w l
      obtain ⟨z,t,wz⟩ := live w l
      obtain ⟨y,v,yz⟩ := predR z (mem_filter.mpr ⟨t,w,l,wz⟩)
      obtain ⟨x,u,xy⟩ := predR y v
      by_contra b
      exact miss x (sub u) y (sub v) z t w l xy yz wz
        (fun e => b (e ▸ u)) (fun e => b (e ▸ v))
    have rev : Asym (flip A) := fun i j => o j i
    have col : Paint A B 3 := (boundedOutPaint rev unique).rev.mono all le_rfl
    obtain ⟨f,a,b⟩ := col
    refine ⟨f,a,b,fun y v _ => (mem_filter.mp (all v)).2,?_⟩
    intro z t _
    obtain ⟨y,v,yz⟩ := predR z (all t)
    obtain ⟨x,u,xy⟩ := predR y v
    exact ⟨x,sub u,y,sub v,xy,yz⟩
  push Not at live
  obtain ⟨z,t,sink⟩ := live
  let D := B.erase z
  have sub : D ⊆ B := erase_subset _ _
  obtain ⟨f,b,h,i,j⟩ := ih D (erase_ssubset t)
    (fun x u y v z r a l => miss x (sub u) y (sub v) z (sub r) a (sub l))
  have choice : ∃ k : ℕ, k < 3 ∧ (∀ y ∈ D, A y z → f y ≠ k) ∧
      (1 ≤ k → ∃ y ∈ B, A y z) ∧ (2 ≤ k → ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z) := by
    by_cases two : ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z
    · obtain ⟨x,u,y,v,xy,yz⟩ := two
      obtain ⟨k,s,l⟩ := exists_mem_notMem_of_card_lt_card
        (show ({f x,f y} : Finset ℕ).card < (range 3).card by
          have := card_insert_le (f x) {f y}; rw [card_singleton] at this; rw [card_range]; omega)
      refine ⟨k,mem_range.mp s,?_,fun _ => ⟨y,v,yz⟩,fun _ => ⟨x,u,y,v,xy,yz⟩⟩
      intro w r wz
      by_cases e : x = w
      · subst w; intro a; exact l (by simp [a])
      by_cases g : y = w
      · subst w; intro a; exact l (by simp [a])
      exact (miss x u y v z t w (sub r) xy yz wz e g).elim
    by_cases one : ∃ y ∈ B, A y z
    · refine ⟨1,by decide,?_,fun _ => one,by omega⟩
      intro w r wz e
      obtain ⟨x,u,xy⟩ := i w r e.ge
      exact two ⟨x,sub u,w,sub r,xy,wz⟩
    exact ⟨0,by decide,fun y v e => (one ⟨y,sub v,e⟩).elim,by omega,by omega⟩
  obtain ⟨k,lim,avoid,one,two⟩ := choice
  refine ⟨Function.update f z k,?_,?_,?_,?_⟩
  · intro y v
    by_cases d : y = z
    · subst y; rwa [Function.update_self]
    rw [Function.update_of_ne d]
    exact b y (mem_erase.mpr ⟨d,v⟩)
  · intro x u y v e
    have d : x ≠ z := fun a => sink y v (a ▸ e)
    have l : x ∈ D := mem_erase.mpr ⟨d,u⟩
    rw [Function.update_of_ne d]
    by_cases a : y = z
    · subst y; rw [Function.update_self]; exact avoid _ l e
    rw [Function.update_of_ne a]
    exact h _ l _ (mem_erase.mpr ⟨a,v⟩) e
  · intro y v e
    by_cases a : y = z
    · subst y; rw [Function.update_self] at e; exact one e
    rw [Function.update_of_ne a] at e
    obtain ⟨w,l,r⟩ := i y (mem_erase.mpr ⟨a,v⟩) e
    exact ⟨w,sub l,r⟩
  intro y v e
  by_cases a : y = z
  · subst y; rw [Function.update_self] at e; exact two e
  rw [Function.update_of_ne a] at e
  obtain ⟨x,u,w,l,r,g⟩ := j y (mem_erase.mpr ⟨a,v⟩) e
  exact ⟨x,sub u,w,sub l,r,g⟩
end ChainStar



namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C K F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

/-- Greedy order for x,y,z,w with z last and the shorter endpoint first. -/
theorem QuadBlocks.bend (hx : p ≤ X.card) (hw : s ≤ W.card)
    (pair : p+s ≤ X.card ∨ p+s ≤ W.card) (hy : p+s+q ≤ Y.card)
    (hz : p+q+r+s ≤ Z.card) : QuadBlocks X Y Z W p q r s := by
  rcases pair with i|i
  · have l : QuadBlocks W X Y Z s p q r :=
      QuadBlocks.choose hw (by omega) (by omega) (by omega)
    obtain ⟨T,P,Q,R,f,g,h,k,u,v,t,j,e⟩ := l
    refine ⟨P,Q,R,T,g,h,k,f,v,t,j,u,?_⟩
    rw [show P ∪ Q ∪ R ∪ T = T ∪ P ∪ Q ∪ R by ac_rfl,e]
    omega
  have l : QuadBlocks X W Y Z p s q r := QuadBlocks.choose hx i hy (by omega)
  obtain ⟨P,T,Q,R,f,g,h,k,u,v,t,j,e⟩ := l
  refine ⟨P,Q,R,T,f,h,k,g,u,t,j,v,?_⟩
  rw [show P ∪ Q ∪ R ∪ T = P ∪ T ∪ Q ∪ R by ac_rfl,e]
  omega

/-- Three potential losses, with only two if at least one specified
arc is missing. -/
theorem endSpace (o : Asym A) (d : m+1 ≤ (U.filter (A x)).card) :
    m ≤ (U.filter (A x) \ {x,y,z,w}).card+2 ∧
    ((U.filter (A x)).card > m+1 ∨ ¬A x y ∨ ¬A x z ∨ ¬A x w →
      m ≤ (U.filter (A x) \ {x,y,z,w}).card+1) := by
  let D := U.filter (A x)
  let T : Finset V := {x,y,z,w}
  have card : (D ∩ T).card ≤ 3 := by
    have h : D ∩ T ⊆ ({y,z,w} : Finset V) := by
      intro a i
      obtain ⟨j,k⟩ := mem_inter.mp i
      exact (mem_insert.mp k).resolve_left (o.ne (mem_filter.mp j).2).symm
    have := card_le_card h
    have := card_insert_le y {z,w}
    have := card_insert_le z {w}
    rw [card_singleton] at this
    omega
  have size := card_sdiff_add_card_inter D T
  change m+1 ≤ D.card at d
  change m ≤ (D \ T).card+2 ∧ (D.card > m+1 ∨ ¬A x y ∨ ¬A x z ∨ ¬A x w →
      m ≤ (D \ T).card+1)
  refine ⟨by omega,?_⟩
  have alt (a b : V) (sub : D ∩ T ⊆ ({a,b} : Finset V)) : m ≤ (D \ T).card+1 := by
    have := card_le_card sub
    have := card_insert_le a {b}
    rw [card_singleton] at this
    omega
  rintro (h|h|h|h)
  · omega
  · apply alt z w
    intro a i
    obtain ⟨j,k⟩ := mem_inter.mp i
    have l := (mem_filter.mp j).2
    exact (mem_insert.mp ((mem_insert.mp k).resolve_left (o.ne l).symm)).resolve_left
      (fun e => h (e ▸ l))
  · apply alt y w
    intro a i
    obtain ⟨j,k⟩ := mem_inter.mp i
    have l := (mem_filter.mp j).2
    have t := (mem_insert.mp k).resolve_left (o.ne l).symm
    rcases mem_insert.mp t with e|e
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr ((mem_insert.mp e).resolve_left (fun u => h (u ▸ l))))
  apply alt y z
  intro a i
  obtain ⟨j,k⟩ := mem_inter.mp i
  have l := (mem_filter.mp j).2
  have t := (mem_insert.mp k).resolve_left (o.ne l).symm
  simp only [mem_insert,mem_singleton] at t ⊢
  rcases t with e|e|e
  · exact .inl e
  · exact .inr e
  exact (h (e ▸ l)).elim

theorem bendSelect (o : Asym A) (sum : p+q+r+s = m) (hr : 0 < r)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (xw : x ≠ w) (yw : y ≠ w)
    (dx : m+1 ≤ (U.filter (A x)).card) (dy : m+1 ≤ (U.filter (A y)).card)
    (dz : m ≤ (U.filter (A z) \ {x,y,z,w}).card)
    (dw : m+1 ≤ (U.filter (A w)).card ∨ m ≤ (U.filter (A w) \ {x,y,z,w}).card+1)
    (px : p = 0 ∨ p+2 ≤ m ∨ (U.filter (A x)).card > m+1 ∨ ¬A x z ∨ ¬A x w)
    (sw : s = 0 ∨ s+2 ≤ m ∨ (U.filter (A w)).card > m+1 ∨ ¬A w x ∨ ¬A w y ∨
      m ≤ (U.filter (A w) \ {x,y,z,w}).card+1) : BendOut A U false p q r s := by
  have xcap := endSpace (y := y) (z := z) (w := w) o dx
  have ycap := (endSpace (y := x) (z := z) (w := w) o dy).2 (.inr (.inl (o _ _ xy)))
  rw [insert_comm y x] at ycap
  have wcap (d : m+1 ≤ (U.filter (A w)).card) := endSpace (y := x) (z := y) (w := z) o d
  rw [show ({w,x,y,z} : Finset V) = {x,y,z,w} by rw [insert_comm w x,insert_comm w y,show ({w,z} : Finset V) = {z,w} by rw [pair_comm]]] at wcap
  refine ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,wz,xw,yw,QuadBlocks.bend ?_ ?_ ?_ (by omega) (by omega)⟩
  · clear sw dw
    have := xcap.1
    rcases px with a|a|a
    · omega
    · omega
    have := xcap.2 (a.imp_right (fun e => .inr e))
    omega
  · clear px
    rcases dw with d|d
    · have := (wcap d).1
      rcases sw with a|a|a|a|a|a
      · omega
      · omega
      · have := (wcap d).2 (.inl a); omega
      · have := (wcap d).2 (.inr (.inl a)); omega
      · have := (wcap d).2 (.inr (.inr (.inl a))); omega
      omega
    omega
  rcases dw with d|d
  · by_cases i : A x w
    · have := (wcap d).2 (.inr (.inl (o _ _ i)))
      exact .inr (by omega)
    have := xcap.2 (.inr (.inr (.inr i)))
    exact .inl (by omega)
  exact .inr (by omega)

theorem bendSink (o : Asym A) (yz : A y z) (wz : A w z)
    (dz : m+1 ≤ (U.filter (A z)).card) : m ≤ (U.filter (A z) \ {x,y,z,w}).card := by
  apply quadRoom (T := {x}) (by rwa [card_singleton])
  intro a i e
  simp only [mem_insert,mem_singleton] at i ⊢
  rcases i with g|rfl|rfl|rfl
  · exact g
  · exact (o _ _ yz e).elim
  · exact (o.ne e rfl).elim
  exact (o _ _ wz e).elim


theorem bendCore (o : Asym A) (pos : 0 < m) (sub : B ⊆ U)
    (low : ∀ x ∈ U \ B, (U.filter (A x)).card ≤ m)
    (no : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B,
      A x y → A y z → A w z → x ≠ w → y ≠ w → False)
    (unique : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ U \ B, ∀ w ∈ B,
      m ≤ ((U \ B).filter (A z)).card → A x y → A y z → A w z → x ≠ w → y ≠ w → False)
    (bad : ¬Paint A U (2*m+2)) :
    ∃ K ⊆ U \ B, K.Nonempty ∧ ∀ z ∈ K,
      (K.filter (A z)).card = m ∧ (K.filter (flip A z)).card = m ∧
      ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
  obtain ⟨f,lim,good,one,_⟩ := bendClasses o no
  obtain ⟨K,s,live,list⟩ := fixedCore o (fun i h => (lim i h).trans_le
    (show 3 ≤ 2*m+2 by omega)) good bad
  have ku : K ⊆ U := s.trans sdiff_subset
  have cap (z) (hz : z ∈ K) : (K.filter (A z)).card ≤ m :=
    (card_le_card (filter_subset_filter _ ku)).trans (low _ (s hz))
  have deg (z) (hz : z ∈ K) : 2*m ≤ bothDeg A K z + 1 := by
    have := list z hz (range 3) (fun i h _ => mem_range.mpr (lim i h))
    rw [card_range] at this
    omega
  have hit (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card)
      (w) (hw : w ∈ B) (e : A z w ∨ A w z) : A w z := by
    apply e.resolve_left
    intro zw
    have same := eq_of_subset_of_card_le (filter_subset_filter (A z) ku)
      ((low _ (s hz)).trans full)
    have j : w ∈ U.filter (A z) := mem_filter.mpr ⟨sub hw,zw⟩
    rw [← same] at j
    exact (mem_sdiff.mp (s (mem_filter.mp j).1)).2 hw
  have cert (z) (hz : z ∈ K) (full : m ≤ (K.filter (A z)).card)
      (small : bothDeg A K z ≤ 2*m) : ∃ x ∈ B, ∃ y ∈ B, A x y ∧ A y z := by
    by_contra none
    have h := list z hz {0} (by
      intro w hw e
      have wz := hit z hz full w hw e
      apply mem_singleton.mpr
      by_contra ne
      obtain ⟨x,u,xw⟩ := one w hw (by omega)
      exact none ⟨x,u,w,hw,xw,wz⟩)
    rw [card_singleton] at h
    omega
  have le (z) (hz : z ∈ K) : 2*(K.filter (A z)).card ≤ bothDeg A K z := by
    have := cap z hz
    have := deg z hz
    by_contra! b
    have full : m ≤ (K.filter (A z)).card := by omega
    obtain ⟨x,hx,y,hy,xy,yz⟩ := cert z hz full (by omega)
    have h := list z hz {f x,f y} (by
      intro w hw e
      by_cases i : x = w
      · subst w; simp
      by_cases j : y = w
      · subst w; simp
      exact (unique x hx y hy z (s hz) w hw (full.trans (card_le_card
        (filter_subset_filter _ s))) xy yz (hit z hz full w hw e) i j).elim)
    have := card_insert_le (f x) {f y}
    rw [card_singleton] at this
    omega
  refine ⟨K,s,live,?_⟩
  intro z hz
  have eq : 2*(K.filter (A z)).card = bothDeg A K z := by
    apply (sum_eq_sum_iff_of_le le).mp _ z hz
    rw [← mul_sum,bothMass]
    rfl
  have := cap z hz
  have := deg z hz
  refine ⟨by omega,?_,cert z hz (by omega) (by omega)⟩
  have out : (K.filter (A z)).card = m := by omega
  unfold bothDeg at eq
  omega

theorem bendFull (o : Asym A) (ku : K ⊆ U) (hx : x ∉ K) (hy : y ∉ K)
    (wz : A w z) (full : m ≤ (K.filter (A z)).card) :
    m ≤ (U.filter (A z) \ {x,y,z,w}).card := by
  apply full.trans
  apply card_le_card
  intro i j
  obtain ⟨k,l⟩ := mem_filter.mp j
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ku k,l⟩,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl|rfl|rfl)
  · exact hx k
  · exact hy k
  · exact o.ne l rfl
  exact o _ _ wz l

theorem bendWing (o : Asym A) (ku : K ⊆ U) (hx : x ∉ K) (hy : y ∉ K)
    (full : m ≤ (K.filter (A w)).card) : m ≤ (U.filter (A w) \ {x,y,z,w}).card+1 := by
  have h : m-1 ≤ (K.filter (A w) \ {x,y,z,w}).card := by
    have d : K.filter (A w) ∩ {x,y,z,w} ⊆ ({z} : Finset V) := by
      intro i j
      obtain ⟨k,l⟩ := mem_inter.mp j
      obtain ⟨a,b⟩ := mem_filter.mp k
      simp only [mem_insert,mem_singleton] at l ⊢
      rcases l with rfl|rfl|e|rfl
      · exact (hx a).elim
      · exact (hy a).elim
      · exact e
      exact (o.ne b rfl).elim
    have := card_le_card d
    rw [card_singleton] at this
    have := card_sdiff_add_card_inter (K.filter (A w)) {x,y,z,w}
    omega
  have sub : K.filter (A w) \ {x,y,z,w} ⊆ U.filter (A w) \ {x,y,z,w} := by
    intro i j
    obtain ⟨k,l⟩ := mem_sdiff.mp j
    exact mem_sdiff.mpr ⟨filter_subset_filter _ ku k,l⟩
  have := card_le_card sub
  omega


theorem bendStrong (o : Asym A) (hr : 0 < r) (hp : p = 0 ∨ p+2 ≤ p+q+r+s)
    (hs : s = 0 ∨ s+2 ≤ p+q+r+s) (miss : ¬BendOut A U false p q r s) :
    Paint A U (2*(p+q+r+s)+2) := by
  let m := p+q+r+s
  have sum : p+q+r+s = m := rfl
  let B := U.filter fun i => m+1 ≤ (U.filter (A i)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (i) (h : i ∈ B) : m+1 ≤ (U.filter (A i)).card := (mem_filter.mp h).2
  have low (i) (h : i ∈ U \ B) : (U.filter (A i)).card ≤ m := by
    obtain ⟨v,l⟩ := mem_sdiff.mp h
    by_contra! h
    exact l (mem_filter.mpr ⟨v,h⟩)
  have px : p = 0 ∨ p+2 ≤ m := hp
  have sw : s = 0 ∨ s+2 ≤ m := hs
  have no (x) (hx : x ∈ B) (y) (hy : y ∈ B) (z) (hz : z ∈ B) (w) (hw : w ∈ B)
      (xy : A x y) (yz : A y z) (wz : A w z) (xw : x ≠ w) (yw : y ≠ w) : False :=
    miss (bendSelect o sum hr (sub hx) (sub hy) (sub hz) (sub hw) xy yz wz xw yw
      (big _ hx) (big _ hy) (bendSink o yz wz (big _ hz)) (.inl (big _ hw))
      (px.imp_right Or.inl) (sw.imp_right Or.inl))
  have diff {i} (h : i ∈ B) : i ∉ U \ B := fun v => (mem_sdiff.mp v).2 h
  have unique (x) (hx : x ∈ B) (y) (hy : y ∈ B) (z) (hz : z ∈ U \ B) (w) (hw : w ∈ B)
      (full : m ≤ ((U \ B).filter (A z)).card) (xy : A x y) (yz : A y z)
      (wz : A w z) (xw : x ≠ w) (yw : y ≠ w) : False :=
    miss (bendSelect o sum hr (sub hx) (sub hy) (mem_sdiff.mp hz).1 (sub hw) xy yz wz xw yw
      (big _ hx) (big _ hy) (bendFull o sdiff_subset (diff hx) (diff hy) wz full)
      (.inl (big _ hw)) (px.imp_right Or.inl) (sw.imp_right Or.inl))
  by_contra bad
  have pos : 0 < m := by omega
  obtain ⟨K,ku,⟨z,l⟩,reg⟩ := bendCore o pos sub low no unique bad
  obtain ⟨full,inc,x,hx,y,hy,xy,yz⟩ := reg z l
  obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (flip A z)).card by omega)
  obtain ⟨hw,wz⟩ := mem_filter.mp j
  have off {i} (h : i ∈ B) : i ∉ K := fun v => diff h (ku v)
  have ne {i} (h : i ∈ B) : i ≠ w := fun e => off h (e.symm ▸ hw)
  have ksub : K ⊆ U := ku.trans sdiff_subset
  exact miss (bendSelect o sum hr (sub hx) (sub hy) (ksub l) (ksub hw) xy yz wz
    (ne hx) (ne hy) (big _ hx) (big _ hy) (bendFull o ksub (off hx) (off hy) wz full.ge)
    (.inr (bendWing o ksub (off hx) (off hy) (reg _ hw).1.ge))
    (px.imp_right Or.inl) (sw.imp_right Or.inl))

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C K F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

/-- For a single outgoing leaf at z, failure with a large wing that
misses y forces the wing and z to both reach x. -/
theorem wingLock (o : Asym A) (hs : 0 < s) (miss : ¬BendOut A U false 0 0 1 s)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (xw : x ≠ w) (yw : y ≠ w)
    (big : s+2 ≤ (U.filter (A w)).card) (dw : ¬A w y ∨ ¬A w x)
    (full : s+1 ≤ (U.filter (A z)).card) : A z x ∧ (U.filter (A z)).card = s+1 ∧ (¬A w y → A w x) := by
  let D : Finset V := {x,y,z,w}
  let Z := U.filter (A z) \ D
  let W := U.filter (A w) \ D
  have excl (l : Blocks Z W (∅ : Finset V) 1 s 0) : False := by
    obtain ⟨P,Q,R,i,j,_,a,b,c,d⟩ := l
    rw [card_eq_zero.mp c,union_empty] at d
    exact miss ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,wz,xw,yw,∅,∅,P,Q,empty_subset _,empty_subset _,
      i,j,rfl,rfl,a,b,by simpa only [empty_union,Nat.zero_add,Nat.add_zero] using d⟩
  have zcap (n : ℕ) (h : n+1 ≤ (U.filter (A z)).card ∨
      n ≤ (U.filter (A z)).card ∧ ¬A z x) : n ≤ Z.card := by
    rcases h with i|⟨i,k⟩
    · exact bendSink o yz wz i
    apply quadRoom (T := ∅) (by simpa using i)
    intro j e f
    simp only [D,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl
    · exact (k f).elim
    · exact (o _ _ yz f).elim
    · exact (o.ne f rfl).elim
    exact (o _ _ wz f).elim
  have wcap : s ≤ W.card := by
    have h := (endSpace (y := x) (z := y) (w := z) (m := s+1) o big).2
      (dw.elim (fun a => .inr (.inr (.inl a))) (fun a => .inr (.inl a)))
    rw [insert_comm w x,insert_comm w y,show ({w,z} : Finset V) = {z,w} by rw [pair_comm]] at h
    unfold W D
    omega
  constructor
  · by_contra a
    have := zcap (s+1) (.inr ⟨full,a⟩)
    exact excl (Blocks.greedy (by omega) (by omega) (by simp))
  constructor
  · by_contra a
    have := zcap (s+1) (.inl (by omega))
    exact excl (Blocks.greedy (by omega) (by omega) (by simp))
  intro wy
  by_contra a
  have ww : s+1 ≤ W.card := by
    apply quadRoom (T := {z}) (by rw [card_singleton]; omega)
    intro j e f
    simp only [D,mem_insert,mem_singleton] at e ⊢
    rcases e with rfl|rfl|i|rfl
    · exact (a f).elim
    · exact (wy f).elim
    · exact i
    exact (o.ne f rfl).elim
  have zz := zcap 1 (.inl (by omega))
  have h : Blocks W Z (∅ : Finset V) s 1 0 := Blocks.greedy (by omega) (by omega) (by simp)
  exact excl h.rotate.swapXZ.rotate.rotate

/-- A collision of two nonsources above a target of outdegree at least
s+1 identifies a common successor of the wing and the target. -/
theorem wingCollision (o : Asym A) (hs : 0 < s) (miss : ¬BendOut A U false 0 0 1 s)
    (sub : B ⊆ U) (big : ∀ i ∈ B, s+2 ≤ (U.filter (A i)).card)
    (hy : y ∈ B) (hz : z ∈ U) (hw : w ∈ B)
    (py : ∃ x ∈ B, A x y) (pw : ∃ x ∈ B, A x w)
    (yz : A y z) (wz : A w z) (yw : y ≠ w)
    (full : s+1 ≤ (U.filter (A z)).card) :
    (U.filter (A z)).card = s+1 ∧ ∃ x ∈ B, A z x ∧ (A w x ∨ A y x) := by
  by_cases i : A w y
  · obtain ⟨x,hx,xw⟩ := pw
    have a : x ≠ y := fun e => o _ _ i (e ▸ xw)
    obtain ⟨zx,d,yx⟩ := wingLock o hs miss (sub hx) (sub hw) hz (sub hy) xw wz yz a yw.symm
      (big _ hy) (.inl (o _ _ i)) full
    exact ⟨d,x,hx,zx,.inr (yx (o _ _ i))⟩
  obtain ⟨x,hx,xy⟩ := py
  have a : x ≠ w := fun e => i (e ▸ xy)
  obtain ⟨zx,d,wx⟩ := wingLock o hs miss (sub hx) (sub hy) hz (sub hw) xy yz wz a yw
    (big _ hw) (.inl i) full
  exact ⟨d,x,hx,zx,.inl (wx i)⟩


theorem wingBlock (o : Asym A) (hs : 0 < s) (miss : ¬BendOut A U false 0 0 1 s)
    (sub : B ⊆ U) (big : ∀ i ∈ B, s+2 ≤ (U.filter (A i)).card)
    {v : V} (hv : v ∈ B) (hz : z ∈ U) (hw : w ∈ B)
    (src : ∀ i ∈ B, ¬A i v) (pw : ∃ b ∈ B, A b w)
    (vz : A v z) (wz : A w z) (wx : A w x) (vne : v ≠ w)
    (ext : ∀ i ∈ B, A z i → i = x)
    (full : s+1 ≤ (U.filter (A z)).card)
    (hy : y ∈ B) (yz : A y z) (yw : y ≠ w) (vy : v ≠ y) :
    False := by
  have vw : ¬A v w := by
    intro e
    have t := (wingLock o hs miss (sub hv) (sub hw) hz (sub hy) e wz yz vy yw.symm
      (big _ hy) (.inr (src _ hy)) full).1
    exact o _ _ vz t
  obtain ⟨b,hb,bw⟩ := pw
  have bv : b ≠ v := fun e => vw (e ▸ bw)
  have deny : A v w := by
    by_contra e
    have t := (wingLock o hs miss (sub hb) (sub hw) hz (sub hv) bw wz vz bv vne.symm
      (big _ hv) (.inl e) full).1
    have eq := ext b hb t
    exact o _ _ wx (eq ▸ bw)
  exact vw deny


theorem wingBig (o : Asym A) (hs : 0 < s) (miss : ¬BendOut A U false 0 0 1 s)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (xw : x ≠ w) (yw : y ≠ w)
    (big : s+2 ≤ (U.filter (A w)).card)
    (full : s ≤ (U.filter (A z) \ {x,y,z,w}).card)
    (wx : ¬A w x) : A w y := by
  by_contra wy
  let D : Finset V := {x,y,z,w}
  have ww : s+1 ≤ (U.filter (A w) \ D).card := by
    apply quadRoom (T := {z}) (by rw [card_singleton]; omega)
    intro j e g
    simp only [D,mem_insert,mem_singleton] at e ⊢
    rcases e with rfl|rfl|i|rfl
    · exact (wx g).elim
    · exact (wy g).elim
    · exact i
    exact (o.ne g rfl).elim
  obtain ⟨R,i,a⟩ := exists_subset_card_eq (show 1 ≤ (U.filter (A z) \ D).card from Nat.le_trans hs full)
  obtain ⟨T,j,b,c⟩ := selectBlock (U.filter (A w) \ D) R s (by omega)
  exact miss ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,wz,xw,yw,∅,∅,R,T,empty_subset _,empty_subset _,
    i,j,rfl,rfl,a,b,by rw [empty_union,empty_union,c,a]⟩

/-- When a low vertex has only one exit outside K, two incoming high
nonsources force that exit and rule out all contact with high sources. -/
theorem wingLists (o : Asym A) (hs : 0 < s) (miss : ¬BendOut A U false 0 0 1 s)
    (sub : B ⊆ U) (big : ∀ i ∈ B, s+2 ≤ (U.filter (A i)).card)
    (ku : K ⊆ U \ B) (hz : z ∈ K) (small : (U.filter (A z)).card ≤ s+1)
    (enough : s ≤ (K.filter (A z)).card)
    {f : V → ℕ} (lim : ∀ i ∈ B, f i < 4)
    (pred : ∀ i ∈ B, 1 ≤ f i ↔ ∃ j ∈ B, A j i)
    (uniq : ∀ t ∈ B, ∀ a ∈ B, ∀ b ∈ B, 1 ≤ f a → 1 ≤ f b → A a t → A b t → a = b)
    (list : ∀ T : Finset ℕ, (∀ i ∈ B, A z i ∨ A i z → f i ∈ T) →
      2*(s+1)+2 ≤ bothDeg A K z + T.card) :
    2*(K.filter (A z)).card ≤ bothDeg A K z ∧
      (bothDeg A K z = 2*(K.filter (A z)).card →
        (K.filter (A z)).card = s+1 ∧ ∃ y ∈ B, 1 ≤ f y ∧ A y z) := by
  have ksub : K ⊆ U := ku.trans sdiff_subset
  let D := U.filter (A z) \ K.filter (A z)
  have sz : D.card = (U.filter (A z)).card - (K.filter (A z)).card :=
    card_sdiff_of_subset (filter_subset_filter _ ksub)
  have exitB (i) (h : i ∈ B) (e : A z i) : i ∈ D := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨sub h,e⟩,fun t => (mem_sdiff.mp (ku (mem_filter.mp t).1)).2 h⟩
  have cap := (card_le_card (filter_subset_filter (A z) ksub)).trans small

  have pair (y) (hy : y ∈ B) (cy : 1 ≤ f y) (yz : A y z)
      (w) (hw : w ∈ B) (cw : 1 ≤ f w) (wz : A w z) (yw : y ≠ w)
      (full : s+1 ≤ (U.filter (A z)).card) :
      ∃ x ∈ B, A z x ∧ (A w x ∨ A y x) :=
    (wingCollision o hs miss sub big hy (ksub hz) hw ((pred y hy).mp cy)
      ((pred w hw).mp cw) yz wz yw full).2
  have few (d : bothDeg A K z ≤ 2*(K.filter (A z)).card) :
      (K.filter (A z)).card = s+1 ∧ ∃ y ∈ B, 1 ≤ f y ∧ A y z := by
    have card := card_image_le (s := D) (f := f)
    obtain ⟨y,hy,cy,yz⟩ : ∃ y ∈ B, 1 ≤ f y ∧ A y z := by
      by_contra none
      have a := list (insert 0 (D.image f)) (by
        intro i hi e
        rcases e with e|e
        · exact mem_insert.mpr (.inr (mem_image.mpr ⟨i,exitB i hi e,rfl⟩))
        exact mem_insert.mpr (.inl (by by_contra g; exact none ⟨i,hi,by omega,e⟩)))
      have := card_insert_le 0 (D.image f)
      omega
    refine ⟨?_,y,hy,cy,yz⟩
    by_contra notFull
    have dz : (K.filter (A z)).card = s := by omega
    obtain ⟨v,hv,cv,vz⟩ : ∃ v ∈ B, f v = 0 ∧ (A z v ∨ A v z) := by
      by_contra none
      have a := list {1,2,3} (by
        intro i hi e
        have ne : f i ≠ 0 := fun g => none ⟨i,hi,g,e⟩
        have := lim _ hi
        simp only [mem_insert,mem_singleton]
        omega)
      have := card_insert_le 1 {2,3}
      have := card_insert_le (2 : ℕ) {3}
      rw [card_singleton] at this
      omega
    have src (i) (hi : i ∈ B) : ¬A i v := by
      intro e
      have := (pred v hv).mpr ⟨i,hi,e⟩
      omega
    obtain ⟨w,hw,cw,wz,yw⟩ : ∃ w ∈ B, 1 ≤ f w ∧ A w z ∧ y ≠ w := by
      by_contra none
      have a := list (insert 0 (insert (f y) (D.image f))) (by
        intro i hi e
        rcases e with e|e
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_image.mpr ⟨i,exitB i hi e,rfl⟩))))
        by_cases ci : f i = 0
        · simp [ci]
        have g : y = i := Classical.byContradiction fun g => none ⟨i,hi,by omega,e,g⟩
        simp [g])
      have := card_insert_le 0 (insert (f y) (D.image f))
      have := card_insert_le (f y) (D.image f)
      omega
    have vy : v ≠ y := fun e => (by omega : f v ≠ f y) (congrArg f e)
    have vw : v ≠ w := fun e => (by omega : f v ≠ f w) (congrArg f e)
    by_cases full : s+1 ≤ (U.filter (A z)).card
    · obtain ⟨x,hx,zx,wx⟩ := pair y hy cy yz w hw cw wz yw full
      have ext (i) (hi : i ∈ B) (zi : A z i) : i = x :=
        card_le_one.mp (show D.card ≤ 1 by omega) i (exitB i hi zi) x (exitB x hx zx)
      have e : A v z := vz.resolve_left (by
        intro g
        have a := ext _ hv g
        subst x
        exact wx.elim (src _ hw) (src _ hy))
      rcases wx with i|i
      · exact wingBlock o hs miss sub big hv (ksub hz) hw src ((pred _ hw).mp cw)
          e wz i vw ext full hy yz yw vy
      exact wingBlock o hs miss sub big hv (ksub hz) hy src ((pred _ hy).mp cy)
        e yz i vy ext full hw wz yw.symm vw
    have inward (i) (hi : i ∈ B) (e : A z i ∨ A i z) : A i z :=
      e.resolve_left (fun g => (by omega : D.card = 0).not_gt (card_pos.mpr ⟨i,exitB i hi g⟩))
    have off {i} (hi : i ∈ B) : i ∉ K := fun t => (mem_sdiff.mp (ku t)).2 hi
    have via {a b c} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
        (ab : A a b) (bz : A b z) (cz : A c z) (ac : a ≠ c) (bc : b ≠ c)
        (ca : ¬A c a) : A c b :=
      wingBig o hs miss (sub ha) (sub hb) (ksub hz) (sub hc) ab bz cz ac bc
        (big _ hc) (bendFull o ksub (off ha) (off hb) cz enough) ca
    obtain ⟨j,hj,cj,jz,jy,jw⟩ : ∃ j ∈ B, 1 ≤ f j ∧ A j z ∧ j ≠ y ∧ j ≠ w := by
      by_contra none
      have a := list {0,f y,f w} (by
        intro i hi e
        have g := inward i hi e
        by_cases ci : f i = 0
        · simp [ci]
        by_cases iy : i = y
        · simp [iy]
        by_cases iw : i = w
        · simp [iw]
        exact (none ⟨i,hi,by omega,g,iy,iw⟩).elim)
      have := card_insert_le 0 {f y,f w}
      have := card_insert_le (f y) {f w}
      rw [card_singleton] at this
      omega
    have vj : v ≠ j := fun e => (by omega : f v ≠ f j) (congrArg f e)
    have avoid {a b c} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
        (az : A a z) (bz : A b z) (cz : A c z)
        (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
        (vb : v ≠ b) (vc : v ≠ c) (cb : 1 ≤ f b) (cc : 1 ≤ f c) : ¬A v a := by
      intro va
      exact bc (uniq a ha b hb c hc cb cc (via hv ha hb va az bz vb ab (src _ hb))
        (via hv ha hc va az cz vc ac (src _ hc)))
    have av := avoid hy hw hj yz wz jz yw jy.symm jw.symm vw vj cw cj
    obtain ⟨x,hx,xy⟩ := (pred _ hy).mp cy
    have xv : x ≠ v := fun e => av (e ▸ xy)
    have vx : A v x := by
      by_contra h
      exact av (via hx hy hv xy yz (inward _ hv vz) xv vy.symm h)
    have cx := (pred _ hx).mpr ⟨v,hv,vx⟩
    have xw : x ≠ w := fun e => avoid hw hy hj wz yz jz yw.symm jw.symm jy.symm vy vj cy cj (e ▸ vx)
    have xj : x ≠ j := fun e => avoid hj hy hw jz yz wz jy jw yw vy vw cy cw (e ▸ vx)
    have get {a} (ha : a ∈ B) (ca : 1 ≤ f a) (az : A a z) (xa : x ≠ a) (ya : y ≠ a) :
        A a x := by
      by_contra ne
      exact xa (uniq y hy x hx a ha cx ca xy (via hx hy ha xy yz az xa ya ne))
    exact jw (uniq x hx j hj w hw cj cw (get hj cj jz xj jy.symm) (get hw cw wz xw yw))
  have le : 2*(K.filter (A z)).card ≤ bothDeg A K z := by
    by_contra! d
    obtain ⟨out,y,hy,cy,yz⟩ := few d.le
    have h := list {0,f y} (by
      intro w hw e
      have wz := e.resolve_left (fun g => (by omega : D.card = 0).not_gt
        (card_pos.mpr ⟨w,exitB w hw g⟩))
      by_cases cw : f w = 0
      · simp [cw]
      by_cases yw : y = w
      · simp [yw]
      obtain ⟨x,hx,zx,_⟩ := pair _ hy cy yz _ hw (by omega) wz yw
        (out.ge.trans (card_le_card (filter_subset_filter _ ksub)))
      have := card_pos.mpr ⟨x,exitB x hx zx⟩
      omega)
    have := card_insert_le 0 {f y}
    rw [card_singleton] at this
    omega
  exact ⟨le,fun e => few e.le⟩


theorem wingPaint (o : Asym A) (hs : 0 < s) (miss : ¬BendOut A U false 0 0 1 s) :
    Paint A U (2*(s+1)+2) := by
  let B := U.filter fun i => s+2 ≤ (U.filter (A i)).card
  let R := B.filter fun i => ∃ j ∈ B, A j i
  have sub : B ⊆ U := filter_subset _ _
  have rb : R ⊆ B := filter_subset _ _
  have big (i) (h : i ∈ B) : s+2 ≤ (U.filter (A i)).card := (mem_filter.mp h).2
  have low (i) (h : i ∈ U \ B) : (U.filter (A i)).card ≤ s+1 := by
    obtain ⟨v,l⟩ := mem_sdiff.mp h
    by_contra! e
    exact l (mem_filter.mpr ⟨v,e⟩)
  have only (z) (hz : z ∈ B) (y) (hy : y ∈ R) (w) (hw : w ∈ R)
      (yz : A y z) (wz : A w z) : y = w := by
    by_contra yw
    have := big z hz
    have e := (wingCollision o hs miss sub big (rb hy) (sub hz) (rb hw)
      (mem_filter.mp hy).2 (mem_filter.mp hw).2 yz wz yw (by omega)).1
    omega
  have cap (z) (hz : z ∈ R) : (R.filter (flip A z)).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun y a w b => only z (rb hz) y (mem_filter.mp a).1 w (mem_filter.mp b).1
      (mem_filter.mp a).2 (mem_filter.mp b).2
  have rev : Asym (flip A) := fun i j => o j i
  obtain ⟨g,limit,prop⟩ := (boundedOutPaint rev cap).rev
  let f (i : V) := if i ∈ R then g i + 1 else 0
  have lim (i) (_ : i ∈ B) : f i < 4 := by
    unfold f
    split
    next e => have := limit _ e; omega
    omega
  have pred (i) (h : i ∈ B) : 1 ≤ f i ↔ ∃ j ∈ B, A j i := by
    unfold f
    split
    next e => exact ⟨fun _ => (mem_filter.mp e).2,fun _ => by omega⟩
    next e => exact ⟨by omega,fun j => (e (mem_filter.mpr ⟨h,j⟩)).elim⟩
  have uniq (t) (ht : t ∈ B) (a) (ha : a ∈ B) (b) (hb : b ∈ B)
      (ca : 1 ≤ f a) (cb : 1 ≤ f b) := only t ht a
    (mem_filter.mpr ⟨ha,(pred a ha).mp ca⟩) b (mem_filter.mpr ⟨hb,(pred b hb).mp cb⟩)
  have good (x) (hx : x ∈ B) (y) (hy : y ∈ B) (e : A x y) : f x ≠ f y := by
    have r : y ∈ R := mem_filter.mpr ⟨hy,x,hx,e⟩
    unfold f
    rw [if_pos r]
    split
    next h => have := prop _ h _ r e; omega
    omega
  by_contra bad
  obtain ⟨K,ku,⟨z,hz⟩,list⟩ := fixedCore o (fun i h => (lim i h).trans_le
    (show 4 ≤ 2*(s+1)+2 by omega)) good bad
  have ksub : K ⊆ U := ku.trans sdiff_subset
  have deg (i) (hi : i ∈ K) : 2*s ≤ bothDeg A K i := by
    have h := list i hi (range 4) (fun a v _ => mem_range.mpr (lim _ v))
    rw [card_range] at h
    omega
  have rule (i) (hi : i ∈ K) (size : s ≤ (K.filter (A i)).card) :=
    wingLists o hs miss sub big ku hi (low _ (ku hi)) size lim pred uniq (list i hi)
  have le (i) (hi : i ∈ K) : 2*(K.filter (A i)).card ≤ bothDeg A K i := by
    by_cases sz : s ≤ (K.filter (A i)).card
    · exact (rule i hi sz).1
    have := deg i hi
    omega
  have eq (i) (hi : i ∈ K) : 2*(K.filter (A i)).card = bothDeg A K i := by
    apply (sum_eq_sum_iff_of_le le).mp _ i hi
    rw [← mul_sum,bothMass]
    rfl
  have reg (i) (hi : i ∈ K) :=
    (rule i hi (by have := eq i hi; have := deg i hi; omega)).2 (eq i hi).symm
  obtain ⟨full,y,hy,v,yz⟩ := reg z hz
  obtain ⟨x,hx,xy⟩ := (pred _ hy).mp v
  have e := eq z hz
  unfold bothDeg at e
  obtain ⟨w,j⟩ := card_pos.mp (show 0 < (K.filter (flip A z)).card by omega)
  obtain ⟨hw,wz⟩ := mem_filter.mp j
  have off {i} (h : i ∈ B) : i ∉ K := fun v => (mem_sdiff.mp (ku v)).2 h
  have ne {i} (h : i ∈ B) : i ≠ w := fun i => off h (i.symm ▸ hw)
  exact miss (bendSelect o (by omega : 0+0+1+s = s+1) (by decide)
    (sub hx) (sub hy) (ksub hz) (ksub hw) xy yz wz (ne hx) (ne hy)
    (big _ hx) (big _ hy) (bendFull o ksub (off hx) (off hy) wz full.ge)
    (.inr (bendWing o ksub (off hx) (off hy) (reg _ hw).1.ge))
    (.inl rfl) (.inr (.inr (.inr (.inr (.inr
      (bendWing o ksub (off hx) (off hy) (reg _ hw).1.ge)))))))

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U B K X Y Z W : Finset V}
  {p q r s m : ℕ} {x y z w : V}

theorem backLists (sum : p+q+r+s = m) (hx : m ≤ X.card+1) (hy : m ≤ Y.card+1)
    (hz : r ≤ Z.card) (hw : m ≤ W.card+1)
    (last : (0 < s ∧ m ≤ W.card) ∨ (0 < p ∧ m ≤ X.card)) :
    QuadBlocks X Y Z W p q r s := by
  rcases last with ⟨hs,b⟩|⟨hp,b⟩
  · obtain ⟨R,k,g⟩ := exists_subset_card_eq hz
    obtain ⟨P,i,l,c⟩ := selectBlock X R p (by omega)
    obtain ⟨Q,j,h,e⟩ := selectBlock Y (R ∪ P) q (by omega)
    obtain ⟨T,t,d,f⟩ := selectBlock W (R ∪ P ∪ Q) s (by omega)
    refine ⟨P,Q,R,T,i,j,k,t,l,h,g,d,?_⟩
    rw [union_comm (P ∪ Q) R,← union_assoc]
    omega
  obtain ⟨R,k,g⟩ := exists_subset_card_eq hz
  obtain ⟨T,t,d,f⟩ := selectBlock W R s (by omega)
  obtain ⟨Q,j,h,e⟩ := selectBlock Y (R ∪ T) q (by omega)
  obtain ⟨P,i,l,c⟩ := selectBlock X (R ∪ T ∪ Q) p (by omega)
  refine ⟨P,Q,R,T,i,j,k,t,l,h,g,d,?_⟩
  rw [union_assoc (P ∪ Q),union_comm (P ∪ Q),union_comm P Q,← union_assoc]
  omega

theorem backRoom (o : Asym A) (sum : p+q+r+s = m) (hp : 0 < p) (hs : 0 < s)
    (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (yx : A y x) (zy : A z y) (zw : A z w) (xw : x ≠ w) (yw : y ≠ w)
    (dx : m+1 ≤ (U.filter (A x)).card) (dy : m+1 ≤ (U.filter (A y)).card)
    (dz : r+3 ≤ (U.filter (A z)).card)
    (dw : m+1 ≤ (U.filter (A w)).card ∨ m ≤ (U.filter (A w) \ {x,y,z,w}).card) :
    BendOut A U true p q r s := by
  have pair (a b : V) : ({a,b} : Finset V).card ≤ 2 := by
    have := card_insert_le a {b}; rw [card_singleton] at this; omega
  refine ⟨x,u,y,v,z,i,w,l,yx,zy,zw,xw,yw,backLists sum ?_ ?_ ?_ ?_ ?_⟩
  · have h := quadRoom (A := A) (x := x) (U := U) (D := {x,y,z,w}) (n := m-1)
      (T := {z,w}) (by have := pair z w; omega) (by
        intro t j a
        simp only [mem_insert,mem_singleton] at j ⊢
        rcases j with rfl|rfl|rfl|rfl
        · exact (o.ne a rfl).elim
        · exact (o _ _ yx a).elim
        · exact .inl rfl
        exact .inr rfl)
    omega
  · have h := quadRoom (A := A) (x := y) (U := U) (D := {x,y,z,w}) (n := m-1)
      (T := {x,w}) (by have := pair x w; omega) (by
        intro t j a
        simp only [mem_insert,mem_singleton] at j ⊢
        rcases j with rfl|rfl|rfl|rfl
        · exact .inl rfl
        · exact (o.ne a rfl).elim
        · exact (o _ _ zy a).elim
        exact .inr rfl)
    omega
  · apply quadRoom (T := {x,y,w})
    · have := card_insert_le x {y,w}; have := pair y w; omega
    intro t j a
    simp only [mem_insert,mem_singleton] at j ⊢
    rcases j with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact (o.ne a rfl).elim
    exact .inr (.inr rfl)
  · rcases dw with d|d
    · have h := quadRoom (A := A) (x := w) (U := U) (D := {x,y,z,w}) (n := m-1)
        (T := {x,y}) (by have := pair x y; omega) (by
          intro t j a
          simp only [mem_insert,mem_singleton] at j ⊢
          rcases j with rfl|rfl|rfl|rfl
          · exact .inl rfl
          · exact .inr rfl
          · exact (o _ _ zw a).elim
          exact (o.ne a rfl).elim)
      omega
    omega
  rcases dw with d|d
  · by_cases h : A w x
    · right
      refine ⟨hp,quadRoom (T := {z}) (by rw [card_singleton]; omega) ?_⟩
      intro t j a
      simp only [mem_insert,mem_singleton] at j ⊢
      rcases j with rfl|rfl|rfl|rfl
      · exact (o.ne a rfl).elim
      · exact (o _ _ yx a).elim
      · rfl
      exact (o _ _ h a).elim
    exact .inl ⟨hs,lastQuadRoom o zw d (.inl h)⟩
  exact .inl ⟨hs,d⟩

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d m n : ℕ}

theorem backPaint (o : Asym A) (hp : 0 < p) (hs : 0 < s)
    (miss : ¬BendOut A U true p q r s) : Paint A U (2*(p+q+r+s)+3) := by
  let m := p+q+r+s
  let B := U.filter fun x => m+1 ≤ (U.filter (A x)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (i : x ∈ B) : m+1 ≤ (U.filter (A x)).card := (mem_filter.mp i).2
  have none (x) (u : x ∈ B) (y) (v : y ∈ B) (z) (i : z ∈ B) (w) (l : w ∈ B)
      (yx : A y x) (zy : A z y) (zw : A z w) (xw : x ≠ w) (yw : y ≠ w) : False :=
    miss (backRoom o (m := m) rfl hp hs (sub u) (sub v) (sub i) (sub l) yx zy zw xw yw
      (big x u) (big y v) (by have := big z i; omega) (.inl (big w l)))
  have rev : Asym (flip A) := fun x y => o y x
  obtain ⟨f,lim,ok,_,two⟩ := bendClasses rev none
  by_contra bad
  obtain ⟨K,ku,⟨w,l⟩,list⟩ := fixedCore o
    (fun x i => (lim x i).trans_le (show 3 ≤ 2*m+3 by omega))
    (fun x u y v e => (ok y v x u e).symm) bad
  have su : K ⊆ U := ku.trans sdiff_subset
  have cap (x) (u : x ∈ K) : (U.filter (A x)).card ≤ m := by
    by_contra! g
    exact (mem_sdiff.mp (ku u)).2 (mem_filter.mpr ⟨su u,g⟩)
  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    have t := list x u (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at t
    have := (card_le_card (filter_subset_filter _ su)).trans (cap x u)
    omega
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,bothMass]; rfl) w l
  have full : (K.filter (A w)).card = m := by
    have t := list w l (range 3) (fun y v _ => mem_range.mpr (lim y v))
    rw [card_range] at t
    have := (card_le_card (filter_subset_filter _ su)).trans (cap w l)
    omega
  have same := eq_of_subset_of_card_le (filter_subset_filter (A w) su) ((cap w l).trans full.ge)
  have outside {x} (u : x ∈ B) : x ∉ K := fun e => (mem_sdiff.mp (ku e)).2 u
  have hit : ∃ z ∈ B, 2 ≤ f z ∧ A z w := by
    by_contra no
    have t := list w l (range 2) (by
      intro z i e
      apply mem_range.mpr
      by_contra! d
      rcases e with e|e
      · have j : z ∈ U.filter (A w) := mem_filter.mpr ⟨sub i,e⟩
        rw [← same] at j
        exact outside i (mem_filter.mp j).1
      exact no ⟨z,i,d,e⟩)
    rw [card_range] at t
    omega
  obtain ⟨z,i,d,zw⟩ := hit
  obtain ⟨x,u,y,v,yx,zy⟩ := two z i d
  apply miss
  exact backRoom o (m := m) rfl hp hs (sub u) (sub v) (sub i) (su l) yx zy zw
    (fun e => outside u (e.symm ▸ l)) (fun e => outside v (e.symm ▸ l)) (big x u) (big y v)
    (by have := big z i; omega)
    (.inr (outerRoom o su (outside u) (outside v) (.inr zw) full.ge))

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d m n : ℕ}

theorem backStrong (o : Asym A) (hp : 0 < p) (hs : 0 < s)
    (miss : ¬BendOut A U true p q r s) : Paint A U (2*(p+q+r+s)+2) := by
  let m := p+q+r+s
  let B := U.filter fun x => m+1 ≤ (U.filter (A x)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (i : x ∈ B) : m+1 ≤ (U.filter (A x)).card := (mem_filter.mp i).2
  have none (x) (u : x ∈ B) (y) (v : y ∈ B) (z) (i : z ∈ B) (w) (l : w ∈ B)
      (yx : A y x) (zy : A z y) (zw : A z w) (xw : x ≠ w) (yw : y ≠ w) : False :=
    miss (backRoom o (m := m) rfl hp hs (sub u) (sub v) (sub i) (sub l) yx zy zw xw yw
      (big x u) (big y v) (by have := big z i; omega) (.inl (big w l)))
  have rev : Asym (flip A) := fun x y => o y x
  obtain ⟨f,lim,ok,one,two⟩ := bendClasses rev none
  have low (w) (l : w ∈ U \ B) : (U.filter (A w)).card ≤ m := by
    by_contra! e
    exact (mem_sdiff.mp l).2 (mem_filter.mpr ⟨(mem_sdiff.mp l).1,e⟩)
  have safe (w) (l : w ∈ U \ B) (h : m ≤ ((U \ B).filter (A w)).card)
      (z) (i : z ∈ B) (g : 2 ≤ f z) (zw : A z w) : False := by
    obtain ⟨x,u,y,v,yx,zy⟩ := two z i g
    have a {t} (j : t ∈ B) : t ∉ U \ B := fun e => (mem_sdiff.mp e).2 j
    exact miss (backRoom o (m := m) rfl hp hs (sub u) (sub v) (sub i) (mem_sdiff.mp l).1
      yx zy zw (fun e => a u (e.symm ▸ l)) (fun e => a v (e.symm ▸ l))
      (big x u) (big y v) (by have := big z i; omega)
      (.inr (outerRoom o sdiff_subset (a u) (a v) (.inr zw) h)))
  by_contra bad
  obtain ⟨K,k,⟨y,v⟩,regular⟩ :=
    quadContact o (by omega : 0 < m) sub lim (fun x u y l e => (ok y l x u e).symm) low safe bad
  have ku : K ⊆ U := k.trans sdiff_subset
  have apart {t} (j : t ∈ B) : t ∉ K := fun e => (mem_sdiff.mp (k e)).2 j
  obtain ⟨e,z,i,g,zy⟩ := regular y v
  obtain ⟨w,l,zw⟩ := one z i g
  change A z w at zw
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < (K.filter (A y)).card by omega)
  obtain ⟨u,yx⟩ := mem_filter.mp j
  let D : Finset V := {x,y,z,w}
  have dx : m ≤ (U.filter (A x) \ D).card := by
    rw [← (regular x u).1]
    apply card_le_card
    intro b h
    obtain ⟨t,r⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ku t,r⟩,?_⟩
    simp [D,(o.ne r).symm,show b ≠ y from fun e => o _ _ yx (e ▸ r),
      show b ≠ z from fun e => apart i (e ▸ t),show b ≠ w from fun e => apart l (e ▸ t)]
  have dy : m ≤ (U.filter (A y) \ D).card+1 := by
    have inc : (K.filter (A y)).erase x ⊆ U.filter (A y) \ D := by
      intro b h
      obtain ⟨n,a⟩ := mem_erase.mp h
      obtain ⟨t,r⟩ := mem_filter.mp a
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ku t,r⟩,?_⟩
      simp [D,n,(o.ne r).symm,show b ≠ z from fun e => apart i (e ▸ t),
        show b ≠ w from fun e => apart l (e ▸ t)]
    have := card_le_card inc
    rw [card_erase_of_mem j] at this
    omega
  apply miss
  refine ⟨x,ku u,y,ku v,z,sub i,w,sub l,yx,zy,zw,
    fun h => apart l (h ▸ u),fun h => apart l (h ▸ v),
    backLists (m := m) rfl (by unfold D at dx; omega) dy ?_ ?_ (.inr ⟨hp,dx⟩)⟩
  · apply quadRoom (T := {x,y,w})
    · have := card_insert_le x {y,w}
      have := card_insert_le y {w}
      rw [card_singleton] at this
      have := big z i
      omega
    intro t a b
    simp only [mem_insert,mem_singleton] at a ⊢
    rcases a with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact (o.ne b rfl).elim
    exact .inr (.inr rfl)
  have h := quadRoom (A := A) (x := w) (U := U) (D := {x,y,z,w}) (n := m-1)
    (T := {x,y}) (by
      have := card_insert_le x {y}; rw [card_singleton] at this; have := big w l; omega) (by
      intro t a b
      simp only [mem_insert,mem_singleton] at a ⊢
      rcases a with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact (o _ _ zw b).elim
      exact (o.ne b rfl).elim)
  omega

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

theorem bendFront (o : Asym A) (sub : U ⊆ S) (h : BendOut A U false p q r s)
    (deg : ∀ i ∈ U, p+q+r+s+(a+b+c+d)+3 ≤ (S.filter (flip A i)).card) :
    BendRealized A S p q r s a b c d := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,yw,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  let D : Finset V := {x,y,z,w}
  have inc (a) : U.filter (A a) \ D ⊆ S.filter (A a) \ D := by
    intro b h
    obtain ⟨r,g⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub r,g⟩
  have room (b') (t' : b' ∈ U) (e : b' ∈ D) :
      p+q+r+s+(a+b+c+d) ≤ (S.filter (flip A b') \ D).card := by
    apply quadRoom (T := D.erase b')
    · have := deg b' t'
      rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    intro j l e
    exact mem_erase.mpr ⟨o.ne e,l⟩
  have dx := room x u (by simp [D])
  have dy := room y v (by simp [D])
  have dz := room z t (by simp [D])
  have dw := room w l (by simp [D])
  obtain ⟨I,hI,sI,dI⟩ := selectBlock (S.filter (flip A x) \ D) (P ∪ Q ∪ R ∪ T) a (by omega)
  obtain ⟨J,hJ,sJ,dJ⟩ := selectBlock (S.filter (flip A y) \ D) (P ∪ Q ∪ R ∪ T ∪ I) b (by omega)
  obtain ⟨K,hK,sK,dK⟩ := selectBlock (S.filter (flip A z) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J) c (by omega)
  obtain ⟨L,hL,sL,dL⟩ := selectBlock (S.filter (flip A w) \ D) (P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K) d
    (by omega)
  exact ⟨x,sub u,y,sub v,z,sub t,w,sub l,xy,yz,zw,ne,yw,P,Q,R,T,I,J,K,L,
    i.trans (inc x),j.trans (inc y),k.trans (inc z),hT.trans (inc w),hI,hJ,hK,hL,
    hp,hq,hr,hs,sI,sJ,sK,sL,by omega⟩

theorem bendBack (o : Asym A) (sub : U ⊆ S) (h : BendOut (flip A) U true a b c d)
    (deg : ∀ i ∈ U, p+q+r+s+(a+b+c+d)+3 ≤ (S.filter (A i)).card) :
    BendRealized A S p q r s a b c d := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,yw,I,J,K,L,i,j,k,hT,ha,hb,hc,hd,size⟩ := h
  let D : Finset V := {x,y,z,w}
  have inc (a) : U.filter (flip A a) \ D ⊆ S.filter (flip A a) \ D := by
    intro b h
    obtain ⟨r,g⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨filter_subset_filter _ sub r,g⟩
  have room (b') (t' : b' ∈ U) (e : b' ∈ D) :
      p+q+r+s+(a+b+c+d) ≤ (S.filter (A b') \ D).card := by
    apply quadRoom (T := D.erase b')
    · have := deg b' t'
      rw [card_erase_of_mem e]
      have bound : D.card ≤ 4 := by
        unfold D
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    intro j l e
    exact mem_erase.mpr ⟨(o.ne e).symm,l⟩
  have dx := room x u (by simp [D])
  have dy := room y v (by simp [D])
  have dz := room z t (by simp [D])
  have dw := room w l (by simp [D])
  obtain ⟨P,hP,sP,dP⟩ := selectBlock (S.filter (A x) \ D) (I ∪ J ∪ K ∪ L) p (by omega)
  obtain ⟨Q,hQ,sQ,dQ⟩ := selectBlock (S.filter (A y) \ D) (I ∪ J ∪ K ∪ L ∪ P) q (by omega)
  obtain ⟨R,hR,sR,dR⟩ := selectBlock (S.filter (A z) \ D) (I ∪ J ∪ K ∪ L ∪ P ∪ Q) r (by omega)
  obtain ⟨T,hT',sT,dT⟩ := selectBlock (S.filter (A w) \ D) (I ∪ J ∪ K ∪ L ∪ P ∪ Q ∪ R) s (by omega)
  refine ⟨x,sub u,y,sub v,z,sub t,w,sub l,xy,yz,zw,ne,yw,P,Q,R,T,I,J,K,L,
    hP,hQ,hR,hT',i.trans (inc x),j.trans (inc y),k.trans (inc z),hT.trans (inc w),
    sP,sQ,sR,sT,ha,hb,hc,hd,?_⟩
  rw [show P ∪ Q ∪ R ∪ T ∪ I ∪ J ∪ K ∪ L = I ∪ J ∪ K ∪ L ∪ P ∪ Q ∪ R ∪ T by ac_rfl]
  omega

theorem bendLayer (o : Asym A)
    (first : ∀ U, ¬BendOut A U false p q r s → Paint A U m)
    (second : ∀ U, ¬BendOut (flip A) U true a b c d → Paint (flip A) U n)
    (budget : m+n ≤ 2*(p+q+r+s+(a+b+c+d))+5)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+s+(a+b+c+d)+2)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have start : Paint A U m := by
    apply first
    intro copied
    apply no
    apply bendFront o ((filter_subset _ _).trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_filter.mp l
    have i := deg x u
    unfold bothDeg at i
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have finish : Paint (flip A) (D \ U) n := by
    apply second
    intro copied
    apply no
    apply bendBack o (sdiff_subset.trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_sdiff.mp l
    have i : ¬(D.filter (A x)).card ≤ p+q+r+s+(a+b+c+d)+2 :=
      fun e => t (mem_filter.mpr ⟨u,e⟩)
    have := card_le_card (filter_subset_filter (A x) sub)

    omega
  exact h ((splitColors start finish.rev).mono Subset.rfl budget)

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B C F G H X Y Z W : Finset V}
 {x y z w : V} {p q r s a b c d m n : ℕ}

theorem AllRealized.extractIncoming (h : AllRealized A S r q p (c+1) b a) :
    BendRealized A S p q r 0 a b c 0 := by
  obtain ⟨z,t,y,v,x,u,xy,yz,R,Q,P,K,J,I,k,j,i,hK,hJ,hI,hr,hq,hp,hc,hb,ha,size⟩ := h
  obtain ⟨w,l⟩ := card_pos.mp (show 0 < K.card by omega)
  obtain ⟨mt,away⟩ := mem_sdiff.mp (hK l)
  obtain ⟨mw,wz⟩ := mem_filter.mp mt
  have ne : x ≠ w := by rintro rfl; exact away (by simp)
  have nw : y ≠ w := by rintro rfl; exact away (by simp)
  let B := P ∪ Q ∪ I ∪ J ∪ R
  have du : R ∪ Q ∪ P ∪ K ∪ J ∪ I = B ∪ K := by unfold B; ac_rfl
  rw [du] at size
  have bd : B.card ≤ p+q+a+b+r := by
    unfold B
    have := card_union_le P Q
    have := card_union_le (P ∪ Q) I
    have := card_union_le (P ∪ Q ∪ I) J
    have := card_union_le (P ∪ Q ∪ I ∪ J) R
    omega
  have ds : Disjoint B K := card_union_eq_card_add_card.mp
    (by have := card_union_le B K; omega)
  have cut {E Y : Finset V} (sub : E ⊆ B) (h : E ⊆ Y \ {x,z,y}) : E ⊆ Y \ {x,y,z,w} := by
    intro j a
    obtain ⟨m,n⟩ := mem_sdiff.mp (h a)
    have f : j ≠ w := by rintro rfl; exact disjoint_left.mp ds (sub a) l
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have cutR : K.erase w ⊆ S.filter (flip A z) \ {x,y,z,w} := by
    intro j a
    obtain ⟨f,g⟩ := mem_erase.mp a
    obtain ⟨m,n⟩ := mem_sdiff.mp (hK g)
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have red : (K.erase w).card = c := by rw [card_erase_of_mem l,hc]; omega
  refine ⟨x,u,y,v,z,t,w,mw,xy,yz,wz,ne,nw,P,Q,R,∅,I,J,K.erase w,∅,
    cut ?_ i,cut ?_ j,cut ?_ k,empty_subset _,cut ?_ hI,cut ?_ hJ,cutR,
    empty_subset _,hp,hq,hr,rfl,ha,hb,red,rfl,?_⟩
  all_goals try intro a g; simp [B,g]
  rw [union_empty,union_empty,show P ∪ Q ∪ R ∪ I ∪ J ∪ K.erase w = B ∪ K.erase w by
    unfold B; ac_rfl,card_union_of_disjoint (ds.mono_right (erase_subset _ _)),red]
  have := card_union_le B K
  omega

theorem SourceRealized.extractFirst (h : SourceRealized (flip A) S (b+1) c d q r s) :
    BendRealized A S 0 q r s 0 b c d := by
  obtain ⟨y,v,z,t,w,l,nw,yz,wz,J,K,L,Q,R,T,hJ,hK,hL,j,k,hT,hb,hc,hd,hq,hr,hs,size⟩ := h
  obtain ⟨x,u⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨mt,away⟩ := mem_sdiff.mp (hJ u)
  obtain ⟨mx,xy⟩ := mem_filter.mp mt
  have ne : x ≠ w := by rintro rfl; exact away (by simp)
  let B := Q ∪ R ∪ T ∪ K ∪ L
  have du : J ∪ K ∪ L ∪ Q ∪ R ∪ T = B ∪ J := by unfold B; ac_rfl
  rw [du] at size
  have bd : B.card ≤ q+r+s+c+d := by
    unfold B
    have := card_union_le Q R
    have := card_union_le (Q ∪ R) T
    have := card_union_le (Q ∪ R ∪ T) K
    have := card_union_le (Q ∪ R ∪ T ∪ K) L
    omega
  have ds : Disjoint B J := card_union_eq_card_add_card.mp
    (by have := card_union_le B J; omega)
  have cut {E Y : Finset V} (sub : E ⊆ B) (h : E ⊆ Y \ {w,y,z}) : E ⊆ Y \ {x,y,z,w} := by
    intro j a
    obtain ⟨m,n⟩ := mem_sdiff.mp (h a)
    have f : j ≠ x := by rintro rfl; exact disjoint_left.mp ds (sub a) u
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have cutJ : J.erase x ⊆ S.filter (flip A y) \ {x,y,z,w} := by
    intro j a
    obtain ⟨f,g⟩ := mem_erase.mp a
    obtain ⟨m,n⟩ := mem_sdiff.mp (hJ g)
    exact mem_sdiff.mpr ⟨m,by simp at n ⊢; tauto⟩
  have red : (J.erase x).card = b := by rw [card_erase_of_mem u,hb]; omega
  refine ⟨x,mx,y,v,z,t,w,l,xy,yz,wz,ne,nw,∅,Q,R,T,∅,J.erase x,K,L,
    empty_subset _,cut ?_ j,cut ?_ k,cut ?_ hT,empty_subset _,cutJ,cut ?_ hK,cut ?_ hL,
    rfl,hq,hr,hs,rfl,red,hc,hd,?_⟩
  all_goals try intro a g; simp [B,g]
  rw [empty_union,union_empty,show Q ∪ R ∪ T ∪ J.erase x ∪ K ∪ L = B ∪ J.erase x by
    unfold B; ac_rfl,card_union_of_disjoint (ds.mono_right (erase_subset _ _)),red]
  have := card_union_le B J
  omega

theorem bendEmpty (o : Asym A) (p q r s a b c d : ℕ) (h : p+a = 0 ∨ s+d = 0)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  rcases h with h|h
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    exact (sourceSpine (A := flip A) (fun i j => o j i) (b+1) c d q r s (by omega) (S := S)
      (fun e => high (e.rev.mono Subset.rfl (by omega)))).extractFirst
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
  exact (uniformSpine o r q p (c+1) b a (S := S)
    (fun e => high (e.mono Subset.rfl (by omega)))).extractIncoming

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d m n : ℕ}

theorem bendOutBack (h : BendRealized (flip A) U 0 0 0 0 p q r s) :
    BendOut A U true p q r s := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,P,Q,R,T,I,J,K,L,_,_,_,_,i,j,k,hL,
    hP,hQ,hR,hT,a,b,c,d,e⟩ := h
  rw [card_eq_zero.mp hP,card_eq_zero.mp hQ,card_eq_zero.mp hR,card_eq_zero.mp hT] at e
  exact ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,I,J,K,L,i,j,k,hL,a,b,c,d,
    by simpa only [empty_union,Nat.zero_add] using e⟩

theorem universalBack (o : Asym A) (miss : ¬BendOut A U true p q r s) :
    Paint A U (2*(p+q+r+s)+3) := by
  by_cases h : s = 0
  · subst s
    have no : ¬OutChain A U p q (r+1) := by
      rintro ⟨x,u,y,v,z,t,e,g,P,Q,R,i,j,k,hp,hq,hr,size⟩
      have f : AllRealized (flip A) U 0 0 0 (r+1) q p := by
        have l : AllRealized A U p q (r+1) 0 0 0 :=
          ⟨x,u,y,v,z,t,e,g,P,Q,R,∅,∅,∅,i,j,k,empty_subset _,empty_subset _,empty_subset _,
            hp,hq,hr,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
        exact l.rev
      exact miss (bendOutBack f.extractIncoming)
    exact (outPaint o (by omega) no).mono Subset.rfl (by omega)
  by_cases j : p = 0
  · subst p
    have no : ¬OutFork A U (q+1) r s := by
      rintro ⟨x,u,y,v,z,t,e,g,l,P,Q,R,i,j,k,hp,hq,hr,size⟩
      have f : SourceRealized (flip (flip A)) U (q+1) r s 0 0 0 :=
        ⟨x,u,y,v,z,t,e,g,l,P,Q,R,∅,∅,∅,i,j,k,empty_subset _,empty_subset _,empty_subset _,
          hp,hq,hr,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
      exact miss (bendOutBack (SourceRealized.extractFirst (A := flip A) f))
    exact (sourcePaint o (by omega) no).mono Subset.rfl (by omega)
  exact backPaint o (by omega) (by omega) miss

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d : ℕ}

theorem OutQuad.foldLast (o : Asym A) (h : OutQuad A U p q r 0) :
    OutChain A U (r+1) q p := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,zw,ne,P,Q,R,T,i,j,k,g,hp,hq,hr,ht,size⟩ := h
  rw [card_eq_zero.mp ht,union_empty] at size
  have cut {X Y : Finset V} (e : X ⊆ Y \ {x,y,z,w}) :
      X ⊆ Y \ {x,z,y} ∧ w ∉ X := by
    refine ⟨?_,fun h => (mem_sdiff.mp (e h)).2 (by simp)⟩
    intro a m
    obtain ⟨b,c⟩ := mem_sdiff.mp (e m)
    exact mem_sdiff.mpr ⟨b,by simp at c ⊢; tauto⟩
  obtain ⟨pi,wp⟩ := cut i
  obtain ⟨qj,wq⟩ := cut j
  obtain ⟨rk,wr⟩ := cut k
  have w₀ : w ∈ U.filter (A z) \ {x,z,y} := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,zw⟩,?_⟩
    simp [ne.symm,show w ≠ y from fun e => o _ _ yz (e ▸ zw),(o.ne zw).symm]
  refine ⟨z,t,y,v,x,u,xy,yz,insert w R,Q,P,insert_subset w₀ rk,qj,pi,
    card_insert_of_notMem wr |>.trans (by omega),hq,hp,?_⟩
  rw [insert_union,insert_union,show R ∪ Q ∪ P = P ∪ Q ∪ R by ac_rfl,
    card_insert_of_notMem (by simp [wp,wq,wr])]
  omega

theorem BackChain (o : Asym A) (a b c : ℕ) (h : 0 < a) (sum : 2 ≤ a+b)
    (no : ¬BendOut A U true a b c 0) :
    Paint A U (2*(a+b+c)+2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have miss : ¬OutQuad A U (c+1) b i 0 := by
    intro f
    obtain ⟨x,u,y,v,z,t,e,g,P,Q,R,k,j,l,hp,hq,hr,size⟩ := f.foldLast o
    have r₀ : AllRealized A U (i+1) b (c+1) 0 0 0 :=
      ⟨x,u,y,v,z,t,e,g,P,Q,R,∅,∅,∅,k,j,l,empty_subset _,empty_subset _,empty_subset _,
        hp,hq,hr,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
    exact no (bendOutBack r₀.rev.extractIncoming)
  exact (quadMixedPaint o (by omega) (by omega) miss).mono Subset.rfl (by omega)

def BackCheap (a b _c d : ℕ) : Prop := 0 < a ∧ (0 < d ∨ 2 ≤ a+b)

theorem backBudget (o : Asym A) (h : BackCheap a b c d) (no : ¬BendOut A U true a b c d) :
    Paint A U (2*(a+b+c+d)+2) := by
  by_cases g : d = 0
  · subst d
    exact (BackChain o a b c h.1 (h.2.resolve_left (by omega)) no).mono Subset.rfl (by omega)
  exact backStrong o h.1 (by omega) no

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U B : Finset V} {p : ℕ}

theorem headDeny (o : Asym A) (miss : ¬BendOut A U false p 0 1 0)
    (sub : B ⊆ U) (big : ∀ x ∈ B, p+2 ≤ (U.filter (A x)).card)
    (z : V) (i : z ∈ U)
    (g : p+2 ≤ (U.filter (A z)).card ∨ p+1 ≤ ((U \ B).filter (A z)).card)
    (x) (u : x ∈ B) (y) (v : y ∈ B) (w) (l : w ∈ B)
    (xy : A x y) (yz : A y z) (wz : A w z) (yw : y ≠ w)
    (prev : ∃ t ∈ B, A t x) : False := by
  have rule (a) (j : a ∈ B) (b) (k : b ∈ B) (c) (f : c ∈ B)
      (ab : A a b) (bz : A b z) (cz : A c z) (ac : a ≠ c) (bc : b ≠ c) :
      A a z ∧ A a c := by
    by_contra bad
    have e := (endSpace (y := b) (z := z) (w := c) o (m := p+1) (big a j)).2
      (by tauto)
    have cap : p+1 ≤ (U.filter (A z) \ {a,b,z,c}).card := by
      rcases g with h|h
      · exact bendSink o bz cz h
      apply h.trans
      apply card_le_card
      intro t r
      obtain ⟨m,n⟩ := mem_filter.mp r
      have h := (mem_sdiff.mp m).2
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp m).1,n⟩,by
        simp [show t ≠ a from fun q => h (q.symm ▸ j),show t ≠ b from fun q => h (q.symm ▸ k),
          show t ≠ c from fun q => h (q.symm ▸ f),(o.ne n).symm]⟩
    obtain ⟨P,s,h⟩ := exists_subset_card_eq (show p ≤ (U.filter (A a) \ {a,b,z,c}).card by omega)
    obtain ⟨R,t,d,q⟩ := selectBlock (U.filter (A z) \ {a,b,z,c}) P 1 (by omega)
    exact miss ⟨a,sub j,b,sub k,z,i,c,sub f,ab,bz,cz,ac,bc,P,∅,R,∅,s,empty_subset _,t,
      empty_subset _,h,rfl,d,rfl,by simp only [union_empty,Nat.add_zero]; omega⟩
  have xz : A x z := by
    by_cases e : x = w
    · exact e.symm ▸ wz
    exact (rule x u y v w l xy yz wz e yw).1
  obtain ⟨t,j,tx⟩ := prev
  have ty : t ≠ y := fun e => o _ _ xy (e ▸ tx)
  have tz := (rule t j x u y v tx xz yz ty (o.ne xy)).1
  exact o _ _ tx (rule x u y v t j xy yz tz (o.ne tx).symm ty.symm).2

theorem headPaint (o : Asym A) (miss : ¬BendOut A U false p 0 1 0) :
    Paint A U (2*(p+1)+3) := by
  let B := U.filter fun x => p+2 ≤ (U.filter (A x)).card
  let R := B.filter fun x => ∃ y ∈ B, A y x
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (u : x ∈ B) := (mem_filter.mp u).2
  have rb : R ⊆ B := filter_subset _ _
  have none (x) (u : x ∈ R) (y) (v : y ∈ R) (z) (i : z ∈ R) (w) (l : w ∈ R)
      (xy : A x y) (yz : A y z) (wz : A w z) (_ : x ≠ w) (yw : y ≠ w) : False :=
    headDeny o miss sub big z (sub (rb i)) (.inl (big z (rb i))) x (rb u) y (rb v) w (rb l)
      xy yz wz yw (mem_filter.mp u).2
  obtain ⟨f,lim,good,one,_⟩ := bendClasses o none
  let g (x : V) := if x ∈ R then f x else 3
  have bound (x) (_ : x ∈ B) : g x < 4 := by
    unfold g
    split
    next i => have := lim x i; omega
    decide
  have ok (x) (u : x ∈ B) (y) (v : y ∈ B) (xy : A x y) : g x ≠ g y := by
    have j : y ∈ R := mem_filter.mpr ⟨v,x,u,xy⟩
    unfold g
    rw [if_pos j]
    split
    next i => exact good x i y j xy
    have := lim y j
    omega
  by_contra bad
  obtain ⟨K,k,live,list⟩ := fixedCore o (fun x i => (bound x i).trans_le
    (show 4 ≤ 2*(p+1)+3 by omega)) ok bad
  have su : K ⊆ U := k.trans sdiff_subset
  have strict (z) (i : z ∈ K) : 2*(K.filter (A z)).card < bothDeg A K z := by
    have cap : (U.filter (A z)).card ≤ p+1 := by
      by_contra! h
      exact (mem_sdiff.mp (k i)).2 (mem_filter.mpr ⟨su i,h⟩)
    have inc := filter_subset_filter (A z) su
    by_cases d : (K.filter (A z)).card < p+1
    · have := list z i (range 4) (fun y v _ => mem_range.mpr (bound y v))
      rw [card_range] at this; omega
    have full := (le_of_not_gt d).trans (card_le_card (filter_subset_filter (A z) k))
    have same := eq_of_subset_of_card_le inc (cap.trans (le_of_not_gt d))
    have no (y) (v : y ∈ B) (e : A z y) : False := by
      have h : y ∈ U.filter (A z) := mem_filter.mpr ⟨sub v,e⟩
      rw [← same] at h
      exact (mem_sdiff.mp (k (mem_filter.mp h).1)).2 v
    have choose : ∃ c : ℕ, ∀ w ∈ R, A w z → f w = c := by
      by_cases a : ∃ y ∈ R, A y z ∧ 1 ≤ f y
      · obtain ⟨y,v,yz,t⟩ := a
        obtain ⟨x,u,xy⟩ := one y v t
        refine ⟨f y,?_⟩
        intro w l wz
        by_cases h : y = w
        · rw [h]
        exact (headDeny o miss sub big z (su i) (.inr full) x (rb u) y (rb v) w (rb l)
          xy yz wz h (mem_filter.mp u).2).elim
      exact ⟨0,fun w l wz => by
        by_contra e; exact a ⟨w,l,wz,by omega⟩⟩
    obtain ⟨c,h⟩ := choose
    have a := list z i {3,c} (by
      intro y v e
      unfold g
      split
      next j => simp [h y j (e.resolve_left (no y v))]
      simp)
    have := card_insert_le 3 {c}; rw [card_singleton] at this
    have := (card_le_card inc).trans cap
    omega
  have e := sum_lt_sum_of_nonempty live strict
  rw [← mul_sum,bothMass] at e
  exact lt_irrefl _ e

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U B : Finset V} {p : ℕ}

theorem headStrong (o : Asym A) (miss : ¬BendOut A U false p 0 1 0) :
    Paint A U (2*(p+1)+2) := by
  let B := U.filter fun x => p+2 ≤ (U.filter (A x)).card
  let R := B.filter fun x => ∃ y ∈ B, A y x
  have sub : B ⊆ U := filter_subset _ _
  have big (x) (u : x ∈ B) := (mem_filter.mp u).2
  have rb : R ⊆ B := filter_subset _ _
  have none (x) (u : x ∈ R) (y) (v : y ∈ R) (z) (i : z ∈ R) (w) (l : w ∈ R)
      (xy : A x y) (yz : A y z) (wz : A w z) (_ : x ≠ w) (yw : y ≠ w) : False :=
    headDeny o miss sub big z (sub (rb i)) (.inl (big z (rb i))) x (rb u) y (rb v) w (rb l)
      xy yz wz yw (mem_filter.mp u).2
  obtain ⟨f,lim,good,one,two⟩ := bendClasses o none
  let g (x : V) := if x ∈ R then f x else 2
  have bound (x) (_ : x ∈ B) : g x < 3 := by
    unfold g
    split
    next i => have := lim x i; omega
    decide
  have ok (x) (u : x ∈ B) (y) (v : y ∈ B) (xy : A x y) : g x ≠ g y := by
    have j : y ∈ R := mem_filter.mpr ⟨v,x,u,xy⟩
    unfold g
    rw [if_pos j]
    split
    next i => exact good x i y j xy
    next h =>
      by_contra eq
      obtain ⟨a,m,b,n,ab,by'⟩ := two y j (by omega)
      have bx : b ≠ x := fun e => h (e ▸ n)
      exact headDeny o miss sub big y (sub v) (.inl (big y v)) a (rb m) b (rb n) x u
        ab by' xy bx (mem_filter.mp m).2
  by_contra bad
  obtain ⟨K,k,live,list⟩ := fixedCore o (fun x i => (bound x i).trans_le
    (show 3 ≤ 2*(p+1)+2 by omega)) ok bad
  have su : K ⊆ U := k.trans sdiff_subset
  have le (z) (i : z ∈ K) : 2*(K.filter (A z)).card ≤ bothDeg A K z := by
    have cap : (U.filter (A z)).card ≤ p+1 := by
      by_contra! h
      exact (mem_sdiff.mp (k i)).2 (mem_filter.mpr ⟨su i,h⟩)
    have inc := filter_subset_filter (A z) su
    by_cases d : (K.filter (A z)).card < p+1
    · have := list z i (range 3) (fun y v _ => mem_range.mpr (bound y v))
      rw [card_range] at this; omega
    have full := (le_of_not_gt d).trans (card_le_card (filter_subset_filter (A z) k))
    have same := eq_of_subset_of_card_le inc (cap.trans (le_of_not_gt d))
    have no (y) (v : y ∈ B) (e : A z y) : False := by
      have h : y ∈ U.filter (A z) := mem_filter.mpr ⟨sub v,e⟩
      rw [← same] at h
      exact (mem_sdiff.mp (k (mem_filter.mp h).1)).2 v
    have choose : ∃ c : ℕ, ∀ w ∈ R, A w z → f w = c := by
      by_cases a : ∃ y ∈ R, A y z ∧ 1 ≤ f y
      · obtain ⟨y,v,yz,t⟩ := a
        obtain ⟨x,u,xy⟩ := one y v t
        refine ⟨f y,?_⟩
        intro w l wz
        by_cases h : y = w
        · rw [h]
        exact (headDeny o miss sub big z (su i) (.inr full) x (rb u) y (rb v) w (rb l)
          xy yz wz h (mem_filter.mp u).2).elim
      exact ⟨0,fun w l wz => by
        by_contra e; exact a ⟨w,l,wz,by omega⟩⟩
    obtain ⟨c,h⟩ := choose
    have a := list z i {2,c} (by
      intro y v e
      unfold g
      split
      next j => simp [h y j (e.resolve_left (no y v))]
      simp)
    have := card_insert_le 2 {c}; rw [card_singleton] at this
    have := (card_le_card inc).trans cap
    omega
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,bothMass]; rfl)
  have reg (z) (i : z ∈ K) :
      (K.filter (A z)).card = p+1 ∧ (K.filter (flip A z)).card = p+1 := by
    have cap : (U.filter (A z)).card ≤ p+1 := by
      by_contra! h
      exact (mem_sdiff.mp (k i)).2 (mem_filter.mpr ⟨su i,h⟩)
    have a := list z i (range 3) (fun y v _ => mem_range.mpr (bound y v))
    rw [card_range] at a
    have e := eq z i
    unfold bothDeg at a e
    have := (card_le_card (filter_subset_filter (A z) su)).trans cap
    omega
  obtain ⟨z,i⟩ := live
  obtain ⟨out,inc⟩ := reg z i
  have cap : (U.filter (A z)).card ≤ p+1 := by
    by_contra! h
    exact (mem_sdiff.mp (k i)).2 (mem_filter.mpr ⟨su i,h⟩)
  have same := eq_of_subset_of_card_le (filter_subset_filter (A z) su) (cap.trans out.ge)
  have hit : ∃ y ∈ R, A y z := by
    by_contra none'
    have l := list z i {2} (by
      intro y v e
      have h : y ∉ R := by
        intro j
        rcases e with a|a
        · have m : y ∈ U.filter (A z) := mem_filter.mpr ⟨sub v,a⟩
          rw [← same] at m
          exact (mem_sdiff.mp (k (mem_filter.mp m).1)).2 v
        exact none' ⟨y,j,a⟩
      simp [g,h])
    rw [card_singleton,← eq z i,out] at l
    omega
  obtain ⟨y,j,yz⟩ := hit
  obtain ⟨v,x,u,xy⟩ := mem_filter.mp j
  have away {a} (h : a ∈ B) {t} (l : t ∈ K) : a ≠ t := fun e => (mem_sdiff.mp (k l)).2 (e ▸ h)
  have lock (w) (a : w ∈ K.filter (flip A z)) :
      A x z ∧ A x w ∧ (U.filter (A x)).card = p+2 := by
    obtain ⟨l,wz⟩ := mem_filter.mp a
    by_contra bad'
    have e := (endSpace (y := y) (z := z) (w := w) o (m := p+1) (big x u)).2
      (by
        have := big x u
        by_cases g' : A x z
        · by_cases h : A x w
          · exact .inl (by have := show (U.filter (A x)).card ≠ p+2 from
                              fun t => bad' ⟨g',h,t⟩; omega)
          exact .inr (.inr (.inr h))
        exact .inr (.inr (.inl g')))
    have room : p+1 ≤ (U.filter (A z) \ {x,y,z,w}).card := by
      rw [← out]
      apply card_le_card
      intro t h
      obtain ⟨r,b⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨su r,b⟩,by
        simp [(away u r).symm,(away v r).symm,(o.ne b).symm,
          show t ≠ w from fun f => o _ _ (show A w z from wz) (f ▸ b)]⟩
    obtain ⟨P,s,h⟩ := exists_subset_card_eq (show p ≤ (U.filter (A x) \ {x,y,z,w}).card by omega)
    obtain ⟨T,t,d,q⟩ := selectBlock (U.filter (A z) \ {x,y,z,w}) P 1 (by omega)
    exact miss ⟨x,sub u,y,sub v,z,su i,w,su l,xy,yz,wz,away u l,away v l,P,∅,T,∅,s,
      empty_subset _,t,empty_subset _,h,rfl,d,rfl,by simp only [union_empty,Nat.add_zero]; omega⟩
  obtain ⟨w,a⟩ := card_pos.mp (show 0 < (K.filter (flip A z)).card by omega)
  obtain ⟨xz,_,sz⟩ := lock w a
  have s : insert y (insert z (K.filter (flip A z))) ⊆ U.filter (A x) := by
    apply insert_subset (mem_filter.mpr ⟨sub v,xy⟩)
    apply insert_subset (mem_filter.mpr ⟨su i,xz⟩)
    exact fun t h => mem_filter.mpr ⟨su (mem_filter.mp h).1,(lock t h).2.1⟩
  have b := card_le_card s
  rw [card_insert_of_notMem,card_insert_of_notMem] at b
  · omega
  · exact fun r => o.ne (mem_filter.mp r).2 rfl
  simp only [mem_insert,not_or]
  exact ⟨o.ne yz,fun r => away v (mem_filter.mp r).1 rfl⟩

end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K : Finset V} {m : ℕ}

theorem middleCut (o : Asym A) (miss : ¬BendOut A U false 0 m 0 0)
    {x y z w : V} (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (xw : x ≠ w) (yw : y ≠ w)
    (h : m+1 ≤ (U.filter (A y)).card) :
    A y w ∧ (U.filter (A y)).card = m+1 := by
  by_contra bad
  have g : m ≤ (U.filter (A y) \ {x,y,z,w}).card := by
    by_cases a : A y w
    · apply quadRoom (T := {z,w})
      · have := card_insert_le z {w}; rw [card_singleton] at this
        have : (U.filter (A y)).card ≠ m+1 := fun e => bad ⟨a,e⟩
        omega
      intro t j e
      simp only [mem_insert,mem_singleton] at j ⊢
      rcases j with rfl|rfl|rfl|rfl
      · exact (o _ _ xy e).elim
      · exact (o.ne e rfl).elim
      · exact .inl rfl
      exact .inr rfl
    apply quadRoom (T := {z}) (by rwa [card_singleton])
    intro t j e
    simp only [mem_insert,mem_singleton] at j ⊢
    rcases j with rfl|rfl|rfl|rfl
    · exact (o _ _ xy e).elim
    · exact (o.ne e rfl).elim
    · rfl
    exact (a e).elim
  obtain ⟨Q,s,hq⟩ := exists_subset_card_eq g
  exact miss ⟨x,u,y,v,z,i,w,l,xy,yz,wz,xw,yw,∅,Q,∅,∅,empty_subset _,s,empty_subset _,empty_subset _,
    rfl,hq,rfl,rfl,by simp [hq]⟩

theorem middlePaint (o : Asym A) (hm : 2 ≤ m) (miss : ¬BendOut A U false 0 m 0 0) :
    Paint A U (2*m+3) := by
  let F := U.filter (fun y => ∀ x ∈ U, ¬A x y)
  have col : Paint A F 1 :=
    ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ u _ v e =>
      ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim⟩
  rw [show 2*m+3 = 1+(2*m+2) by omega]
  apply splitColors col
  by_contra bad
  obtain ⟨K,s,high,deg⟩ := colorCore o bad
  have sub : K ⊆ U := s.trans sdiff_subset
  have live : K.Nonempty := by
    by_contra! j
    subst K; exact high clear
  let L := K.filter fun v => (K.filter (flip A v)).card ≤ 2
  have low (y) (v : y ∈ K) (b : m+2 ≤ (U.filter (A y)).card) :
      K.filter (A y) ⊆ L := by
    have p : ∃ x ∈ U, A x y := by
      by_contra! e
      exact (mem_sdiff.mp (s v)).2 (mem_filter.mpr ⟨sub v,e⟩)
    obtain ⟨x,u,xy⟩ := p
    intro z h
    obtain ⟨i,yz⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨i,?_⟩
    have inc : K.filter (flip A z) ⊆ {x,y} := by
      intro w j
      obtain ⟨l,wz⟩ := mem_filter.mp j
      by_contra g
      simp only [mem_insert,mem_singleton,not_or] at g
      have := (middleCut o miss u (sub v) (sub i) (sub l) xy yz wz (Ne.symm g.1) (Ne.symm g.2)
        (by omega)).2
      omega
    have := card_le_card inc
    have := card_insert_le x {y}; rw [card_singleton] at this; omega
  have empty : L = ∅ := by
    by_contra! ne
    have extra (x) (j : x ∈ L) : (L.filter (flip A x)).card < (L.filter (A x)).card := by
      obtain ⟨u,t⟩ := mem_filter.mp j
      have e := deg x u
      unfold bothDeg at e
      have := card_le_card (filter_subset_filter (A x) sub)
      have inc : K.filter (A x) ⊆ L.filter (A x) := fun y i =>
        mem_filter.mpr ⟨low x u (by omega) i,(mem_filter.mp i).2⟩
      have := card_le_card inc
      have ls : L ⊆ K := filter_subset _ _
      have := card_le_card (filter_subset_filter (flip A x) ls)
      omega
    have h : arcs (flip A) L L < arcs A L L :=
      sum_lt_sum_of_nonempty ne extra
    exact (reverseCount A L L).symm.not_lt h
  have bound (y) (v : y ∈ K) : (K.filter (A y)).card ≤ m+1 := by
    by_contra! h
    have := card_le_card (filter_subset_filter (A y) sub)
    have l := low y v (by omega)
    rw [empty] at l
    have := card_le_card l; rw [card_empty] at this; omega
  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x :=
    le_trans (by have := bound x u; omega) (deg x u)
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,bothMass]; rfl)
  have reg (x) (u : x ∈ K) :
      (K.filter (A x)).card = m+1 ∧ (K.filter (flip A x)).card = m+1 := by
    have := bound x u
    have h := eq x u
    have g := deg x u
    unfold bothDeg at g h
    omega
  have close (z) (i : z ∈ K) (y) (v : y ∈ K) (yz : A y z) :
      K.filter (flip A z) = insert y ((K.filter (A y)).erase z) := by
    have inc : K.filter (flip A z) ⊆ insert y ((K.filter (A y)).erase z) := by
      intro w j
      obtain ⟨l,wz⟩ := mem_filter.mp j
      by_cases d : w = y
      · exact mem_insert.mpr (.inl d)
      obtain ⟨x,h,r⟩ := exists_mem_notMem_of_card_lt_card
        (show ({w} : Finset V).card < (K.filter (flip A y)).card by rw [card_singleton,(reg y v).2]; omega)
      have b := card_le_card (filter_subset_filter (A y) sub)
      have := (reg y v).1
      have yw := (middleCut o miss (sub (mem_filter.mp h).1) (sub v) (sub i) (sub l)
        (mem_filter.mp h).2 yz wz (fun e => r (by simp [e])) (Ne.symm d) (by omega)).1
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨o.ne (show A w z from wz),mem_filter.mpr ⟨l,yw⟩⟩))
    apply eq_of_subset_of_card_le inc
    apply (card_insert_le _ _).trans
    rw [card_erase_of_mem (mem_filter.mpr ⟨i,yz⟩),(reg y v).1,(reg z i).2]
    omega
  obtain ⟨y,v⟩ := live
  obtain ⟨z,i,w,j,d⟩ := doublePick (B := K.filter (A y)) (by rw [(reg y v).1]; omega)
  have e : w ∈ K.filter (flip A z) := by
    rw [close z (mem_filter.mp i).1 y v (mem_filter.mp i).2]
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨d,j⟩))
  have f : z ∈ K.filter (flip A w) := by
    rw [close w (mem_filter.mp j).1 y v (mem_filter.mp j).2]
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨d.symm,i⟩))
  exact o w z (mem_filter.mp e).2 (mem_filter.mp f).2
end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d : ℕ}

theorem bendPositive (o : Asym A) (hr : 0 < r)
    (miss : ¬BendOut A U false p q r s) : Paint A U (2*(p+q+r+s)+2) := by
  by_cases e : p = 0 ∨ p+2 ≤ p+q+r+s
  · by_cases g : s = 0 ∨ s+2 ≤ p+q+r+s
    · exact bendStrong o hr e g miss
    have : q = 0 := by omega
    subst q
    have : p = 0 := by omega
    subst p
    have : r = 1 := by omega
    subst r
    exact (wingPaint o (by omega) miss).mono Subset.rfl (by omega)
  have : q = 0 := by omega
  subst q
  have : s = 0 := by omega
  subst s
  have : r = 1 := by omega
  subst r
  exact (headStrong o miss).mono Subset.rfl (by omega)

theorem BendOut.trimSink (h : BendOut A S false p q (r+1) s) : BendOut A S false p q r s := by
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  obtain ⟨a,b⟩ := card_pos.mp (show 0 < R.card by omega)
  refine ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,P,Q,R.erase a,T,i,j,(erase_subset _ _).trans k,hT,
    hp,hq,by rw [card_erase_of_mem b]; omega,hs,?_⟩
  have := card_union_le P Q
  have := card_union_le (P ∪ Q) (R.erase a)
  have := card_union_le (P ∪ Q ∪ R.erase a) T
  have bnd := card_insert_le a (P ∪ Q ∪ R.erase a ∪ T)
  rw [← insert_union,← union_insert,insert_erase b] at bnd
  have := card_erase_of_mem b
  omega

theorem bendLoose (o : Asym A) (miss : ¬BendOut A U false p q r s) :
    Paint A U (2*(p+q+r+s)+4) :=
  (bendPositive (U := U) (p := p) (q := q) (s := s) o (Nat.succ_pos r)
    (fun h => miss h.trimSink)).mono Subset.rfl (by omega)

theorem bendOnlyOut (o : Asym A) (high : ¬Paint A S (2*(p+q+r+s)+4)) :
    BendRealized A S p q r s 0 0 0 0 := by
  have h : BendOut A S false p q r s := by
    by_contra no
    exact high (bendLoose o no)
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,P,Q,R,T,i,j,k,hT,hp,hq,hr,hs,size⟩ := h
  exact ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,P,Q,R,T,∅,∅,∅,∅,i,j,k,hT,
    empty_subset _,empty_subset _,empty_subset _,empty_subset _,hp,hq,hr,hs,
    rfl,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩

theorem bendOnlyIn (o : Asym A) (high : ¬Paint A S (2*(a+b+c+d)+3)) :
    BendRealized A S 0 0 0 0 a b c d := by
  have h : BendOut (flip A) S true a b c d := by
    by_contra no
    exact high (universalBack (fun i j => o j i) no).rev
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,I,J,K,L,i,j,k,hT,ha,hb,hc,hd,size⟩ := h
  exact ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,∅,∅,∅,∅,I,J,K,L,
    empty_subset _,empty_subset _,empty_subset _,empty_subset _,i,j,k,hT,
    rfl,rfl,rfl,rfl,ha,hb,hc,hd,by simpa only [empty_union,Nat.zero_add] using size⟩

def BendKnown (p q r s a b c d : ℕ) : Prop :=
  0 < r ∨ p+a = 0 ∨ s+d = 0 ∨ p+q+r+s = 0 ∨ a+b+c+d = 0 ∨
    (p = 0 ∧ s = 0 ∧ 2 ≤ q ∧ BackCheap a b c d)

theorem bendFirst (o : Asym A) (p q r s a b c d : ℕ) (ok : BendKnown p q r s a b c d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  by_cases hr : 0 < r
  · exact bendLayer o (fun _ => bendPositive o hr) (fun _ => universalBack rev) (by omega) high
  have : r = 0 := by omega
  subst r
  rcases ok with e|e|e|e|e|⟨rfl,rfl,hq,g⟩
  · omega
  · exact bendEmpty o _ _ _ _ _ _ _ _ (.inl e) high
  · exact bendEmpty o _ _ _ _ _ _ _ _ (.inr e) high
  · have : p = 0 := by omega
    subst p
    have : q = 0 := by omega
    subst q
    have : s = 0 := by omega
    subst s
    exact bendOnlyIn o (fun h => high (h.mono Subset.rfl (by omega)))
  · have : a = 0 := by omega
    subst a
    have : b = 0 := by omega
    subst b
    have : c = 0 := by omega
    subst c
    have : d = 0 := by omega
    subst d
    exact bendOnlyOut o (fun h => high (h.mono Subset.rfl (by omega)))
  exact bendLayer o (fun _ => middlePaint o hq) (fun _ => backBudget rev g) (by omega) high

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B R T K X Y W : Finset V}
 {x y z w : V} {p q s a b c d m n : ℕ}

noncomputable def nonSources (A : V → V → Prop) (B : Finset V) :=
  B.filter fun y => ∃ x ∈ B, A x y

noncomputable def bendsT (A : V → V → Prop) (U R : Finset V) :=
  R.filter fun y => ∃ w ∈ R, ∃ z ∈ U, y ≠ w ∧ A y z ∧ A w z ∧ ¬A w y

/-- Charge arcs from the noncolliding part to vertices outside T at
their head. A noncolliding vertex then contributes at most two units. -/
theorem bendMass (o : Asym A) (hm : 2 ≤ m) (_sub : B ⊆ U)
    (low : ∀ i ∈ U \ B, (U.filter (A i)).card ≤ m)
    (eqR : R = nonSources A B) (eqT : T = bendsT A U R)
    (bounded : ∀ y ∈ T, (U.filter (A y)).card ≤ m+1)
    (unique : ∀ y ∈ T, ∀ x ∈ T, ∀ w ∈ T, A x y → A w y → x = w)
    (light : ∀ x ∈ R \ T, ∀ y ∈ T, ∀ w ∈ T, A x y → A x w → y = w) :
    Paint A U (2*m+3) := by
  let F := B \ R
  have first : Paint A F 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro x hx y hy e
    apply False.elim
    apply (mem_sdiff.mp hy).2
    rw [eqR]
    exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,x,(mem_sdiff.mp hx).1,e⟩
  suffices Paint A (U \ F) (2*m+2) from (splitColors first this).mono Subset.rfl (by omega)
  by_contra bad
  obtain ⟨K,s,hard,deg⟩ := colorCore o bad
  have ku : K ⊆ U := s.trans sdiff_subset
  let J := K.filter fun x => x ∈ R \ T
  let D := K.filter fun x => x ∉ T
  let send (x : V) := if x ∈ R \ T then (D.filter (A x)).card else 0
  let get (x : V) := if x ∉ T then (J.filter (flip A x)).card else 0
  have bal : ∑ x ∈ K, send x = ∑ x ∈ K, get x := by
    unfold send get
    rw [← sum_filter,← sum_filter]
    exact reverseCount A J D
  have small (x) (hx : x ∈ K) : (J.filter (flip A x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a u b v
    obtain ⟨l,ax⟩ := mem_filter.mp u
    obtain ⟨r,bx⟩ := mem_filter.mp v
    obtain ⟨ha,na⟩ := mem_sdiff.mp (mem_filter.mp l).2
    obtain ⟨hb,nb⟩ := mem_sdiff.mp (mem_filter.mp r).2
    by_contra ne
    rw [eqT] at na nb
    by_cases e : A b a
    · exact nb (mem_filter.mpr ⟨hb,a,ha,x,ku hx,Ne.symm ne,bx,ax,o _ _ e⟩)
    exact na (mem_filter.mpr ⟨ha,b,hb,x,ku hx,ne,ax,bx,e⟩)
  have cap (x) (hx : x ∈ K) : get x ≤ 1 := by
    unfold get
    split
    · exact small _ hx
    omega
  have edge (x) (jx : x ∈ R \ T) : (K.filter (A x)).card ≤ send x + 1 := by
    have h : (T.filter (A x)).card ≤ 1 := by
      apply card_le_one.mpr
      exact fun i a j b => light x jx i (mem_filter.mp a).1 j (mem_filter.mp b).1
        (mem_filter.mp a).2 (mem_filter.mp b).2
    have inc : K.filter (A x) ⊆ D.filter (A x) ∪ T.filter (A x) := by
      intro i t
      obtain ⟨k,e⟩ := mem_filter.mp t
      by_cases r : i ∈ T
      · exact mem_union_right _ (mem_filter.mpr ⟨r,e⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨k,r⟩,e⟩)
    unfold send
    rw [if_pos jx]
    exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))
  have rest (x) (hx : x ∈ K) (nx : x ∉ T) (jx : x ∉ R \ T) :
      (K.filter (A x)).card ≤ m := by
    apply (card_le_card (filter_subset_filter _ ku)).trans
    apply low
    exact mem_sdiff.mpr ⟨ku hx,fun b => (mem_sdiff.mp (s hx)).2
      (mem_sdiff.mpr ⟨b,fun r => jx (mem_sdiff.mpr ⟨r,nx⟩)⟩)⟩
  have le (x) (hx : x ∈ K) :
      (K.filter (A x)).card + get x ≤ m+1+send x := by
    have := cap x hx
    by_cases j : x ∈ R \ T
    · have := edge x j
      omega
    by_cases t : x ∈ T
    · have v := (card_le_card (filter_subset_filter _ ku)).trans (bounded x t)
      have : get x = 0 := if_neg (not_not.mpr t)
      omega
    have := rest x hx t j
    omega
  have eq : ∀ x ∈ K, (K.filter (A x)).card + get x = m+1+send x := by
    apply (sum_eq_sum_iff_of_le le).mp
    rw [sum_add_distrib,sum_add_distrib,bal]
    apply le_antisymm
    · have t := sum_le_sum le
      rw [sum_add_distrib,sum_add_distrib,bal] at t
      exact t
    apply Nat.add_le_add_right
    have b := sum_le_sum deg
    rw [bothMass, sum_const,smul_eq_mul,show 2*m+2 = 2*(m+1) by omega,
      ← mul_assoc,mul_comm K.card 2,mul_assoc] at b
    rw [sum_const,smul_eq_mul]
    exact Nat.le_of_mul_le_mul_left b (by decide)
  have empty : J = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨hx,j⟩ := mem_filter.mp h
    have := cap x hx
    have := edge x j
    have := eq x hx
    omega
  have kt : K ⊆ T := by
    intro x hx
    have j : x ∉ R \ T := fun t => notMem_empty x (empty ▸
      (show x ∈ J from mem_filter.mpr ⟨hx,t⟩))
    by_contra nx
    have q := eq x hx
    have : get x = 0 := by simp [get,empty]
    have := rest x hx nx j
    omega
  have live : K.Nonempty := by
    by_contra! e
    subst K
    exact hard clear
  obtain ⟨x,hx⟩ := live
  have b := deg x hx
  unfold bothDeg at b
  have := (card_le_card (filter_subset_filter _ ku)).trans (bounded x (kt hx))
  have inc : (K.filter (flip A x)).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun y a w c => unique x (kt hx) y (kt (mem_filter.mp a).1)
      w (kt (mem_filter.mp c).1) (mem_filter.mp a).2 (mem_filter.mp c).2
  omega

end ChainStar



namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U B R T K X Y W : Finset V}
 {x y z w : V} {p q s a b c d m n : ℕ}

theorem zeroSink (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (xw : x ≠ w) (yw : y ≠ w)
    (blocks : Blocks (U.filter (A x) \ {x,y,z,w}) (U.filter (A y) \ {x,y,z,w})
      (U.filter (A w) \ {x,y,z,w}) p q s) : BendOut A U false p q 0 s := by
  obtain ⟨P,Q,T,i,j,k,l,f,g,size⟩ := blocks
  exact ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,wz,xw,yw,P,Q,∅,T,i,j,empty_subset _,k,l,f,rfl,g,
    by simpa only [union_empty,Nat.add_zero] using size⟩

/-- If avoidance forces the loss of two positions and only two can be
lost, both must be out-neighbors and the total degree is tight. -/
theorem tightPair {D : Finset V} (hi : m+1 ≤ (U.filter (A x)).card)
    (small : (U.filter (A x) \ D).card < m)
    (loss : ∀ v ∈ D, A x v → v = y ∨ v = z) :
    A x y ∧ A x z ∧ (U.filter (A x)).card = m+1 := by
  have a : A x y := by
    by_contra e
    apply small.not_ge
    apply quadRoom (T := {z}) (by rwa [card_singleton])
    intro v h g
    exact mem_singleton.mpr ((loss v h g).resolve_left (fun i => e (i ▸ g)))
  have b : A x z := by
    by_contra e
    apply small.not_ge
    apply quadRoom (T := {y}) (by rwa [card_singleton])
    intro v h g
    exact mem_singleton.mpr ((loss v h g).resolve_right (fun i => e (i ▸ g)))
  refine ⟨a,b,?_⟩
  by_contra e
  apply small.not_ge
  apply quadRoom (T := {y,z})
  · have := card_insert_le y {z}
    rw [card_singleton] at this
    omega
  intro v h g
  simpa only [mem_insert,mem_singleton] using loss v h g

/-- The three active parents are x,y,w. A high predecessor is always
available when y is in the nonsource part of the high set. -/
structure Collision (A : V → V → Prop) (U B : Finset V) (p q s m : ℕ) : Prop where
  ori : Asym A
  hp : 0 < p
  mix : 2 ≤ q+s
  sum : p+q+s = m
  miss : ¬BendOut A U false p q 0 s
  sub : B ⊆ U
  high : ∀ i ∈ B, m+1 ≤ (U.filter (A i)).card

namespace Collision
variable (h : Collision A U B p q s m)
include h

theorem middle (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ U) (hw : w ∈ B)
    (xy : A x y) (yz : A y z) (wz : A w z) (xw : x ≠ w) (yw : y ≠ w)
    (hq : 0 < q) (wing : s = 0 ∨ ¬A w y) :
    A y w ∧ (U.filter (A y)).card = m+1 := by
  have g : (U.filter (A y) \ {x,y,z,w}).card < m := by
    by_contra! d
    have a := (endSpace (y := y) (z := z) (w := w) h.ori (h.high x hx)).1
    have := h.sum
    have := h.mix
    have b : p+s ≤ (U.filter (A w) \ {x,y,z,w}).card ∨ s = 0 := by
      rcases wing with e|e
      · exact .inr e
      have t := (endSpace (y := x) (z := y) (w := z) h.ori (h.high _ hw)).2
        (.inr (.inr (.inl e)))
      rw [insert_comm w x,insert_comm w y,show ({w,z} : Finset V) = {z,w} by rw [pair_comm]] at t
      exact .inl (by omega)
    apply h.miss
    apply zeroSink (h.sub hx) (h.sub hy) hz (h.sub hw) xy yz wz xw yw
    rcases b with b|e
    · apply Blocks.rotate
      apply Blocks.rotate
      exact Blocks.greedy (by omega) (by omega) (by omega)
    subst s
    apply Blocks.rotate
    apply Blocks.swapXZ
    exact Blocks.greedy (by omega) (by omega) (by omega)
  have t := tightPair (y := z) (z := w) (h.high y hy) g (by
    intro i v e
    simp only [mem_insert,mem_singleton] at v
    rcases v with rfl|rfl|a|a
    · exact (h.ori _ _ xy e).elim
    · exact (h.ori.ne e rfl).elim
    · exact .inl a
    exact .inr a)
  exact t.2

theorem wing (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ U) (hw : w ∈ B)
    (xy : A x y) (yz : A y z) (wz : A w z) (yw : y ≠ w)
    (hs : 0 < s) (wy : ¬A w y) :
    A w x ∧ (U.filter (A w)).card = m+1 := by
  have xw : x ≠ w := fun e => wy (e ▸ xy)
  have g : (U.filter (A w) \ {x,y,z,w}).card < m := by
    by_contra! d
    have a := (endSpace (y := y) (z := z) (w := w) h.ori (h.high x hx)).1
    have b := (endSpace (y := x) (z := z) (w := w) h.ori (h.high y hy)).2
      (.inr (.inl (h.ori _ _ xy)))
    rw [insert_comm y x] at b
    have := h.sum
    have := h.mix
    exact h.miss (zeroSink (h.sub hx) (h.sub hy) hz (h.sub hw) xy yz wz xw yw
      (Blocks.greedy (by omega) (by omega) (by omega)).swapXZ)
  exact (tightPair (y := z) (z := x) (h.high w hw) g (by
    intro i v e
    simp only [mem_insert,mem_singleton] at v
    rcases v with a|rfl|a|rfl
    · exact .inr a
    · exact (wy e).elim
    · exact .inl a
    exact (h.ori.ne e rfl).elim)).2


theorem front (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ U) (hw : w ∈ B)
    (xy : A x y) (yz : A y z) (wz : A w z) (yw : y ≠ w) (wy : ¬A w y) :
    A x z ∧ (U.filter (A x)).card = m+1 := by
  have xw : x ≠ w := fun e => wy (e ▸ xy)
  have nx : ¬A x w := by
    by_cases b : 0 < s
    · exact h.ori _ _ (h.wing hx hy hz hw xy yz wz yw b wy).1
    have := h.mix
    have hq : 0 < q := by omega
    have g := (h.middle hx hy hz hw xy yz wz xw yw hq (.inl (by omega))).1
    intro e
    exact h.ori _ _ g (h.middle hx hw hz hy e wz yz (h.ori.ne xy)
      yw.symm hq (.inl (by omega))).1
  have g : (U.filter (A x) \ {x,y,z,w}).card < m := by
    by_contra! d
    have a := (endSpace (y := x) (z := z) (w := w) h.ori (h.high y hy)).2
      (.inr (.inl (h.ori _ _ xy)))
    rw [insert_comm y x] at a
    have b := (endSpace (y := x) (z := y) (w := z) h.ori (h.high _ hw)).2
      (.inr (.inr (.inl wy)))
    rw [insert_comm w x,insert_comm w y,show ({w,z} : Finset V) = {z,w} by rw [pair_comm]] at b
    have := h.sum
    have := h.hp
    exact h.miss (zeroSink (h.sub hx) (h.sub hy) hz (h.sub hw) xy yz wz xw yw
      (Blocks.greedy (by omega) (by omega) (by omega)))
  exact (tightPair (y := y) (z := z) (h.high x hx) g (by
    intro i v e
    simp only [mem_insert,mem_singleton] at v
    rcases v with rfl|a|a|rfl
    · exact (h.ori.ne e rfl).elim
    · exact .inl a
    · exact .inr a
    exact (nx e).elim)).2

theorem ordered (hy : y ∈ nonSources A B) (hz : z ∈ U) (hw : w ∈ nonSources A B)
    (yz : A y z) (wz : A w z) (yw : y ≠ w) (wy : ¬A w y) :
    A y w ∧ (U.filter (A y)).card = m+1 := by
  obtain ⟨vy,x,hx,xy⟩ := mem_filter.mp hy
  obtain ⟨vw,t,ht,tw⟩ := mem_filter.mp hw
  have xw : x ≠ w := fun e => wy (e ▸ xy)
  by_cases hq : 0 < q
  · exact h.middle hx vy hz vw xy yz wz xw yw hq (.inr wy)
  have := h.mix
  have hs : 0 < s := by omega
  have wx := (h.wing hx vy hz vw xy yz wz yw hs wy).1
  have xz := (h.front hx vy hz vw xy yz wz yw wy).1
  have xt := (h.wing ht vw hz hx tw wz xz xw.symm hs (h.ori _ _ wx)).1
  obtain ⟨tz,dt⟩ := h.front ht vw hz hx tw wz xz xw.symm (h.ori _ _ wx)
  have eq : t = y := by
    by_contra ne
    have ty : ¬A t y := fun e => h.ori _ _ tw (h.wing ht vy hz vw e yz wz yw hs wy).1
    exact h.ori _ _ xt (h.wing hx vy hz ht xy yz tz (Ne.symm ne) hs ty).1
  subst t
  exact ⟨tw,dt⟩

theorem edge (hy : y ∈ nonSources A B) (hz : z ∈ U) (hw : w ∈ nonSources A B)
    (yz : A y z) (wz : A w z) (yw : y ≠ w) : A y w ∨ A w y := by
  by_cases wy : A w y
  · exact .inr wy
  exact .inl (h.ordered hy hz hw yz wz yw wy).1

theorem parent (hy : y ∈ bendsT A U (nonSources A B)) (hx : x ∈ nonSources A B)
    (xy : A x y) : x ∈ bendsT A U (nonSources A B) := by
  obtain ⟨v,w,hw,z,hz,yw,yz,wz,wy⟩ := mem_filter.mp hy
  have xz := (h.front (mem_filter.mp hx).1 (mem_filter.mp v).1 hz (mem_filter.mp hw).1
    xy yz wz yw wy).1
  exact mem_filter.mpr ⟨hx,y,v,z,hz,h.ori.ne xy,xz,yz,h.ori _ _ xy⟩

theorem single {t : V} (hy : y ∈ bendsT A U (nonSources A B)) (hx : x ∈ nonSources A B)
    (ht : t ∈ nonSources A B) (xy : A x y) (ty : A t y) : x = t := by
  obtain ⟨v,w,hw,z,hz,yw,yz,wz,wy⟩ := mem_filter.mp hy
  have i := (mem_filter.mp v).1
  have out (a) (u : a ∈ nonSources A B) (e : A a y) :=
    (h.front (mem_filter.mp u).1 i hz (mem_filter.mp hw).1 e yz wz yw wy).1
  have deny (a) (ha : a ∈ nonSources A B) (ay : A a y) (b) (hb : b ∈ nonSources A B)
      (by' : A b y) (ab : A a b) : False := by
    have a' := (mem_filter.mp ha).1
    have b' := (mem_filter.mp hb).1
    by_cases hs : 0 < s
    · exact h.ori _ _ ay (h.wing a' b' hz i ab (out b hb by') yz (h.ori.ne by')
        hs (h.ori _ _ by')).1
    have := h.mix
    exact h.ori _ _ by' (h.middle a' i hz b' ay yz (out b hb by') (h.ori.ne ab)
      (h.ori.ne by').symm (by omega) (.inl (by omega))).1
  by_contra ne
  rcases h.edge hx hz ht (out x hx xy) (out t ht ty) ne with e|e
  · exact deny x hx xy t ht ty e
  exact deny t ht ty x hx xy e


theorem paint (low : ∀ i ∈ U \ B, (U.filter (A i)).card ≤ m) : Paint A U (2*m+3) := by
  have := h.mix
  have := h.sum
  apply bendMass h.ori (by omega) h.sub low (R := nonSources A B) rfl
    (T := bendsT A U (nonSources A B)) rfl
  · intro y v
    obtain ⟨hy,w,hw,z,hz,yw,yz,wz,wy⟩ := mem_filter.mp v
    exact (h.ordered hy hz hw yz wz yw wy).2.le
  · intro y v x u w t
    exact h.single v (mem_filter.mp u).1 (mem_filter.mp t).1
  intro x u y v w _ xy _
  obtain ⟨hx,miss⟩ := mem_sdiff.mp u
  exact (miss (h.parent v hx xy)).elim

end Collision

/-- A nonempty initial block and at least two other requests suffice
for the one-sided bound when the sink carries no outgoing request. -/
theorem bendMixed (o : Asym A) (hp : 0 < p) (mix : 2 ≤ q+s)
    (miss : ¬BendOut A U false p q 0 s) : Paint A U (2*(p+q+s)+3) := by
  let B := U.filter (fun i => p+q+s+1 ≤ (U.filter (A i)).card)
  have h : Collision A U B p q s (p+q+s) :=
    ⟨o,hp,mix,rfl,miss,filter_subset _ _,fun _ u => (mem_filter.mp u).2⟩
  apply h.paint
  intro i u
  obtain ⟨v,t⟩ := mem_sdiff.mp u
  by_contra! b
  exact t (mem_filter.mpr ⟨v,b⟩)

theorem bendMixedSpine (o : Asym A) (hp : 0 < p) (mix : 2 ≤ q+s)
    (back : BackCheap a b c d) (high : ¬Paint A S (2*(p+q+s+(a+b+c+d))+5)) :
    BendRealized A S p q 0 s a b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  exact bendLayer o (fun _ => bendMixed o hp mix) (fun _ => backBudget rev back)
    (by omega) (fun e => high (e.mono Subset.rfl (by omega)))

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K : Finset V} {m : ℕ}
theorem middleSharp (o : Asym A) (hm : 1 ≤ m) (miss : ¬BendOut A U false 0 m 0 0) :
    Paint A U (2*m+3) := by
  let F := U.filter (fun y => ∀ x ∈ U, ¬A x y)
  have col : Paint A F 1 :=
    ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ u _ v e =>
      ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim⟩
  rw [show 2*m+3 = 1+(2*m+2) by omega]
  apply splitColors col
  by_contra bad
  obtain ⟨K,s,high,deg⟩ := colorCore o bad
  have sub : K ⊆ U := s.trans sdiff_subset
  have live : K.Nonempty := by
    by_contra! j
    subst K; exact high clear
  let H := fun x => m+2 ≤ (K.filter (A x)).card
  have parent (y) (v : y ∈ K) : ∃ x ∈ U, A x y := by
    by_contra! e
    exact (mem_sdiff.mp (s v)).2 (mem_filter.mpr ⟨sub v,e⟩)
  have second {x y z w} (u : x ∈ U) (v : y ∈ K) (i : z ∈ K) (l : w ∈ K)
      (xy : A x y) (yz : A y z) (wz : A w z) (h : H y) (d : y ≠ w) : x = w := by
    unfold H at h
    have := card_le_card (filter_subset_filter (A y) sub)
    by_contra e
    have := (middleCut o miss u (sub v) (sub i) (sub l) xy yz wz e d (by omega)).2
    omega
  let L := K.filter fun y => (K.filter (flip A y)).card ≤ 1 ∧ ∃ x ∈ K, H x ∧ A x y
  have large (y) (v : y ∈ K) (h : (K.filter (flip A y)).card ≤ 1) : H y := by
    have t := deg y v
    unfold bothDeg at t
    unfold H
    omega
  have closeL {x y} (u : x ∈ K) (v : y ∈ K) (a : H x) (b : H y) (xy : A x y) :
      K.filter (A y) ⊆ L := by
    intro z j
    obtain ⟨i,yz⟩ := mem_filter.mp j
    refine mem_filter.mpr ⟨i,?_,y,v,b,yz⟩
    have inc : K.filter (flip A z) ⊆ {y} := by
      intro w l
      obtain ⟨t,wz⟩ := mem_filter.mp l
      by_contra e
      have d := second (sub u) v i t xy yz wz b (fun f => e (mem_singleton.mpr f.symm))
      subst w
      obtain ⟨p,k,px⟩ := parent x u
      have eq := second k u i v px wz yz a (o.ne xy)
      subst p
      exact o x y xy px
    simpa using card_le_card inc
  have empty : L = ∅ := by
    by_contra! ne
    have extra (x) (j : x ∈ L) : (L.filter (flip A x)).card < (L.filter (A x)).card := by
      obtain ⟨u,t,y,v,a,yx⟩ := mem_filter.mp j
      have h := large x u t
      have inc : K.filter (A x) ⊆ L.filter (A x) := fun z i =>
        mem_filter.mpr ⟨closeL v u a h yx i,(mem_filter.mp i).2⟩
      have := card_le_card inc
      have ls : L ⊆ K := filter_subset _ _
      have := card_le_card (filter_subset_filter (flip A x) ls)
      unfold H at h
      omega
    have h : arcs (flip A) L L < arcs A L L := sum_lt_sum_of_nonempty ne extra
    exact (reverseCount A L L).symm.not_lt h
  have noEdge {x y} (u : x ∈ K) (v : y ∈ K) (a : H x) (b : H y) (xy : A x y) : False := by
    have inc := closeL u v a b xy
    rw [empty] at inc
    have := card_le_card inc
    rw [card_empty] at this
    unfold H at b
    omega
  have bound (y) (v : y ∈ K) : (K.filter (A y)).card ≤ m+1 := by
    by_contra! h
    have b : H y := h
    obtain ⟨x,u,xy⟩ := parent y v
    have hit {z} (j : z ∈ K.filter (A y)) : x ∈ K ∧ A x z := by
      obtain ⟨i,yz⟩ := mem_filter.mp j
      obtain ⟨w,l,d⟩ := exists_mem_notMem_of_card_lt_card
        (show ({y} : Finset V).card < (K.filter (flip A z)).card by
          rw [card_singleton]
          exact lt_of_not_ge fun t => noEdge v i b (large z i t) yz)
      obtain ⟨t,wz⟩ := mem_filter.mp l
      rw [second u v i t xy yz wz b (fun e => d (mem_singleton.mpr e.symm))]
      exact ⟨t,wz⟩
    obtain ⟨z,i⟩ := card_pos.mp (show 0 < (K.filter (A y)).card by omega)
    have inc : K.filter (A y) ⊆ K.filter (A x) := fun _ j =>
      mem_filter.mpr ⟨(mem_filter.mp j).1,(hit j).2⟩
    exact noEdge (hit i).1 v (le_trans b (card_le_card inc)) b xy

  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x :=
    le_trans (by have := bound x u; omega) (deg x u)
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,bothMass]; rfl)
  have reg (x) (u : x ∈ K) :
      (K.filter (A x)).card = m+1 ∧ (K.filter (flip A x)).card = m+1 := by
    have := bound x u
    have h := eq x u
    have g := deg x u
    unfold bothDeg at g h
    omega
  have close (z) (i : z ∈ K) (y) (v : y ∈ K) (yz : A y z) :
      K.filter (flip A z) = insert y ((K.filter (A y)).erase z) := by
    have inc : K.filter (flip A z) ⊆ insert y ((K.filter (A y)).erase z) := by
      intro w j
      obtain ⟨l,wz⟩ := mem_filter.mp j
      by_cases d : w = y
      · exact mem_insert.mpr (.inl d)
      obtain ⟨x,h,r⟩ := exists_mem_notMem_of_card_lt_card
        (show ({w} : Finset V).card < (K.filter (flip A y)).card by rw [card_singleton,(reg y v).2]; omega)
      have b := card_le_card (filter_subset_filter (A y) sub)
      have := (reg y v).1
      have yw := (middleCut o miss (sub (mem_filter.mp h).1) (sub v) (sub i) (sub l)
        (mem_filter.mp h).2 yz wz (fun e => r (by simp [e])) (Ne.symm d) (by omega)).1
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨o.ne (show A w z from wz),mem_filter.mpr ⟨l,yw⟩⟩))
    apply eq_of_subset_of_card_le inc
    apply (card_insert_le _ _).trans
    rw [card_erase_of_mem (mem_filter.mpr ⟨i,yz⟩),(reg y v).1,(reg z i).2]
    omega
  obtain ⟨y,v⟩ := live
  obtain ⟨z,i,w,j,d⟩ := doublePick (B := K.filter (A y)) (by rw [(reg y v).1]; omega)
  have e : w ∈ K.filter (flip A z) := by
    rw [close z (mem_filter.mp i).1 y v (mem_filter.mp i).2]
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨d,j⟩))
  have f : z ∈ K.filter (flip A w) := by
    rw [close w (mem_filter.mp j).1 y v (mem_filter.mp j).2]
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨d.symm,i⟩))
  exact o w z (mem_filter.mp e).2 (mem_filter.mp f).2
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K : Finset V} {m : ℕ}
theorem wingCut (o : Asym A) (miss : ¬BendOut A U false 0 0 0 m)
    {x y z w} (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (d : y ≠ w) (e : x ≠ w)
    (h : m+1 ≤ (U.filter (A w)).card) :
    (U.filter (A w)).card ≤ m+2 ∧ (¬ A w y → A w x ∧ (U.filter (A w)).card = m+1) := by
  have small : (U.filter (A w) \ {x,y,z,w}).card < m := by
    by_contra! g
    obtain ⟨T,s,t⟩ := exists_subset_card_eq g
    exact miss ⟨x,u,y,v,z,i,w,l,xy,yz,wz,e,d,∅,∅,∅,T,empty_subset _,empty_subset _,empty_subset _,s,
      rfl,rfl,rfl,t,by simp [t]⟩
  constructor
  · by_contra! big
    apply small.not_ge
    apply quadRoom (T := {x,y,z})
    · have := card_insert_le x {y,z}
      have := card_insert_le y {z}
      rw [card_singleton] at this
      omega
    intro t j f
    simp only [mem_insert,mem_singleton] at j ⊢
    rcases j with b|b|b|rfl
    · exact .inl b
    · exact .inr (.inl b)
    · exact .inr (.inr b)
    exact (o.ne f rfl).elim
  intro a
  have ub : (U.filter (A w)).card ≤ m+1 := by
    by_contra! big
    apply small.not_ge
    apply quadRoom (T := {x,z})
    · have := card_insert_le x {z}
      rw [card_singleton] at this
      omega
    intro t j f
    simp only [mem_insert,mem_singleton] at j ⊢
    rcases j with b|rfl|b|rfl
    · exact .inl b
    · exact (a f).elim
    · exact .inr b
    exact (o.ne f rfl).elim
  refine ⟨?_,by omega⟩
  by_contra b
  apply small.not_ge
  apply quadRoom (T := {z}) (by rw [card_singleton]; omega)
  intro t j f
  simp only [mem_insert,mem_singleton] at j ⊢
  rcases j with rfl|rfl|rfl|rfl
  · exact (b f).elim
  · exact (a f).elim
  · rfl
  exact (o.ne f rfl).elim

theorem wingMany (o : Asym A) (hm : 2 ≤ m) (miss : ¬BendOut A U false 0 0 0 m) :
    Paint A U (2*m+3) := by
  let F := U.filter (fun y => ∀ x ∈ U, ¬A x y)
  have col : Paint A F 1 :=
    ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ u _ v e =>
      ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim⟩
  rw [show 2*m+3 = 1+(2*m+2) by omega]
  apply splitColors col
  by_contra bad
  obtain ⟨K,s,high,deg⟩ := colorCore o bad
  have sub : K ⊆ U := s.trans sdiff_subset
  have live : K.Nonempty := by
    by_contra! j
    subst K; exact high clear
  have parent (y) (v : y ∈ K) : ∃ x ∈ U, A x y := by
    by_contra! e
    exact (mem_sdiff.mp (s v)).2 (mem_filter.mpr ⟨sub v,e⟩)
  have force {y z w} (v : y ∈ K) (i : z ∈ K) (l : w ∈ K)
      (yz : A y z) (wz : A w z) (d : y ≠ w) (h : m+2 ≤ (U.filter (A w)).card) : A w y := by
    by_contra e
    obtain ⟨x,u,xy⟩ := parent y v
    have := ((wingCut o miss u (sub v) (sub i) (sub l) xy yz wz d
      (fun t => e (t ▸ xy)) (by omega)).2 e).2
    omega
  have lower {y z w} (v : y ∈ K) (i : z ∈ K) (l : w ∈ K)
      (yz : A y z) (wz : A w z) (d : y ≠ w) (h : m+2 ≤ (U.filter (A w)).card) :
      m+1 ≤ (K.filter (flip A y)).card := by
    have g : (U.filter (A y)).card < m+2 :=
      lt_of_not_ge fun f => o _ _ (force v i l yz wz d h) (force l i v wz yz d.symm f)
    have := card_le_card (filter_subset_filter (A y) sub)
    have a := deg y v
    unfold bothDeg at a
    omega
  have maxD (w) (l : w ∈ K) : (K.filter (A w)).card ≤ m+2 := by
    by_contra! h
    have hi := card_le_card (filter_subset_filter (A w) sub)
    obtain ⟨z,j⟩ := card_pos.mp (show 0 < (K.filter (A w)).card by omega)
    let L := K.filter fun t => (K.filter (flip A t)).card ≤ 1
    have push {a} (b : a ∈ K) (g : m+3 ≤ (U.filter (A a)).card) : K.filter (A a) ⊆ L := by
      intro t r
      obtain ⟨k,at'⟩ := mem_filter.mp r
      refine mem_filter.mpr ⟨k,?_⟩
      have inc : K.filter (flip A t) ⊆ {a} := by
        intro y n
        obtain ⟨v,yt⟩ := mem_filter.mp n
        by_contra e
        have d : y ≠ a := fun q => e (mem_singleton.mpr q)
        have := lower v k b yt at' d (by omega)
        obtain ⟨x,u,f⟩ := exists_mem_notMem_of_card_lt_card
          (show ({a} : Finset V).card < (K.filter (flip A y)).card by rw [card_singleton]; omega)
        have := (wingCut o miss (sub (mem_filter.mp u).1) (sub v) (sub k) (sub b)
          (mem_filter.mp u).2 yt at' d (fun q => f (mem_singleton.mpr q)) (by omega)).1
        omega
      simpa using card_le_card inc
    have extra (x) (r : x ∈ L) : (L.filter (flip A x)).card < (L.filter (A x)).card := by
      obtain ⟨u,t⟩ := mem_filter.mp r
      have e := deg x u
      unfold bothDeg at e
      have := card_le_card (filter_subset_filter (A x) sub)
      have inc : K.filter (A x) ⊆ L.filter (A x) := fun y n =>
        mem_filter.mpr ⟨push u (by omega) n,(mem_filter.mp n).2⟩
      have := card_le_card inc
      have ls : L ⊆ K := filter_subset _ _
      have := card_le_card (filter_subset_filter (flip A x) ls)
      omega
    have a : arcs (flip A) L L < arcs A L L :=
      sum_lt_sum_of_nonempty ⟨z,push l (by omega) j⟩ extra
    exact (reverseCount A L L).symm.not_lt a

  have bound (w) (l : w ∈ K) : (K.filter (A w)).card ≤ m+1 := by
    by_contra! h
    have := card_le_card (filter_subset_filter (A w) sub)
    have hi : m+2 ≤ (U.filter (A w)).card := by omega
    let L := K.filter (A w)
    have extra (y) (j : y ∈ L) : (L.filter (A y)).card < (L.filter (flip A y)).card := by
      obtain ⟨v,wy⟩ := mem_filter.mp j
      have inc : K.filter (flip A y) ⊆ insert w (L.filter (flip A y)) := by
        intro x k
        obtain ⟨u,xy⟩ := mem_filter.mp k
        by_cases e : x = w
        · exact mem_insert.mpr (.inl e)
        exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨u,force u v l xy wy e hi⟩,xy⟩))
      have := card_le_card inc
      have := card_insert_le w (L.filter (flip A y))
      have e := deg y v
      unfold bothDeg at e
      have := maxD y v
      by_cases a : (L.filter (A y)).card = 0
      · omega
      obtain ⟨z,r⟩ := card_pos.mp (Nat.pos_of_ne_zero a)
      obtain ⟨k,yz⟩ := mem_filter.mp r
      obtain ⟨i,wz⟩ := mem_filter.mp k
      have := lower v i l yz wz (o.ne wy).symm hi
      have inc' : L.filter (A y) ⊆ L.erase y := by
        intro x t
        exact mem_erase.mpr ⟨(o.ne (mem_filter.mp t).2).symm,(mem_filter.mp t).1⟩
      have g := card_le_card inc'
      rw [card_erase_of_mem j] at g
      have c : L.card ≤ m+2 := maxD w l
      have forbid : ∀ x ∈ L.filter (A y), x ∉ L.filter (flip A y) :=
        fun x t b => o y x (mem_filter.mp t).2 (mem_filter.mp b).2
      have d := card_union_of_disjoint (disjoint_left.mpr forbid)
      have e' := card_le_card (union_subset inc' (show L.filter (flip A y) ⊆ L.erase y from
        fun _ t => mem_erase.mpr ⟨o.ne (show A _ y from (mem_filter.mp t).2),(mem_filter.mp t).1⟩))
      rw [d,card_erase_of_mem j] at e'
      omega
    have ne : L.Nonempty := card_pos.mp (show 0 < (K.filter (A w)).card by omega)
    have a : arcs A L L < arcs (flip A) L L := sum_lt_sum_of_nonempty ne extra
    exact (reverseCount A L L).not_lt a

  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x :=
    le_trans (by have := bound x u; omega) (deg x u)
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,bothMass]; rfl)
  have reg (x) (u : x ∈ K) :
      (K.filter (A x)).card = m+1 ∧ (K.filter (flip A x)).card = m+1 := by
    have := bound x u
    have h := eq x u
    have g := deg x u
    unfold bothDeg at g h
    omega
  obtain ⟨z,i⟩ := live
  obtain ⟨a,u,b,v,d⟩ := doublePick (B := K.filter (flip A z)) (by rw [(reg z i).2]; omega)
  have fail {y w} (j : y ∈ K.filter (flip A z)) (k : w ∈ K.filter (flip A z))
      (e : y ≠ w) (g : ¬A w y) : False := by
    obtain ⟨vy,yz⟩ := mem_filter.mp j
    obtain ⟨lw,wz⟩ := mem_filter.mp k
    have := card_le_card (filter_subset_filter (A w) sub)
    have := (reg w lw).1
    have inc : K.filter (flip A y) ⊆ (K.filter (A w)).erase z := by
      intro x r
      obtain ⟨t,xy⟩ := mem_filter.mp r
      have h := ((wingCut o miss (sub t) (sub vy) (sub i) (sub lw) xy yz wz e
        (fun f => g (f ▸ xy)) (by omega)).2 g).1
      exact mem_erase.mpr ⟨fun f => o y z yz (f ▸ xy),mem_filter.mpr ⟨t,h⟩⟩
    have h := card_le_card inc
    rw [(reg y vy).2,card_erase_of_mem (mem_filter.mpr ⟨i,wz⟩),(reg w lw).1] at h
    omega
  by_cases h : A b a
  · exact fail v u d (o _ _ h)
  exact fail u v d.symm h

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K B : Finset V} {m q s : ℕ}

theorem wingPair (o : Asym A) (hq : 0 < q) (hs : 0 < s) (sum : q+s = m)
    (miss : ¬BendOut A U false 0 q 0 s)
    {x y z w} (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (d : y ≠ w) (g : ¬A w y)
    (a : m+1 ≤ (U.filter (A y)).card) (b : m+1 ≤ (U.filter (A w)).card) :
    A y w ∧ A w x ∧ (U.filter (A y)).card = m+1 ∧
      U.filter (A y) \ {x,y,z,w} = U.filter (A w) \ {x,y,z,w} := by
  have e : x ≠ w := fun f => g (f ▸ xy)
  let Y := U.filter (A y) \ {x,y,z,w}
  let W := U.filter (A w) \ {x,y,z,w}
  have cy := (endSpace (y := x) (z := z) (w := w) o a).2 (.inr (.inl (o _ _ xy)))
  rw [insert_comm y x] at cy
  have cw := (endSpace (y := x) (z := y) (w := z) o b).2 (.inr (.inr (.inl g)))
  rw [insert_comm w x,insert_comm w y,show ({w,z} : Finset V) = {z,w} by rw [pair_comm]] at cw
  change m ≤ Y.card + 1 at cy
  change m ≤ W.card + 1 at cw
  have deny (h : Blocks Y W (∅ : Finset V) q s 0) : False := by
    obtain ⟨Q,T,R,j,k,_,r,t,f,size⟩ := h
    rw [card_eq_zero.mp f,union_empty] at size
    exact miss ⟨x,u,y,v,z,i,w,l,xy,yz,wz,e,d,∅,Q,∅,T,empty_subset _,j,empty_subset _,k,
      rfl,r,rfl,t,by simpa using size⟩
  have yl : Y.card < m := lt_of_not_ge fun f => deny (Blocks.greedy (by omega) (by omega) (by simp))
  have wl : W.card < m := by
    by_contra! f
    have h : Blocks W Y (∅ : Finset V) s q 0 := Blocks.greedy (by omega) (by omega) (by simp)
    exact deny h.swapXZ.rotate
  have yw : A y w := by
    by_contra j
    apply yl.not_ge
    apply quadRoom (T := {z}) (by rw [card_singleton]; omega)
    intro t k f
    simp only [mem_insert,mem_singleton] at k ⊢
    rcases k with rfl|rfl|r|rfl
    · exact (o _ _ xy f).elim
    · exact (o.ne f rfl).elim
    · exact r
    exact (j f).elim
  have wx : A w x := by
    by_contra j
    apply wl.not_ge
    apply quadRoom (T := {z}) (by rw [card_singleton]; omega)
    intro t k f
    simp only [mem_insert,mem_singleton] at k ⊢
    rcases k with rfl|rfl|r|rfl
    · exact (j f).elim
    · exact (g f).elim
    · exact r
    exact (o.ne f rfl).elim
  refine ⟨yw,wx,?_,?_⟩
  · by_contra j
    apply yl.not_ge
    apply quadRoom (T := {z,w})
    · have := card_insert_le z {w}
      rw [card_singleton] at this
      omega
    intro t k f
    simp only [mem_insert,mem_singleton] at k ⊢
    rcases k with rfl|rfl|r|r
    · exact (o _ _ xy f).elim
    · exact (o.ne f rfl).elim
    · exact .inl r
    exact .inr r
  symm
  apply eq_of_subset_of_card_le _ (show Y.card ≤ W.card by omega)
  intro t j
  by_contra n
  have h : Blocks W Y W 0 q s := Blocks.reserve (by omega) (by omega) (by omega) hs j n
  obtain ⟨P,Q,T,_,k,r,f,c,b',size⟩ := h
  rw [card_eq_zero.mp f,empty_union] at size
  exact deny ⟨Q,T,∅,k,r,empty_subset _,c,b',rfl,by rw [union_empty]; omega⟩
end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U B : Finset V} {m q s : ℕ}

theorem pairParents (o : Asym A) (hq : 0 < q) (hs : 0 < s) (sum : q+s = m)
    (miss : ¬BendOut A U false 0 q 0 s)
    {x y z w} (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (d : y ≠ w) (g : ¬A w y)
    (a : m+1 ≤ (U.filter (A y)).card) (b : m+1 ≤ (U.filter (A w)).card) :
    A w x ∧ (U.filter (A y)).card = m+1 ∧
    (∀ t ∈ U, A t y → t = x) ∧ (∀ t ∈ U, A t w → t = y) := by
  obtain ⟨yw,wx,c,eq⟩ := wingPair o hq hs sum miss u v i l xy yz wz d g a b
  refine ⟨wx,c,?_,?_⟩
  · intro t k ty
    by_contra ne
    have e := (wingPair o hq hs sum miss k v i l ty yz wz d g a b).2.2.2
    have j : x ∈ U.filter (A w) \ {t,y,z,w} := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨u,wx⟩,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨Ne.symm ne,o.ne xy,fun f => o y z yz (f ▸ xy),(o.ne wx).symm⟩
    rw [← e] at j
    exact o _ _ xy (mem_filter.mp (mem_sdiff.mp j).1).2
  intro t k tw
  by_contra ne
  have yt : ¬ A y t := by
    intro h
    have j : t ∈ U.filter (A y) \ {x,y,z,w} := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨k,h⟩,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun f => o w x wx (f ▸ tw),ne,fun f => o w z wz (f ▸ tw),o.ne tw⟩
    rw [eq] at j
    exact o _ _ tw (mem_filter.mp (mem_sdiff.mp j).1).2
  have hi : m ≤ (U.filter (A w) \ {t,w,z,y}).card := by
    apply quadRoom (T := {z}) (by rw [card_singleton]; omega)
    intro j r f
    simp only [mem_insert,mem_singleton] at r ⊢
    rcases r with rfl|rfl|r|rfl
    · exact (o _ _ tw f).elim
    · exact (o.ne f rfl).elim
    · exact r
    exact (g f).elim
  have hy := (endSpace (y := t) (z := w) (w := z) o a).2 (.inr (.inl yt))
  rw [insert_comm y t,insert_comm y w,show ({y,z} : Finset V) = {z,y} by rw [pair_comm]] at hy
  obtain ⟨T,k',h⟩ := exists_subset_card_eq (show s ≤ (U.filter (A y) \ {t,w,z,y}).card by omega)
  obtain ⟨Q,j,f,r⟩ := selectBlock (U.filter (A w) \ {t,w,z,y}) T q (by omega)
  exact miss ⟨t,k,w,l,z,i,y,v,tw,wz,yz,ne,d.symm,∅,Q,∅,T,empty_subset _,j,empty_subset _,k',
    rfl,f,rfl,h,by simp only [empty_union,union_empty,union_comm Q T]; omega⟩

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U : Finset V} {q s : ℕ}

theorem pairMass (o : Asym A) (hq : 0 < q) (hs : 0 < s)
    (miss : ¬BendOut A U false 0 q 0 s) : Paint A U (2*(q+s)+3) := by
  let m := q+s
  let B := U.filter fun x => m+1 ≤ (U.filter (A x)).card
  let R := nonSources A B
  let T := bendsT A U R
  have sub : B ⊆ U := filter_subset _ _
  have rb : R ⊆ B := filter_subset _ _
  have tr : T ⊆ R := filter_subset _ _
  have big (x) (u : x ∈ B) : m+1 ≤ (U.filter (A x)).card := (mem_filter.mp u).2
  have low (x) (u : x ∈ U \ B) : (U.filter (A x)).card ≤ m := by
    by_contra! k
    exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,k⟩)
  have info (y) (v : y ∈ T) :
      (U.filter (A y)).card = m+1 ∧
      (∀ x ∈ U, ∀ t ∈ U, A x y → A t y → x = t) ∧
      ∃ w ∈ R, (∀ x ∈ U, A x y → A w x) ∧ (∀ t ∈ U, A t w → t = y) := by
    obtain ⟨j,w,l,z,i,d,yz,wz,g⟩ := mem_filter.mp v
    obtain ⟨b,x,u,xy⟩ := mem_filter.mp j
    obtain ⟨wx,c,f,k⟩ := pairParents o hq hs rfl miss (sub u) (sub b) i (sub (rb l))
      xy yz wz d g (big y b) (big w (rb l))
    exact ⟨c,fun _ r _ t a e => (f _ r a).trans (f _ t e).symm,w,l,
      fun _ r a => (f _ r a).symm ▸ wx,k⟩
  refine bendMass (R := R) (T := T) o (by omega) sub low rfl rfl
    (fun y v => (info y v).1.le) (fun y v x u w l => (info y v).2.1 x (sub (rb (tr u)))
      w (sub (rb (tr l)))) ?_
  intro x j y v t k xy xt
  have u := sub (rb (mem_sdiff.mp j).1)
  obtain ⟨w,l,r,a⟩ := (info y v).2.2
  obtain ⟨h,b,f,e⟩ := (info t k).2.2
  have wx := r x u xy
  have hx := f x u xt
  by_cases d : w = h
  · subst h
    obtain ⟨p,c,ph⟩ := (mem_filter.mp l).2
    exact (a p (sub c) ph).symm.trans (e p (sub c) ph)
  have g : ¬ A h w := fun z => o x y xy (a h (sub (rb b)) z ▸ hx)
  obtain ⟨p,c,ph⟩ := (mem_filter.mp l).2
  have wh := (wingPair o hq hs rfl miss (sub c) (sub (rb l)) u (sub (rb b)) ph wx hx d g
    (big w (rb l)) (big h (rb b))).1
  exact (o x t xt (e w (sub (rb l)) wh ▸ wx)).elim
end ChainStar



namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d : ℕ}

theorem bendOuter (o : Asym A) (mix : 2 ≤ q+s ∨ (p = 0 ∧ 0 < q))
    (miss : ¬BendOut A U false p q 0 s) : Paint A U (2*(p+q+s)+3) := by
  by_cases e : p = 0
  · subst p
    by_cases g : s = 0
    · subst s
      exact (middleSharp o (by omega) miss).mono Subset.rfl (by omega)
    by_cases k : q = 0
    · subst q
      exact (wingMany o (by omega) miss).mono Subset.rfl (by omega)
    exact (pairMass o (by omega) (by omega) miss).mono Subset.rfl (by omega)
  exact bendMixed o (by omega) (by omega) miss

def BendKnownB (p q r s a b c d : ℕ) : Prop :=
  BendKnown p q r s a b c d ∨
    ((2 ≤ q+s ∨ (p = 0 ∧ 0 < q)) ∧ BackCheap a b c d)

theorem bendNext (o : Asym A) (p q r s a b c d : ℕ) (ok : BendKnownB p q r s a b c d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  rcases ok with h|⟨mix,back⟩
  · exact bendFirst o _ _ _ _ _ _ _ _ h high
  by_cases e : r = 0
  · subst r
    have rev : Asym (flip A) := fun i j => o j i
    exact bendLayer o (fun _ => bendOuter o mix) (fun _ => backBudget rev back) (by omega) high
  exact bendFirst o _ _ _ _ _ _ _ _ (.inl (by omega)) high

end ChainStar



namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {K U : Finset V} {m : ℕ} {x y z w : V}

theorem pureFrontCut (o : Asym A) (miss : ¬BendOut A K false m 0 0 0)
    (u : x ∈ K) (v : y ∈ K) (i : z ∈ K) (l : w ∈ K) (xy : A x y) (yz : A y z)
    (wz : A w z) (e : x ≠ w) (d : y ≠ w) (a : m+2 ≤ (K.filter (A x)).card) :
    A x z ∧ A x w ∧ (K.filter (A x)).card = m+2 := by
  have no : ¬((K.filter (A x)).card > m+2 ∨ ¬A x y ∨ ¬A x z ∨ ¬A x w) := by
    intro h
    have room := (endSpace (m := m+1) o a).2 h
    exact miss (zeroSink u v i l xy yz wz e d (Blocks.greedy (by omega) (by omega) (by omega)))
  push Not at no
  exact ⟨no.2.2.1,no.2.2.2,by omega⟩

/-- A marked high parent sends every grandchild into a low indegree class.
An unmarked high parent has minimum high outdegree, with private
grandchildren whenever its own neighborhood is left. -/
theorem frontDescent (o : Asym A) (hm : 0 < m) (deg : ∀ x ∈ K, 2*m+3 ≤ bothDeg A K x)
    (M : V → Prop)
    (tight : ∀ x ∈ K, ¬ M x → (K.filter (A x)).card ≤ m+2)
    (rule : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, A x y → A y z →
      m+2 ≤ (K.filter (A x)).card → m+2 ≤ (K.filter (A y)).card →
      (M x → (K.filter (flip A z)).card ≤ 2) ∧
      ((K.filter (flip A z)).card ≤ 1 ∨ M x ∧ M y ∨ A x z)) :
    ∀ x ∈ K, ∀ y ∈ K, m+2 ≤ (K.filter (A x)).card →
      m+2 ≤ (K.filter (A y)).card → ¬A x y := by
  let H := fun x => m+2 ≤ (K.filter (A x)).card
  let P := K.filter fun y =>
    ((K.filter (flip A y)).card ≤ 1 ∧ ∃ x ∈ K, H x ∧ A x y) ∨
    ((K.filter (flip A y)).card ≤ 2 ∧ ∃ x ∈ K, M x ∧ H x ∧ A x y)
  have sub : P ⊆ K := filter_subset _ _
  have out {x y} (u : x ∈ K) (v : y ∈ K) (a : H x) (b : H y) (xy : A x y) :
      (M x → (K.filter (A y)).card ≤ (P.filter (A y)).card) ∧
      (¬ M x → (K.filter (A y)).card ≤ (P.filter (A y)).card + (m+1)) := by
    constructor
    · intro g
      apply card_le_card
      intro z j
      obtain ⟨i,yz⟩ := mem_filter.mp j
      obtain ⟨cap,alt⟩ := rule x u y v z i xy yz a b
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨i,?_⟩,yz⟩
      rcases alt with t|⟨_,my⟩|xz
      · exact .inl ⟨t,y,v,b,yz⟩
      · exact .inr ⟨cap g,y,v,my,b,yz⟩
      exact .inr ⟨cap g,x,u,g,a,xz⟩
    intro g
    have inc : K.filter (A y) ⊆ P.filter (A y) ∪ (K.filter (A x)).erase y := by
      intro z j
      obtain ⟨i,yz⟩ := mem_filter.mp j
      by_cases xz : A x z
      · exact mem_union.mpr (.inr (mem_erase.mpr ⟨(o.ne yz).symm,mem_filter.mpr ⟨i,xz⟩⟩))
      have t := (rule x u y v z i xy yz a b).2.resolve_right
        (fun h => (h.elim (fun k => g k.1) xz))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨i,.inl ⟨t,y,v,b,yz⟩⟩,yz⟩))
    have t := (card_le_card inc).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_filter.mpr ⟨v,xy⟩)] at t
    have := tight x u g
    omega
  have empty : P = ∅ := by
    by_contra! ne
    have more (y) (j : y ∈ P) : (P.filter (flip A y)).card < (P.filter (A y)).card := by
      obtain ⟨v,alt⟩ := mem_filter.mp j
      have e := deg y v
      unfold bothDeg at e
      have := card_le_card (filter_subset_filter (flip A y) sub)
      rcases alt with ⟨t,x,u,a,xy⟩|⟨t,x,u,g,a,xy⟩
      · have h := out u v a (by unfold H; omega) xy
        by_cases g : M x
        · have := h.1 g
          omega
        have := h.2 g
        omega
      have := (out u v a (by unfold H; omega) xy).1 g
      omega
    have h : arcs (flip A) P P < arcs A P P := sum_lt_sum_of_nonempty ne more
    exact (reverseCount A P P).symm.not_lt h
  intro x u y v a b xy
  have h := out u v a b xy
  rw [empty,filter_empty,card_empty] at h
  by_cases g : M x
  · have := h.1 g
    omega
  have := h.2 g
  omega

theorem pureFrontIndependent (o : Asym A) (hm : 0 < m)
    (miss : ¬BendOut A K false m 0 0 0) (deg : ∀ x ∈ K, 2*m+3 ≤ bothDeg A K x) :
    ∀ x ∈ K, ∀ y ∈ K, m+2 ≤ (K.filter (A x)).card →
      m+2 ≤ (K.filter (A y)).card → ¬A x y := by
  apply frontDescent o hm deg (fun x => m+3 ≤ (K.filter (A x)).card) (by intros; omega)
  intro x u y v z i xy yz a _
  have cut {w} (j : w ∈ K.filter (flip A z)) (e : x ≠ w) (d : y ≠ w) :=
    pureFrontCut o miss u v i (mem_filter.mp j).1 xy yz (mem_filter.mp j).2 e d a
  constructor
  · intro g
    have inc : K.filter (flip A z) ⊆ {x,y} := by
      intro w j
      simp only [mem_insert,mem_singleton]
      by_contra! h
      have := (cut j h.1.symm h.2.symm).2.2
      omega
    have := card_insert_le x {y}
    rw [card_singleton] at this
    exact (card_le_card inc).trans this
  by_cases xz : A x z
  · exact .inr (.inr xz)
  have inc : K.filter (flip A z) ⊆ {y} := by
    intro w j
    have e : x ≠ w := fun h => xz (h.symm ▸ (show A w z from (mem_filter.mp j).2))
    by_contra f
    exact xz (cut j e (fun h => f (mem_singleton.mpr h.symm))).1
  left
  simpa using card_le_card inc

theorem middleFrontIndependent (o : Asym A) (hm : 2 ≤ m)
    (miss : ¬BendOut A K false (m-1) 1 0 0) (deg : ∀ x ∈ K, 2*m+3 ≤ bothDeg A K x) :
    ∀ x ∈ K, ∀ y ∈ K, m+2 ≤ (K.filter (A x)).card →
      m+2 ≤ (K.filter (A y)).card → ¬A x y := by
  apply frontDescent o (by omega : 0 < m) deg (fun _ => True) (by simp)
  intro x u y v z i xy yz a b
  refine ⟨fun _ => ?_,.inr (.inl ⟨trivial,trivial⟩)⟩
  have inc : K.filter (flip A z) ⊆ {x,y} := by
    intro w j
    obtain ⟨l,wz⟩ := mem_filter.mp j
    simp only [mem_insert,mem_singleton]
    by_contra! h
    have dx := (endSpace (m := m+1) (y := y) (z := z) (w := w) o a).1
    have dy := (endSpace (m := m+1) (y := x) (z := z) (w := w) o b).2 (.inr (.inl (o _ _ xy)))
    rw [insert_comm y x] at dy
    exact miss (zeroSink u v i l xy yz wz h.1.symm h.2.symm
      (Blocks.greedy (by omega) (by omega) (by omega)).swapXZ.rotate)
  have := card_insert_le x {y}
  rw [card_singleton] at this
  exact (card_le_card inc).trans this

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {K U : Finset V} {w y z : V}

/-- In the minimum-degree core, a parent with three or more
out-neighbors cannot share a child with another vertex. -/
theorem wingPrivate (o : Asym A) (miss : ¬BendOut A U false 0 0 0 1)
    (sub : K ⊆ U) (deg : ∀ x ∈ K, 4 ≤ bothDeg A K x)
    (parent : ∀ x ∈ K, ∃ t ∈ U, A t x)
    (l : w ∈ K) (hi : 3 ≤ (U.filter (A w)).card)
    (i : z ∈ K) (wz : A w z) : K.filter (flip A z) ⊆ {w} := by
  have force {p q r} (u : p ∈ K) (v : q ∈ K) (j : r ∈ K)
      (h : 3 ≤ (U.filter (A p)).card) (pr : A p r) (qr : A q r) (d : q ≠ p) : A p q := by
    by_contra e
    obtain ⟨t,k,tq⟩ := parent q v
    have := ((wingCut o miss k (sub v) (sub j) (sub u) tq qr pr d
      (fun b => e (b ▸ tq)) (by omega)).2 e).2
    omega
  intro y j
  obtain ⟨v,yz⟩ := mem_filter.mp j
  by_contra f
  have d : y ≠ w := fun b => f (mem_singleton.mpr b)
  have wy := force l v i hi wz yz d
  have small : (U.filter (A y)).card < 3 :=
    lt_of_not_ge fun h => o _ _ wy (force v l i h yz wz d.symm)
  have := card_le_card (filter_subset_filter (A y) sub)
  have gy := deg y v
  unfold bothDeg at gy
  obtain ⟨a,k,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w} : Finset V).card < (K.filter (flip A y)).card by rw [card_singleton]; omega)
  obtain ⟨u,ay⟩ := mem_filter.mp k
  have aw : a ≠ w := fun e => ne (mem_singleton.mpr e)
  have wa := force l u v hi wy ay aw
  have cap := (wingCut o miss (sub u) (sub v) (sub i) (sub l) ay yz wz d aw (by omega)).1
  obtain ⟨t,r,tw⟩ := parent w l
  have toT {b c} (vb : b ∈ K) (vc : c ∈ K) (wb : A w b) (wc : A w c) (bc : A b c) :
      A b t ∧ 2 ≤ (U.filter (A b)).card := by
    let D := U.filter (A w)
    have inc : K.filter (flip A b) ⊆ insert w ((D.erase b).erase c) := by
      intro x h
      obtain ⟨s,xb⟩ := mem_filter.mp h
      by_cases e : x = w
      · exact mem_insert.mpr (.inl e)
      have xc : x ≠ c := fun g => o _ _ bc (g ▸ (show A x b from xb))
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨xc,
        mem_erase.mpr ⟨o.ne (show A x b from xb),mem_filter.mpr ⟨sub s,force l s vb hi wb xb e⟩⟩⟩))
    have sz := (card_le_card inc).trans (card_insert_le _ _)
    have cm : c ∈ D.erase b :=
      mem_erase.mpr ⟨(o.ne bc).symm,mem_filter.mpr ⟨sub vc,wc⟩⟩
    have bm : b ∈ D := mem_filter.mpr ⟨sub vb,wb⟩
    rw [card_erase_of_mem cm,card_erase_of_mem bm] at sz
    have dg := deg b vb
    unfold bothDeg at dg
    have := card_le_card (filter_subset_filter (A b) sub)
    have ub : D.card ≤ 3 := cap
    have db : 2 ≤ (U.filter (A b)).card := by omega
    have nt : t ≠ b := fun h => o _ _ wb (h ▸ tw)
    exact ⟨((wingCut o miss r (sub l) (sub vc) (sub vb) tw wc bc (o.ne wb) nt db).2
      (o _ _ wb)).1,db⟩
  obtain ⟨yt,dy⟩ := toT v i wy wz yz
  have at' := (toT u v wa wy ay).1
  have yw := ((wingCut o miss (sub l) (sub u) r (sub v) wa at' yt
    (o.ne (show A a y from ay)) (o.ne wy) dy).2 (o _ _ ay)).1
  exact o _ _ wy yw

theorem wingOne (o : Asym A) (miss : ¬BendOut A U false 0 0 0 1) :
    Paint A U 5 := by
  let F := U.filter (fun y => ∀ x ∈ U, ¬A x y)
  have col : Paint A F 1 :=
    ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ u _ v e =>
      ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim⟩
  rw [show 5 = 1+4 by omega]
  apply splitColors col
  by_contra bad
  obtain ⟨K,s,high,deg⟩ := colorCore o bad
  have sub : K ⊆ U := s.trans sdiff_subset
  have live : K.Nonempty := by
    by_contra! j
    subst K; exact high clear
  have parent (y) (v : y ∈ K) : ∃ x ∈ U, A x y := by
    by_contra! e
    exact (mem_sdiff.mp (s v)).2 (mem_filter.mpr ⟨sub v,e⟩)

  let H := K.filter fun w => 3 ≤ (K.filter (A w)).card
  have close {w} (h : w ∈ H) : K.filter (A w) ⊆ H := by
    obtain ⟨l,hi⟩ := mem_filter.mp h
    intro z j
    obtain ⟨i,wz⟩ := mem_filter.mp j
    have b := hi.trans (card_le_card (filter_subset_filter (A w) sub))
    have d := card_le_card (wingPrivate o miss sub deg parent l b i wz)
    rw [card_singleton] at d
    have e := deg z i
    unfold bothDeg at e
    exact mem_filter.mpr ⟨i,by omega⟩
  have bound (w) (l : w ∈ K) : (K.filter (A w)).card ≤ 2 := by
    by_contra! h
    have ne : H.Nonempty := ⟨w,mem_filter.mpr ⟨l,h⟩⟩
    have extra (x) (j : x ∈ H) : (H.filter (flip A x)).card < (H.filter (A x)).card := by
      have inc : K.filter (A x) ⊆ H.filter (A x) := fun _ r =>
        mem_filter.mpr ⟨close j r,(mem_filter.mp r).2⟩
      have hk : H ⊆ K := filter_subset _ _
      have := card_le_card inc
      have := card_le_card (filter_subset_filter (flip A x) hk)
      have ⟨u,a⟩ := mem_filter.mp j
      by_cases g : H.filter (flip A x) = ∅
      · rw [g,card_empty]
        omega
      obtain ⟨y,b⟩ := nonempty_iff_ne_empty.mpr g
      obtain ⟨k,yx⟩ := mem_filter.mp b
      obtain ⟨v,c⟩ := mem_filter.mp k
      have d := c.trans (card_le_card (filter_subset_filter (A y) sub))
      have t := card_le_card (wingPrivate o miss sub deg parent v d u yx)
      rw [card_singleton] at t
      omega
    have h' : arcs (flip A) H H < arcs A H H := sum_lt_sum_of_nonempty ne extra
    exact (reverseCount A H H).symm.not_lt h'

  have le (x) (u : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x :=
    le_trans (by have := bound x u; omega) (deg x u)
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,bothMass]; rfl)
  have reg (x) (u : x ∈ K) :
      (K.filter (A x)).card = 2 ∧ (K.filter (flip A x)).card = 2 := by
    have := bound x u
    have h := eq x u
    have g := deg x u
    unfold bothDeg at g h
    omega
  obtain ⟨z,i⟩ := live
  obtain ⟨a,u,b,v,d⟩ := doublePick (B := K.filter (flip A z)) (by rw [(reg z i).2])
  have fail {y w} (j : y ∈ K.filter (flip A z)) (k : w ∈ K.filter (flip A z))
      (e : y ≠ w) (g : ¬A w y) : False := by
    obtain ⟨vy,yz⟩ := mem_filter.mp j
    obtain ⟨lw,wz⟩ := mem_filter.mp k
    have := card_le_card (filter_subset_filter (A w) sub)
    have := (reg w lw).1
    have inc : K.filter (flip A y) ⊆ (K.filter (A w)).erase z := by
      intro x r
      obtain ⟨t,xy⟩ := mem_filter.mp r
      have h := ((wingCut o miss (sub t) (sub vy) (sub i) (sub lw) xy yz wz e
        (fun f => g (f ▸ xy)) (by omega)).2 g).1
      exact mem_erase.mpr ⟨fun f => o y z yz (f ▸ xy),mem_filter.mpr ⟨t,h⟩⟩
    have h := card_le_card inc
    rw [(reg y vy).2,card_erase_of_mem (mem_filter.mpr ⟨i,wz⟩),(reg w lw).1] at h
    omega
  by_cases h : A b a
  · exact fail v u d (o _ _ h)
  exact fail u v d.symm h

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K L : Finset V} {m n : ℕ}

theorem regularSiblings (o : Asym A) (reg : ∀ x ∈ L, (L.filter (A x)).card = m+1)
    (rule : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, A x y → A y z → ¬ A x z →
      L.filter (flip A z) = L.filter (A x))
    {x y w} (u : x ∈ L) (v : y ∈ L) (l : w ∈ L) (xy : A x y) (xw : A x w) :
    L.filter (A y) = L.filter (A w) ∧ L.filter (flip A y) = L.filter (flip A w) := by
  have diff : ¬ L.filter (A y) ⊆ L.filter (A x) := by
    intro h
    have e := eq_of_subset_of_card_le h (by rw [reg y v,reg x u])
    have j : y ∈ L.filter (A x) := mem_filter.mpr ⟨v,xy⟩
    rw [← e] at j
    exact o.ne (mem_filter.mp j).2 rfl
  obtain ⟨z,j,g⟩ := not_subset.mp diff
  obtain ⟨i,yz⟩ := mem_filter.mp j
  have zx := rule x u y v z i xy yz (fun h => g (mem_filter.mpr ⟨i,h⟩))
  have hit (a) (b : a ∈ L) (e : A x a) : A a z :=
    (mem_filter.mp (show a ∈ L.filter (flip A z) by rw [zx];exact mem_filter.mpr ⟨b,e⟩)).2
  obtain ⟨t,r⟩ := card_pos.mp (show 0 < (L.filter (A z)).card by rw [reg z i];omega)
  obtain ⟨k,zt⟩ := mem_filter.mp r
  have same (a) (b : a ∈ L) (e : A x a) : L.filter (A a) = L.filter (flip A t) := by
    symm
    apply rule a b z i t k (hit a b e) zt
    intro at'
    have xt : ¬A x t := fun f => o _ _ zt (hit t k f)
    have h := rule x u a b t k e at' xt
    have q : z ∈ L.filter (flip A t) := mem_filter.mpr ⟨i,zt⟩
    rw [h] at q
    exact g q
  have inc (a) (b : a ∈ L) (e : A x a) (c) (d : c ∈ L) (f : A x c) :
      L.filter (flip A a) ⊆ L.filter (flip A c) := by
    intro p j
    obtain ⟨h,pa⟩ := mem_filter.mp j
    have pz : ¬ A p z := by
      intro q
      have j : p ∈ L.filter (flip A z) := mem_filter.mpr ⟨h,q⟩
      rw [zx] at j
      have a' : a ∈ L.filter (A p) := mem_filter.mpr ⟨b,pa⟩
      rw [same p h (mem_filter.mp j).2,← same a b e] at a'
      exact o.ne (mem_filter.mp a').2 rfl
    have h' := rule p h a b z i pa (hit a b e) pz
    have j : c ∈ L.filter (flip A z) := mem_filter.mpr ⟨d,hit c d f⟩
    rw [h'] at j
    exact mem_filter.mpr ⟨h,(mem_filter.mp j).2⟩
  exact ⟨(same y v xy).trans (same w l xw).symm,
    Subset.antisymm (inc y v xy w l xw) (inc w l xw y v xy)⟩

theorem twinColor (o : Asym A) {y w : V} (_v : y ∈ L) (l : w ∈ L) (d : w ≠ y)
    (out : L.filter (A y) = L.filter (A w)) (inc : L.filter (flip A y) = L.filter (flip A w))
    (h : Paint A (L.erase y) n) : Paint A L n := by
  obtain ⟨f,i,g⟩ := h
  have r := mem_erase.mpr ⟨d,l⟩
  refine ⟨fun x => if x = y then f w else f x,?_,?_⟩
  · intro x u
    dsimp only
    split
    · exact i _ r
    next e => exact i x (mem_erase.mpr ⟨e,u⟩)
  intro a b c k e
  dsimp only
  split
  next t =>
    subst a
    rw [if_neg (o.ne e).symm]
    have j : c ∈ L.filter (A y) := mem_filter.mpr ⟨k,e⟩
    rw [out] at j
    exact g _ r _ (mem_erase.mpr ⟨(o.ne e).symm,k⟩) (mem_filter.mp j).2
  next t =>
    have a' := mem_erase.mpr ⟨t,b⟩
    split
    next q =>
      subst c
      have j : a ∈ L.filter (flip A y) := mem_filter.mpr ⟨b,e⟩
      rw [inc] at j
      exact g _ a' _ r (mem_filter.mp j).2
    next q => exact g _ a' _ (mem_erase.mpr ⟨q,k⟩) e

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K L : Finset V} {m n : ℕ}

theorem regularPaint (o : Asym A) (hm : 1 ≤ m)
    (cap : ∀ x ∈ U, (U.filter (A x)).card ≤ m+1)
    (rule : ∀ L ⊆ U, (∀ v ∈ L, (L.filter (A v)).card = m+1) →
      (∀ v ∈ L, (L.filter (flip A v)).card = m+1) →
      ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, A x y → A y z → ¬ A x z →
      L.filter (flip A z) ⊆ L.filter (A x)) : Paint A U (2*m+2) := by
  by_contra bad
  obtain ⟨W,u,mini⟩ := exists_min_image (U.powerset.filter fun Z => ¬Paint A Z (2*m+2))
    Finset.card ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have sub := mem_powerset.mp s
  obtain ⟨L,k,no,deg⟩ := colorCore o q
  have su := k.trans sub
  have bound (x) (v : x ∈ L) := (card_le_card (filter_subset_filter (A x) su)).trans (cap x (su v))
  have le (x) (v : x ∈ L) : 2*(L.filter (A x)).card ≤ bothDeg A L x :=
    le_trans (by have := bound x v; omega) (deg x v)
  have eq := (sum_eq_sum_iff_of_le le).mp (by rw [← mul_sum,bothMass]; rfl)
  have reg (x) (v : x ∈ L) :
      (L.filter (A x)).card = m+1 ∧ (L.filter (flip A x)).card = m+1 := by
    have := bound x v
    have h := eq x v
    have g := deg x v
    unfold bothDeg at g h
    omega
  have live : L.Nonempty := by
    by_contra! e
    subst L
    exact no clear
  obtain ⟨x,i⟩ := live
  obtain ⟨y,j,w,l,d⟩ := doublePick (B := L.filter (A x)) (by rw [(reg x i).1];omega)
  obtain ⟨v,xy⟩ := mem_filter.mp j
  obtain ⟨t,xw⟩ := mem_filter.mp l
  have out (a) (b : a ∈ L) := (reg a b).1
  have e := regularSiblings o out (fun a b c f g h ac cg ag =>
    eq_of_subset_of_card_le (rule L su out (fun z t => (reg z t).2) a b c f g h ac cg ag)
      (by rw [out a b,(reg g h).2])) i v t xy xw
  have small : Paint A (L.erase y) (2*m+2) := by
    by_contra j
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans su),j⟩)
    exact (not_lt.mpr this) (lt_of_lt_of_le (card_lt_card (erase_ssubset v)) (card_le_card k))
  exact no (twinColor o v t d e.1 e.2 small)

theorem BendOut.lift (h : BendOut A K false p q r s) (sub : K ⊆ U) :
    BendOut A U false p q r s := by
  obtain ⟨x,u,y,v,z,i,w,l,xy,yz,wz,e,d,P,Q,R,T,a,b,c,f,j,k,g,r',size⟩ := h
  exact ⟨x,sub u,y,sub v,z,sub i,w,sub l,xy,yz,wz,e,d,P,Q,R,T,
    a.trans (sdiff_subset_sdiff (filter_subset_filter _ sub) Subset.rfl),
    b.trans (sdiff_subset_sdiff (filter_subset_filter _ sub) Subset.rfl),
    c.trans (sdiff_subset_sdiff (filter_subset_filter _ sub) Subset.rfl),
    f.trans (sdiff_subset_sdiff (filter_subset_filter _ sub) Subset.rfl),j,k,g,r',size⟩

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K L : Finset V} {m p q s : ℕ}

theorem regularTip (o : Asym A) (sum : p+q+s=m) (mix : q+s ≤ 1) (hp : 0 < p)
    (extra : s = 0 ∨ 3 ≤ m) (miss : ¬BendOut A L false p q 0 s)
    (reg : ∀ v ∈ L, (L.filter (A v)).card = m+1)
    (x) (u : x ∈ L) (y) (v : y ∈ L) (z) (i : z ∈ L) (xy : A x y) (yz : A y z)
    (xz : ¬ A x z) : L.filter (flip A z) ⊆ L.filter (A x) := by
  intro w j
  obtain ⟨l,wz⟩ := mem_filter.mp j
  by_contra e
  have xw : ¬ A x w := fun h => e (mem_filter.mpr ⟨l,h⟩)
  have d : x ≠ w := fun h => xz (h.symm ▸ wz)
  have f : y ≠ w := fun h => xw (h ▸ xy)
  apply miss
  refine zeroSink u v i l xy yz wz d f (Blocks.greedy ?_ ?_ ?_)
  · apply quadRoom (T := {y}) (by rw [card_singleton,reg x u]; omega)
    intro t g b
    simp only [mem_insert,mem_singleton] at g ⊢
    rcases g with rfl|h|rfl|rfl
    · exact (o.ne b rfl).elim
    · exact h
    · exact (xz b).elim
    exact (xw b).elim
  · have h := (endSpace (y := x) (z := z) (w := w) o (reg y v).ge).2 (.inr (.inl (o _ _ xy)))
    rw [insert_comm y x] at h
    omega
  have h := (endSpace (y := x) (z := y) (w := z) o (reg w l).ge).1
  rw [insert_comm w x,insert_comm w y,show ({w,z} : Finset V) = {z,w} by rw [pair_comm]] at h
  omega

theorem tipCriterion (o : Asym A) (sum : p+q+s=m) (mix : q+s ≤ 1) (hp : 0 < p)
    (extra : s = 0 ∨ 3 ≤ m) (miss : ¬BendOut A U false p q 0 s)
    (ind : ∀ K : Finset V, (¬BendOut A K false p q 0 s) →
      (∀ x ∈ K, 2*m+3 ≤ bothDeg A K x) →
      ∀ x ∈ K, ∀ y ∈ K, m+2 ≤ (K.filter (A x)).card → m+2 ≤ (K.filter (A y)).card → ¬A x y) :
    Paint A U (2*m+3) := by
  by_contra bad
  obtain ⟨K,sub,no,deg⟩ := colorCore o bad
  let H := K.filter fun x => m+2 ≤ (K.filter (A x)).card
  have col : Paint A H 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro x u y v e
    obtain ⟨i,a⟩ := mem_filter.mp u
    obtain ⟨l,b⟩ := mem_filter.mp v
    exact (ind K (fun h => miss (h.lift sub)) deg x i y l a b e).elim
  have cap (x) (u : x ∈ K \ H) : ((K \ H).filter (A x)).card ≤ m+1 := by
    by_contra! j
    exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,
      j.trans_le (card_le_card (filter_subset_filter (A x) sdiff_subset))⟩)
  have rest := regularPaint o (by omega : 1 ≤ m) cap (fun L h reg _ =>
    regularTip o sum mix hp extra (fun g => miss (g.lift (h.trans (sdiff_subset.trans sub)))) reg)
  exact no ((splitColors col rest).mono Subset.rfl (by omega))

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {K G R : Finset V} {m : ℕ}

theorem sparseCharge (hm : 2 ≤ m) (deg : ∀ x ∈ K, 2*m+2 ≤ bothDeg A K x)
    (sub : G ⊆ K) (rk : R ⊆ K)
    (one : ∀ z ∈ K, (R.filter (flip A z)).card ≤ 1)
    (cap : ∀ x ∈ K \ R, (K.filter (A x)).card + ((G \ R).filter (A x)).card ≤ m+1)
    (wide : ∀ x ∈ R, (K.filter (A x)).card ≤ (G.filter (A x)).card + (if x ∈ G then 0 else m+1)) :
    ∀ x ∈ K, (K.filter (A x)).card ≤ m+1 := by
  let D := G \ R
  let C := K \ R
  let sent (x : V) := if x ∈ R then (G.filter (A x)).card else 0
  let got (x : V) := if x ∈ G then (R.filter (flip A x)).card else 0
  let fee (x : V) := if x ∈ C then (D.filter (A x)).card else 0
  let credit (x : V) := if x ∈ D then (C.filter (flip A x)).card else 0
  have bal : ∑ x ∈ K, sent x = ∑ x ∈ K, got x := by
    unfold sent got
    rw [← sum_filter,← sum_filter,show K.filter (· ∈ R) = R by ext; simp; exact fun h => rk h,
      show K.filter (· ∈ G) = G by ext; simp; exact fun h => sub h]
    exact reverseCount A R G
  have pay : ∑ x ∈ K, fee x = ∑ x ∈ K, credit x := by
    have dk : D ⊆ K := sdiff_subset.trans sub
    have ck : C ⊆ K := sdiff_subset
    unfold fee credit
    rw [← sum_filter,← sum_filter,show K.filter (· ∈ C) = C by ext; simp; exact fun h => ck h,
      show K.filter (· ∈ D) = D by ext; simp; exact fun h => dk h]
    exact reverseCount A C D

  have step (x) (u : x ∈ K) :
      (K.filter (A x)).card + fee x + got x + (if x ∈ G then 1 else 0) ≤
        m+1 + sent x + credit x := by
    have := one x u
    by_cases h : x ∈ R
    · have w := wide x h
      have e : x ∉ C := fun t => (mem_sdiff.mp t).2 h
      simp only [fee,sent,got,if_neg e,if_pos h]
      split <;> split_ifs at * <;> omega
    have e : x ∈ C := mem_sdiff.mpr ⟨u,h⟩
    have c : (K.filter (A x)).card + (D.filter (A x)).card ≤ m+1 := cap x e
    simp only [fee,sent,got,if_pos e,if_neg h]
    by_cases g : x ∈ G
    · have i : x ∈ D := mem_sdiff.mpr ⟨g,h⟩
      simp only [credit,if_pos i,if_pos g]
      have j : K.filter (flip A x) ⊆ C.filter (flip A x) ∪ R.filter (flip A x) := by
        intro y t
        obtain ⟨v,yx⟩ := mem_filter.mp t
        by_cases r : y ∈ R
        · exact mem_union_right _ (mem_filter.mpr ⟨r,yx⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨v,r⟩,yx⟩)
      have := (card_le_card j).trans (card_union_le _ _)
      have t := deg x u
      unfold bothDeg at t
      omega
    simp only [if_neg g]
    omega
  have t := sum_le_sum step
  simp only [sum_add_distrib,sum_const,smul_eq_mul,bal,pay] at t
  have b := sum_le_sum deg
  rw [bothMass,sum_const,smul_eq_mul,show 2*m+2=2*(m+1) by omega,mul_left_comm] at b
  unfold arcs at b
  rw [Nat.mul_add K.card m 1, Nat.mul_one] at b
  have empty : G = ∅ := by
    have z : (∑ x ∈ K, if x ∈ G then 1 else 0 : ℕ) = 0 := by omega
    rw [← sum_filter,show K.filter (· ∈ G) = G by ext; simp; exact fun h => sub h,
      sum_const,smul_eq_mul,mul_one] at z
    exact card_eq_zero.mp z
  intro x i
  by_cases u : x ∈ R
  · simpa [empty] using wide x u
  exact le_trans (Nat.le_add_right _ _) (cap x (mem_sdiff.mpr ⟨i,u⟩))
end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K R : Finset V} {m : ℕ}

theorem branchTip (o : Asym A) (hm : 2 ≤ m)
    (miss : ¬BendOut A U false (m-1) 0 0 1)
    {x y z w} (u : x ∈ U) (v : y ∈ U) (i : z ∈ U) (l : w ∈ U)
    (xy : A x y) (yz : A y z) (wz : A w z) (d : y ≠ w) (e : x ≠ w)
    (h : m+2 ≤ (U.filter (A x)).card) :
    (U.filter (A w)).card < m+2 ∧
    ((¬ A x z ∨ m+3 ≤ (U.filter (A x)).card) → U.filter (A w) ⊆ {x,y,z}) := by
  let X := U.filter (A x) \ {x,y,z,w}
  let W := U.filter (A w) \ {x,y,z,w}
  have a := endSpace (y := y) (z := z) (w := w) (m := m+1) o h
  have b : m+1 ≤ X.card+2 := a.1
  constructor
  · by_contra! j
    have k := endSpace (y := x) (z := y) (w := z) (m := m+1) o j
    rw [insert_comm w x,insert_comm w y,show ({w,z} : Finset V) = {z,w} by rw [pair_comm]] at k
    have c : m+1 ≤ W.card+2 := k.1
    by_cases xw : A x w
    · have g : m+1 ≤ W.card+1 := k.2 (.inr (.inl (o _ _ xw)))
      have t : Blocks W X (∅ : Finset V) 1 (m-1) 0 := Blocks.greedy (by omega) (by omega) (by simp)
      obtain ⟨T,P,Q,r,f,_,i',j',n,size⟩ := t
      rw [card_eq_zero.mp n,union_empty,union_comm] at size
      exact miss (zeroSink u v i l xy yz wz e d ⟨P,∅,T,f,empty_subset _,r,j',rfl,i',by rw [union_empty];omega⟩)
    have g : m+1 ≤ X.card+1 := a.2 (.inr (.inr (.inr xw)))
    have t : Blocks X W (∅ : Finset V) (m-1) 1 0 := Blocks.greedy (by omega) (by omega) (by simp)
    obtain ⟨P,T,Q,r,f,_,i',j',n,size⟩ := t
    rw [card_eq_zero.mp n,union_empty] at size
    exact miss (zeroSink u v i l xy yz wz e d ⟨P,∅,T,r,empty_subset _,f,i',rfl,j',by rw [union_empty];omega⟩)
  intro c t r
  by_contra f
  have j : t ∈ W := by
    obtain ⟨k,wt⟩ := mem_filter.mp r
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨k,wt⟩,?_⟩
    simp only [mem_insert,mem_singleton,not_or] at f ⊢
    exact ⟨f.1,f.2.1,f.2.2,(o.ne wt).symm⟩
  have g : m+1 ≤ X.card+1 := a.2 (c.elim (fun j => .inr (.inr (.inl j))) (fun j => .inl j))
  have := card_pos.mpr (show W.Nonempty from ⟨t,j⟩)
  have k : Blocks X W (∅ : Finset V) (m-1) 1 0 := Blocks.greedy (by omega) (by omega) (by simp)
  obtain ⟨P,T,Q,r',f',_,i',j',n,size⟩ := k
  rw [card_eq_zero.mp n,union_empty] at size
  exact miss (zeroSink u v i l xy yz wz e d ⟨P,∅,T,r',empty_subset _,f',i',rfl,j',by rw [union_empty];omega⟩)
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U L : Finset V} {m : ℕ}

theorem oneEach (o : Asym A) (miss : ¬BendOut A L false 1 0 0 1)
    {x y z w} (u : x ∈ L) (v : y ∈ L) (i : z ∈ L) (l : w ∈ L)
    (xy : A x y) (yz : A y z) (wz : A w z) (d : y ≠ w) (e : x ≠ w)
    (a : 2 ≤ (L.filter (A x) \ {x,y,z,w}).card) :
    L.filter (A w) ⊆ {x,y,z} := by
  intro t j
  by_contra g
  have r : t ∈ L.filter (A w) \ {x,y,z,w} := by
    refine mem_sdiff.mpr ⟨j,?_⟩
    simp only [mem_insert,mem_singleton,not_or] at g ⊢
    exact ⟨g.1,g.2.1,g.2.2,(o.ne (mem_filter.mp j).2).symm⟩
  obtain ⟨P,k,b,h⟩ := selectBlock (L.filter (A x) \ {x,y,z,w}) {t} 1 (by rw [card_singleton];omega)
  exact miss (zeroSink u v i l xy yz wz e d ⟨P,∅,{t},k,empty_subset _,singleton_subset_iff.mpr r,
    b,rfl,card_singleton _,by rw [union_empty,union_comm];rw [card_singleton] at h; omega⟩)

theorem regularEnd (o : Asym A) (hm : 2 ≤ m) (miss : ¬BendOut A L false (m-1) 0 0 1)
    (reg : ∀ v ∈ L, (L.filter (A v)).card = m+1)
    (rev : ∀ v ∈ L, (L.filter (flip A v)).card = m+1)
    (x) (u : x ∈ L) (y) (v : y ∈ L) (z) (i : z ∈ L) (xy : A x y) (yz : A y z)
    (xz : ¬ A x z) : L.filter (flip A z) ⊆ L.filter (A x) := by
  by_cases h : 3 ≤ m
  · exact regularTip o (by omega : m-1+0+1=m) (by omega) (by omega) (.inr h) miss reg x u y v z i xy yz xz
  have : m = 2 := by omega
  subst m
  intro w j
  obtain ⟨l,wz⟩ := mem_filter.mp j
  by_contra g
  have xw : ¬A x w := fun f => g (mem_filter.mpr ⟨l,f⟩)
  have d : y ≠ w := fun f => xw (f ▸ xy)
  have e : x ≠ w := fun f => xz (f.symm ▸ wz)
  have k := oneEach o miss u v i l xy yz wz d e (by
    apply quadRoom (T := {y}) (by rw [reg x u,card_singleton])
    intro t r b
    simp only [mem_insert,mem_singleton] at r ⊢
    rcases r with rfl|f|rfl|rfl
    · exact (o.ne b rfl).elim
    · exact f
    · exact (xz b).elim
    exact (xw b).elim)
  have eq := eq_of_subset_of_card_le k (by
    have := card_insert_le x {y,z}
    have := card_insert_le y {z}
    rw [card_singleton] at this
    rw [reg w l]; omega)
  have wx : A w x := (mem_filter.mp (show x ∈ L.filter (A w) by rw [eq];simp)).2
  have wy : A w y := (mem_filter.mp (show y ∈ L.filter (A w) by rw [eq];simp)).2
  let Y := ((L.filter (flip A y)).erase w).erase x
  let Z := ((L.filter (flip A z)).erase w).erase y
  have cy : Y.card = 1 := by
    unfold Y
    rw [card_erase_of_mem (mem_erase.mpr ⟨e,mem_filter.mpr ⟨u,xy⟩⟩),
      card_erase_of_mem (mem_filter.mpr ⟨l,wy⟩),rev y v]
  have cz : Z.card = 1 := by
    unfold Z
    rw [card_erase_of_mem (mem_erase.mpr ⟨d,mem_filter.mpr ⟨v,yz⟩⟩),
      card_erase_of_mem (mem_filter.mpr ⟨l,wz⟩),rev z i]
  obtain ⟨t,b,r⟩ := exists_mem_notMem_of_card_lt_card
    (show (Y ∪ Z).card < (L.filter (flip A w)).card by
      have := card_union_le Y Z
      rw [rev w l]; omega)
  obtain ⟨a,tw⟩ := mem_filter.mp b
  have ty : t ≠ y := fun f => o _ _ wy (f ▸ tw)
  have tx : t ≠ x := fun f => o _ _ wx (f ▸ tw)
  have n : ¬A t y := fun f => r (mem_union_left _ (mem_erase.mpr
    ⟨tx,mem_erase.mpr ⟨o.ne (show A t w from tw),mem_filter.mpr ⟨a,f⟩⟩⟩))
  have p : ¬A t z := fun f => r (mem_union_right _ (mem_erase.mpr
    ⟨ty,mem_erase.mpr ⟨o.ne (show A t w from tw),mem_filter.mpr ⟨a,f⟩⟩⟩))
  have c := oneEach o miss a l i v tw wz yz d.symm ty (by
    apply quadRoom (T := {w}) (by rw [reg t a,card_singleton])
    intro b j f
    simp only [mem_insert,mem_singleton] at j ⊢
    rcases j with rfl|f'|rfl|rfl
    · exact (o.ne f rfl).elim
    · exact f'
    · exact (p f).elim
    exact (n f).elim)
  have f := eq_of_subset_of_card_le c (by
    have := card_insert_le t {w,z}
    have := card_insert_le w {z}
    rw [card_singleton] at this
    rw [reg y v]; omega)
  exact o _ _ wy (mem_filter.mp (show w ∈ L.filter (A y) by rw [f];simp)).2
end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K : Finset V} {m : ℕ}

theorem singleWingPaint (o : Asym A) (hm : 2 ≤ m)
    (miss : ¬BendOut A U false (m-1) 0 0 1) : Paint A U (2*m+3) := by
  let H := U.filter fun x => m+2 ≤ (U.filter (A x)).card
  have sub : H ⊆ U := filter_subset _ _
  have big (x) (u : x ∈ H) : m+2 ≤ (U.filter (A x)).card := (mem_filter.mp u).2
  let F := H.filter fun y => ∀ x ∈ H, ¬A x y
  have col : Paint A F 1 :=
    ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ u _ v e =>
      ((mem_filter.mp v).2 _ (mem_filter.mp u).1 e).elim⟩
  suffices Paint A (U \ F) (2*m+2) from (splitColors col this).mono Subset.rfl (by omega)
  by_contra bad
  obtain ⟨K,s,no,deg⟩ := colorCore o bad
  have ku : K ⊆ U := s.trans sdiff_subset
  let R := K ∩ H
  have rk : R ⊆ K := inter_subset_left
  have rh : R ⊆ H := inter_subset_right
  have par (y) (v : y ∈ R) : ∃ x ∈ H, A x y := by
    by_contra! e
    exact (mem_sdiff.mp (s (rk v))).2 (mem_filter.mpr ⟨rh v,e⟩)
  have block {y w z} (v : y ∈ R) (l : w ∈ R) (i : z ∈ K) (yz : A y z) (wz : A w z)
      (d : y ≠ w) (e : ¬A w y) : False := by
    obtain ⟨x,u,xy⟩ := par y v
    exact (branchTip o hm miss (sub u) (ku (rk v)) (ku i) (ku (rk l)) xy yz wz d
      (fun f => e (f ▸ xy)) (big x u)).1.not_ge (big w (rh l))
  have one (z) (i : z ∈ K) : (R.filter (flip A z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y v w l
    obtain ⟨a,yz⟩ := mem_filter.mp v
    obtain ⟨b,wz⟩ := mem_filter.mp l
    by_contra d
    by_cases f : A w y
    · exact block b a i wz yz (Ne.symm d) (o _ _ f)
    exact block a b i yz wz d f
  let G := K.filter fun z => ∃ y ∈ R, ∃ x ∈ H, A x y ∧ A y z ∧
      (¬A x z ∨ m+3 ≤ (U.filter (A x)).card)
  have gk : G ⊆ K := filter_subset _ _
  have cap (w) (l : w ∈ K \ R) :
      (K.filter (A w)).card + ((G \ R).filter (A w)).card ≤ m+1 := by
    obtain ⟨k,n⟩ := mem_sdiff.mp l
    have small : (K.filter (A w)).card ≤ m+1 := by
      by_contra! h
      exact n (mem_inter.mpr ⟨k,mem_filter.mpr ⟨ku k,h.trans_le (card_le_card
        (filter_subset_filter _ ku))⟩⟩)
    by_cases a : ((G \ R).filter (A w)).card = 0
    · omega
    obtain ⟨z,t⟩ := card_pos.mp (Nat.pos_of_ne_zero a)
    obtain ⟨j,wz⟩ := mem_filter.mp t
    obtain ⟨i,y,v,x,u,xy,yz,e⟩ := mem_filter.mp (mem_sdiff.mp j).1
    have d : y ≠ w := fun f => n (f ▸ v)
    have b : x ≠ w := fun f => n (mem_inter.mpr ⟨k,f ▸ u⟩)
    have c := (branchTip o hm miss (sub u) (ku (rk v)) (ku i) (ku k) xy yz wz d b (big x u)).2 e
    have a' := (card_le_card (filter_subset_filter (A w) ku)).trans (card_le_card c)
    have := card_insert_le x {y,z}
    have := card_insert_le y {z}
    rw [card_singleton] at this
    have inc : (G \ R).filter (A w) ⊆ {z} := by
      intro p r
      obtain ⟨h,wp⟩ := mem_filter.mp r
      obtain ⟨g,notR⟩ := mem_sdiff.mp h
      have hit := c (mem_filter.mpr ⟨ku (gk g),wp⟩)
      simp only [mem_insert,mem_singleton] at hit ⊢
      rcases hit with f|f|f
      · exact (notR (mem_inter.mpr ⟨gk g,f.symm ▸ u⟩)).elim
      · exact (notR (f.symm ▸ v)).elim
      exact f
    have t' := card_le_card inc
    rw [card_singleton] at t'
    by_cases h : 3 ≤ m
    · omega
    have m2 : m = 2 := by omega
    subst m
    by_contra! err
    have eq := eq_of_subset_of_card_le ((filter_subset_filter (A w) ku).trans c)
      (by omega)
    have xj : x ∈ K.filter (A w) := by rw [eq];simp
    have yj : y ∈ K.filter (A w) := by rw [eq];simp
    obtain ⟨f,wx⟩ := mem_filter.mp xj
    obtain ⟨_,wy⟩ := mem_filter.mp yj
    obtain ⟨t,p,tx⟩ := par x (mem_inter.mpr ⟨f,u⟩)
    have wt : t ≠ w := fun r => n (mem_inter.mpr ⟨k,r ▸ p⟩)
    have ty : t ≠ y := fun r => o x y xy (r ▸ tx)
    have tz : ¬ A t z := fun r =>
      (branchTip o (by decide : 2 ≤ 2) miss (sub u) (ku (rk v)) (ku i) (sub p) xy yz r
        ty.symm (o.ne tx).symm (big x u)).1.not_ge (big t p)
    have bz : z ≠ t := fun r => (mem_sdiff.mp j).2 (mem_inter.mpr ⟨i,r.symm ▸ p⟩)
    have zx : z ≠ x := fun r => (mem_sdiff.mp j).2 (mem_inter.mpr ⟨i,r.symm ▸ u⟩)
    have xx := (endSpace (y := x) (z := y) (w := w) (m := 3) o (big t p)).1
    obtain ⟨a,r⟩ := card_pos.mp (show 0 < (U.filter (A t) \ {t,x,y,w}).card by omega)
    have az : a ≠ z := fun e => tz (e ▸ (mem_filter.mp (mem_sdiff.mp r).1).2)
    have zj : z ∈ U.filter (A w) \ {t,x,y,w} := by
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨ku i,wz⟩,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨bz,zx,(o.ne yz).symm,(o.ne wz).symm⟩
    exact miss (zeroSink (sub p) (sub u) (ku (rk v)) (ku k) tx xy wy wt b
      ⟨{a},∅,{z},singleton_subset_iff.mpr r,empty_subset _,singleton_subset_iff.mpr zj,
        rfl,rfl,rfl,by simp [az]⟩)
  have wide (y) (v : y ∈ R) :
      (K.filter (A y)).card ≤ (G.filter (A y)).card + (if y ∈ G then 0 else m+1) := by
    split
    next g =>
      obtain ⟨_,x,u,_,_,_,xy,_⟩ := mem_filter.mp g
      apply card_le_card
      intro z i
      obtain ⟨k,yz⟩ := mem_filter.mp i
      have xz : ¬A x z := fun e => block u v k e yz (o.ne xy) (o _ _ xy)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨k,y,v,x,rh u,xy,yz,.inl xz⟩,yz⟩
    obtain ⟨x,u,xy⟩ := par y v
    by_cases h : m+3 ≤ (U.filter (A x)).card
    · apply le_trans _ (Nat.le_add_right _ _)
      apply card_le_card
      intro z i
      obtain ⟨k,yz⟩ := mem_filter.mp i
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨k,y,v,x,u,xy,yz,.inr h⟩,yz⟩
    have inc : K.filter (A y) ⊆ G.filter (A y) ∪ (U.filter (A x)).erase y := by
      intro z i
      obtain ⟨k,yz⟩ := mem_filter.mp i
      by_cases e : A x z
      · exact mem_union_right _ (mem_erase.mpr ⟨(o.ne yz).symm,mem_filter.mpr ⟨ku k,e⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨k,y,v,x,u,xy,yz,.inl e⟩,yz⟩)
    have b := (card_le_card inc).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_filter.mpr ⟨ku (rk v),xy⟩)] at b
    omega
  have c := sparseCharge hm deg gk rk one cap wide
  exact no (regularPaint o (by omega : 1 ≤ m) c (fun L h =>
    regularEnd o hm (fun a => miss (a.lift (h.trans ku)))))
end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U : Finset V} {p q s : ℕ}

theorem soleFront (o : Asym A) (hp : 0 < p)
    (miss : ¬BendOut A U false p 0 0 0) : Paint A U (2*p+3) :=
  tipCriterion o (by omega : p+0+0=p) (by decide) hp (.inl rfl) miss
    (fun _ => pureFrontIndependent o hp)

theorem secondFront (o : Asym A) (hp : 0 < p)
    (miss : ¬BendOut A U false p 1 0 0) : Paint A U (2*(p+1)+3) :=
  tipCriterion o (by omega : p+1+0=p+1) (by decide) hp (.inl rfl) miss
    (fun _ => middleFrontIndependent o (by omega : 2 ≤ p+1))

theorem frontComplete (o : Asym A) (hp : 0 < p)
    (miss : ¬BendOut A U false p q 0 s) : Paint A U (2*(p+q+s)+3) := by
  by_cases h : 2 ≤ q+s
  · exact bendMixed o hp h miss
  by_cases k : q = 0
  · subst q
    by_cases f : s = 0
    · subst s
      exact soleFront o hp miss
    have : s = 1 := by omega
    subst s
    exact singleWingPaint o (by omega : 2 ≤ p+1) miss
  have : q = 1 := by omega
  subst q
  have : s = 0 := by omega
  subst s
  exact secondFront o hp miss
end ChainStar



namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d : ℕ}

theorem universalFront (o : Asym A) (miss : ¬BendOut A U false p q r s) :
    Paint A U (2*(p+q+r+s)+3) := by
  by_cases e : r = 0
  · subst r
    by_cases h : p = 0
    · subst p
      by_cases k : 2 ≤ q+s ∨ 0 < q
      · exact (bendOuter o (by omega) miss).mono Subset.rfl (by omega)
      have : q = 0 := by omega
      subst q
      by_cases j : s = 1
      · subst s
        exact wingOne o miss
      have : s = 0 := by omega
      subst s
      obtain ⟨f,t,u,_⟩ := bendClasses (B := U) o (fun x i y l z v w b xy yz wz d g =>
        miss ⟨x,i,y,l,z,v,w,b,xy,yz,wz,d,g,∅,∅,∅,∅,empty_subset _,empty_subset _,
          empty_subset _,empty_subset _,rfl,rfl,rfl,rfl,by simp⟩)
      exact ⟨f,t,u⟩
    exact (frontComplete o (by omega) miss).mono Subset.rfl (by omega)
  exact (bendPositive o (by omega) miss).mono Subset.rfl (by omega)

def BendKnownC (p q r s a b c d : ℕ) : Prop :=
  0 < r ∨ p+a = 0 ∨ s+d = 0 ∨ p+q+r+s = 0 ∨ a+b+c+d = 0 ∨ BackCheap a b c d

theorem bendFinal (o : Asym A) (p q r s a b c d : ℕ) (ok : BendKnownC p q r s a b c d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  by_cases h : BackCheap a b c d
  · have rev : Asym (flip A) := fun i j => o j i
    exact bendLayer o (fun _ => universalFront o) (fun _ => backBudget rev h) (by omega) high
  exact bendFirst o _ _ _ _ _ _ _ _ (by unfold BendKnown;unfold BendKnownC at ok;tauto) high

end ChainStar


namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S : Finset V} {p q r s a b c d m n : ℕ}

theorem terminalSplit (o : Asym A) (fm : p+q+r+s=m) (bn : a+b+c+d=n)
    (no : ¬BendRealized A S p q r s a b c d)
    {D : Finset V} (sub : D ⊆ S) (deg : ∀ x ∈ D, 2*(m+n)+5 ≤ bothDeg A D x) :
    ∃ U W : Finset V, U ⊆ D ∧ W ⊆ D ∧ Disjoint U W ∧
      (∀ x ∈ U, (D.filter (A x)).card ≤ m+n+2) ∧
      (∀ x ∈ W, (D.filter (flip A x)).card ≤ m+n+2) ∧
      Paint A (D \ W) (2*m+3) ∧ Paint A (D \ U) (2*n+3) := by
  let U := D.filter fun x => (D.filter (A x)).card ≤ m+n+2
  let W := D.filter fun x => (D.filter (flip A x)).card ≤ m+n+2
  have rev : Asym (flip A) := fun i j => o j i
  refine ⟨U,W,filter_subset _ _,filter_subset _ _,disjoint_left.mpr ?_,
    fun _ i => (mem_filter.mp i).2,fun _ i => (mem_filter.mp i).2,?_,?_⟩
  · intro x i j
    have := (mem_filter.mp i).2
    have := (mem_filter.mp j).2
    have k := deg x (mem_filter.mp i).1
    unfold bothDeg at k
    omega
  · rw [← fm]
    apply universalFront o (p := p) (q := q) (r := r) (s := s)
    intro h
    apply no
    apply bendFront o (sdiff_subset.trans sub) h
    intro x i
    obtain ⟨u,j⟩ := mem_sdiff.mp i
    have b : ¬ (D.filter (flip A x)).card ≤ m+n+2 := fun f => j (mem_filter.mpr ⟨u,f⟩)
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  rw [← bn]
  suffices Paint (flip A) (D \ U) (2*(a+b+c+d)+3) from this.rev
  apply universalBack rev (p := a) (q := b) (r := c) (s := d)
  intro h
  apply no
  apply bendBack o (sdiff_subset.trans sub) h
  intro x i
  obtain ⟨u,j⟩ := mem_sdiff.mp i
  have b' : ¬ (D.filter (A x)).card ≤ m+n+2 := fun f => j (mem_filter.mpr ⟨u,f⟩)
  have := card_le_card (filter_subset_filter (A x) sub)
  omega

theorem oneMoreColor (o : Asym A) (fm : p+q+r+s=m) (bn : a+b+c+d=n)
    (high : ¬Paint A S (2*(m+n)+6)) : BendRealized A S p q r s a b c d := by
  by_contra no
  obtain ⟨D,k,t,g⟩ := colorCore o high
  obtain ⟨U,W,_,_,dis,_,_,u,w⟩ := terminalSplit o fm bn no k
    (fun x i => le_trans (by omega) (g x i))
  have sub : D \ (D \ W) ⊆ D \ U := by
    intro x j
    obtain ⟨i,b⟩ := mem_sdiff.mp j
    exact mem_sdiff.mpr ⟨i,fun a => b (mem_sdiff.mpr ⟨i,disjoint_left.mp dis a⟩)⟩
  exact t ((splitColors u (w.mono sub le_rfl)).mono Subset.rfl (by omega))

theorem twinBarrier (o : Asym A) (fm : p+q+r+s=m) (bn : a+b+c+d=n)
    (high : ¬Paint A S (2*(m+n)+5)) (no : ¬BendRealized A S p q r s a b c d) :
    ∃ D ⊆ S, ∃ U ⊆ D, ∃ W ⊆ D, Disjoint U W ∧
      (∀ x ∈ U, (D.filter (A x)).card ≤ m+n+2) ∧
      (∀ x ∈ W, (D.filter (flip A x)).card ≤ m+n+2) ∧
      ¬Paint A U (2*m+2) ∧ ¬Paint A W (2*n+2) ∧
      Paint A (D \ W) (2*m+3) ∧ Paint A (D \ U) (2*n+3) := by
  obtain ⟨D,k,t,g⟩ := colorCore o high
  obtain ⟨U,W,a',b',dis,i,j,u,w⟩ := terminalSplit o fm bn no k g
  exact ⟨D,k,U,a',W,b',dis,i,j,fun h => t ((splitColors h w).mono Subset.rfl (by omega)),
    fun h => t ((splitColors h u).mono Subset.rfl (by omega)),u,w⟩
end ChainStar


/- Rafael Jerônimo de Lima e Silva with Codex. Burr FC34 × FU11. -/
namespace BurrCross
open Finset ChainStar
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D X : Finset V} {n : ℕ}

def Touch (A : V → V → Prop) (x y : V) := A x y ∨ A y x

def Full (A : V → V → Prop) (R : Finset V) (n : ℕ) (c : V → ℕ) (x : V) :=
  ∀ i < n, ∃ y ∈ R, Touch A x y ∧ c y = i

def Step (A : V → V → Prop) (X : Finset V) (x y : V) :=
  x ∈ X ∧ y ∈ X ∧ Touch A x y

/-- The two full vertices can be chosen in a single component. -/
theorem connectedBills (bad : ¬ Paint A D (n+1)) (_sub : X ⊆ D)
    (P : V → Prop) (bi : ∀ x ∈ X, ∀ y ∈ X, Touch A x y → (P x ↔ ¬ P y))
    (c : V → ℕ) (bound : ∀ x ∈ D \ X, c x < n)
    (proper : ∀ x ∈ D \ X, ∀ y ∈ D \ X, A x y → c x ≠ c y) :
    ∃ x ∈ X, ∃ y ∈ X, P x ∧ ¬ P y ∧ Full A (D \ X) n c x ∧
      Full A (D \ X) n c y ∧ Relation.ReflTransGen (Step A X) x y := by
  let R := D \ X
  let F := Full A R n c
  let L := fun y => ∃ x ∈ X, P x ∧ F x ∧ Relation.ReflTransGen (Step A X) x y
  by_contra no
  let M := X.filter fun x => ¬ (P x ↔ L x)
  have miss (x) (h : x ∈ M) : ∃ j < n, ∀ y ∈ R, Touch A x y → c y ≠ j := by
    obtain ⟨u,v⟩ := mem_filter.mp h
    have f : ¬ Full A R n c x := by
      intro fx
      apply v
      exact ⟨fun p => ⟨x,u,p,fx,.refl⟩,fun ⟨z,w,p,g,t⟩ => by
        by_contra b
        exact no ⟨z,w,x,u,p,b,g,fx,t⟩⟩
    unfold Full at f
    push Not at f
    exact f
  choose k small avoid using miss
  have swap (x) (u : x ∈ X) (y) (v : y ∈ X) (e : A x y) :
      (x ∈ M ↔ y ∉ M) := by
    have l : L x ↔ L y := by
      constructor
      · rintro ⟨z,h,p,f,t⟩
        exact ⟨z,h,p,f,t.tail ⟨u,v,.inl e⟩⟩
      · rintro ⟨z,h,p,f,t⟩
        exact ⟨z,h,p,f,t.tail ⟨v,u,.inr e⟩⟩
    have b := bi x u y v (.inl e)
    simp only [M,mem_filter,u,v,true_and,b,l]
    by_cases yy : P y <;> by_cases ll : L y <;> simp [yy,ll]
  let g := fun x => if h : x ∈ M then k x h else if x ∈ X then n else c x
  apply bad
  refine ⟨g,?_,?_⟩
  · intro x u
    unfold g
    split_ifs with h t
    · exact (small x h).trans (Nat.lt_succ_self n)
    · exact Nat.lt_succ_self n
    · exact (bound x (mem_sdiff.mpr ⟨u,t⟩)).trans (Nat.lt_succ_self n)
  intro x u y v e
  have mx : x ∈ M → x ∈ X := fun h => (mem_filter.mp h).1
  have my : y ∈ M → y ∈ X := fun h => (mem_filter.mp h).1
  unfold g
  split_ifs with a b d t j r s q
  · exact ((swap x (mx a) y (my b) e).mp a b).elim
  · exact (small x a).ne
  · exact (avoid x a y (mem_sdiff.mpr ⟨v,d⟩) (.inl e)).symm
  · exact (small y j).ne'
  · exact (a ((swap x t y r e).mpr j)).elim
  · exact (bound y (mem_sdiff.mpr ⟨v,r⟩)).ne'
  · exact avoid y s x (mem_sdiff.mpr ⟨u,t⟩) (.inr e)
  · exact (bound x (mem_sdiff.mpr ⟨u,t⟩)).ne
  · exact proper x (mem_sdiff.mpr ⟨u,t⟩) y (mem_sdiff.mpr ⟨v,q⟩) e

variable {U W : Finset V} {a b : ℕ}

def Good (A : V → V → Prop) (S : Finset V) (a : ℕ) (f : V → ℕ) :=
  (∀ x ∈ S, f x < a) ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

/-- Last colors are arbitrary up to independent permutations of the palettes. -/
theorem pairChain (bad : ¬ Paint A D (a+b+1)) (dis : Disjoint U W)
    (f g : V → ℕ) (u : Good A (D \ W) (a+1) f) (w : Good A (D \ U) (b+1) g) :
    ∃ X ⊆ D, ∃ c, Good A (D \ X) (a+b) c ∧
      (∀ x ∈ X, ∀ y ∈ X, Touch A x y →
        ((x ∈ U ∧ f x = a ∧ y ∈ W ∧ g y = b) ∨
         (y ∈ U ∧ f y = a ∧ x ∈ W ∧ g x = b))) ∧
      ∃ x ∈ X, ∃ y ∈ X, x ∈ U ∧ f x = a ∧ y ∈ W ∧ g y = b ∧
        Full A (D \ X) (a+b) c x ∧ Full A (D \ X) (a+b) c y ∧
        Relation.ReflTransGen (Step A X) x y := by
  let I := fun x => x ∉ W ∧ f x < a
  let J := fun x => x ∉ U ∧ g x < b
  let X := D.filter fun x => ¬ I x ∧ ¬ J x
  let c := fun x => if I x then f x else a + g x
  have side (x) (t : x ∈ D \ X) : I x ∨ J x := by
    obtain ⟨h,k⟩ := mem_sdiff.mp t
    exact or_iff_not_imp_left.mpr fun i => by
      by_contra j
      exact k (mem_filter.mpr ⟨h,i,j⟩)
  have col : Good A (D \ X) (a+b) c := by
    constructor
    · intro x t
      unfold c
      split
      next h => exact h.2.trans_le (Nat.le_add_right _ _)
      next h => exact Nat.add_lt_add_left ((side x t).resolve_left h).2 _
    intro x t y s e
    have dx := (mem_sdiff.mp t).1
    have dy := (mem_sdiff.mp s).1
    unfold c
    split_ifs with i j j
    · exact u.2 x (mem_sdiff.mpr ⟨dx,i.1⟩) y (mem_sdiff.mpr ⟨dy,j.1⟩) e
    · exact (i.2.trans_le (Nat.le_add_right _ _)).ne
    · exact (j.2.trans_le (Nat.le_add_right _ _)).ne'
    · exact fun h => w.2 x (mem_sdiff.mpr ⟨dx,((side x t).resolve_left i).1⟩)
        y (mem_sdiff.mpr ⟨dy,((side y s).resolve_left j).1⟩) e (Nat.add_left_cancel h)
  have left (x) (t : x ∈ X) (h : x ∉ W) : f x = a := by
    obtain ⟨d,i,_⟩ := mem_filter.mp t
    exact le_antisymm (Nat.le_of_lt_succ (u.1 x (mem_sdiff.mpr ⟨d,h⟩)))
      (le_of_not_gt fun l => i ⟨h,l⟩)
  have right (x) (t : x ∈ X) (h : x ∉ U) : g x = b := by
    obtain ⟨d,_,j⟩ := mem_filter.mp t
    exact le_antisymm (Nat.le_of_lt_succ (w.1 x (mem_sdiff.mpr ⟨d,h⟩)))
      (le_of_not_gt fun l => j ⟨h,l⟩)
  have sub : X ⊆ D := filter_subset _ _
  have edge (x) (t : x ∈ X) (y) (s : y ∈ X) (e : Touch A x y) :
      (x ∈ U ∧ f x = a ∧ y ∈ W ∧ g y = b) ∨ (y ∈ U ∧ f y = a ∧ x ∈ W ∧ g x = b) := by
    have l : x ∈ W ∨ y ∈ W := by
      by_contra! h
      have i := mem_sdiff.mpr ⟨sub t,h.1⟩
      have j := mem_sdiff.mpr ⟨sub s,h.2⟩
      have z := (left x t h.1).trans (left y s h.2).symm
      exact e.elim (fun k => u.2 _ i _ j k z) (fun k => u.2 _ j _ i k z.symm)
    have r : x ∈ U ∨ y ∈ U := by
      by_contra! h
      have i := mem_sdiff.mpr ⟨sub t,h.1⟩
      have j := mem_sdiff.mpr ⟨sub s,h.2⟩
      have z := (right x t h.1).trans (right y s h.2).symm
      exact e.elim (fun k => w.2 _ i _ j k z) (fun k => w.2 _ j _ i k z.symm)
    rcases r with h|h
    · have j := l.resolve_left (disjoint_left.mp dis h)
      exact .inl ⟨h,left x t (disjoint_left.mp dis h),j,right y s (disjoint_left.mp dis.symm j)⟩
    have j := l.resolve_right (disjoint_left.mp dis h)
    exact .inr ⟨h,left y s (disjoint_left.mp dis h),j,right x t (disjoint_left.mp dis.symm j)⟩
  have bi (x) (t : x ∈ X) (y) (s : y ∈ X) (e : Touch A x y) : x ∈ U ↔ y ∉ U := by
    rcases edge x t y s e with h|h
    · exact iff_of_true h.1 (disjoint_left.mp dis.symm h.2.2.1)
    exact iff_of_false (disjoint_left.mp dis.symm h.2.2.1) (not_not.mpr h.1)
  obtain ⟨x,t,y,s,i,j,p,q,path⟩ := connectedBills bad sub (fun x => x ∈ U) bi c col.1 col.2
  have endW : y ∈ W := by
    cases path with
    | refl => exact (j i).elim
    | tail _ h =>
      rcases edge _ h.1 _ h.2.1 h.2.2 with z|z
      · exact z.2.2.1
      exact (j z.1).elim
  exact ⟨X,sub,c,col,edge,x,t,y,s,i,left x t (disjoint_left.mp dis i),endW,
    right y s j,p,q,path⟩

/-- FC34 with the exterior parts already painted using disjoint palettes.
Only the groups outside the painted union are needed. -/
theorem groupChain {H G R : Finset V} (h : Paint A H 1) (g : Paint A G 1)
    (bad : ¬ Paint A (R ∪ (H ∪ G)) (n+1)) (c : V → ℕ) (col : Good A R n c) :
    ∃ x ∈ (H ∪ G) \ R, ∃ y ∈ (H ∪ G) \ R, x ∈ H ∧ y ∈ G ∧
      Full A R n c x ∧ Full A R n c y ∧
      Relation.ReflTransGen (Step A ((H ∪ G) \ R)) x y := by
  let X := (H ∪ G) \ R
  let S := R ∪ (H ∪ G)
  have sub : X ⊆ S := fun _ t => mem_union_right _ (mem_sdiff.mp t).1
  have eq : S \ X = R := by
    ext z
    simp only [S,X,mem_sdiff,mem_union]
    by_cases i : z ∈ R <;> simp [i]
    exact fun h k => h.resolve_left k
  have ind (B : Finset V) (b : Paint A B 1) (x y) (i : x ∈ B) (j : y ∈ B)
      (e : Touch A x y) : False := by
    obtain ⟨f,l,p⟩ := b
    have := l x i
    have := l y j
    exact e.elim (fun t => p x i y j t (by omega)) (fun t => p y j x i t (by omega))
  have bi (x) (u : x ∈ X) (y) (v : y ∈ X) (e : Touch A x y) : x ∈ H ↔ y ∉ H := by
    refine ⟨fun i j => ind H h x y i j e,fun j => ?_⟩
    by_contra i
    exact ind G g x y ((mem_union.mp (mem_sdiff.mp u).1).resolve_left i)
      ((mem_union.mp (mem_sdiff.mp v).1).resolve_left j) e
  have k := connectedBills bad sub (fun x => x ∈ H) bi c (by rw [eq]; exact col.1)
    (by rw [eq]; exact col.2)
  rw [eq] at k
  obtain ⟨x,t,y,s,i,j,p,q,l⟩ := k
  exact ⟨x,t,y,s,i,(mem_union.mp (mem_sdiff.mp s).1).resolve_left j,p,q,l⟩

def Linked (A : V → V → Prop) (D U W : Finset V) (a b : ℕ) :=
  ∀ f g, Good A (D \ W) (a+1) f → Good A (D \ U) (b+1) g →
    ∃ x ∈ U, ∃ y ∈ W, f x = a ∧ g y = b ∧ Touch A x y

theorem allPairs (bad : ¬ Paint A D (a+b+1)) (dis : Disjoint U W) :
    Linked A D U W a b := by
  intro f g i j
  obtain ⟨X,_,_,_,edges,x,_,y,_,hx,_,hy,_,_,_,p⟩ := pairChain bad dis f g i j
  cases p with
  | refl => exact (disjoint_left.mp dis hx hy).elim
  | tail _ h =>
    rcases edges _ h.1 _ h.2.1 h.2.2 with e|e
    · exact ⟨_,e.1,_,hy,e.2.1,e.2.2.2,h.2.2⟩
    exact (disjoint_left.mp dis e.1 hy).elim

/-- Preserve the original noncolorability of D during the FU11 split. -/
theorem linkedBarrier {S : Finset V} {m n p q r s i j k l : ℕ}
    (o : Asym A) (fm : p+q+r+s=m) (bn : i+j+k+l=n)
    (high : ¬ Paint A S (2*(m+n)+5)) (no : ¬ BendRealized A S p q r s i j k l) :
    ∃ D ⊆ S, ∃ U ⊆ D, ∃ W ⊆ D, Disjoint U W ∧
      (∀ x ∈ U, (D.filter (A x)).card ≤ m+n+2) ∧
      (∀ x ∈ W, (D.filter (flip A x)).card ≤ m+n+2) ∧
      Paint A (D \ W) (2*m+3) ∧ Paint A (D \ U) (2*n+3) ∧
      ¬ Paint A D (2*m+2+(2*n+2)+1) ∧ Linked A D U W (2*m+2) (2*n+2) := by
  obtain ⟨D,h,t,g⟩ := colorCore o high
  obtain ⟨U,W,u,w,dis,e,f,c,d⟩ := terminalSplit o fm bn no h g
  have z : ¬ Paint A D (2*m+2+(2*n+2)+1) := fun b => t (b.mono Subset.rfl (by omega))
  exact ⟨D,h,U,u,W,w,dis,e,f,c,d,z,allPairs z dis⟩
end BurrCross

/- Rafael Jerônimo de Lima e Silva with Codex, building on BurrCross.
   At the exact Burr bound for x → y → z ← w, with at least one incoming leaf at w.
   The remaining profiles are specified by residualTwelve. -/

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

theorem lastSwap {f : V → ℕ} (h : Good A D (a+1) f) (i : ℕ) (hi : i < a+1) :
    Good A D (a+1) (fun x => Equiv.swap i a (f x)) := by
  constructor
  · intro x u
    by_cases k : f x = i
    · simp [k]
    by_cases l : f x = a
    · simpa [l] using hi
    dsimp only
    rw [Equiv.swap_apply_of_ne_of_ne k l]
    exact h.1 x u
  intro x u y v e h'
  exact h.2 x u y v e ((Equiv.swap i a).injective h')

theorem contactPair (link : Linked A D U W a b) {f g : V → ℕ}
    (hf : Good A (D \ W) (a+1) f) (hg : Good A (D \ U) (b+1) g)
    {i j : ℕ} (hi : i < a+1) (hj : j < b+1) :
    ∃ x ∈ U, ∃ y ∈ W, f x = i ∧ g y = j ∧ Touch A x y := by
  obtain ⟨x,u,y,v,l,r,e⟩ := link _ _ (lastSwap hf i hi) (lastSwap hg j hj)
  exact ⟨x,u,y,v,(Equiv.swap i a).injective (l.trans (Equiv.swap_apply_left i a).symm),
    (Equiv.swap j b).injective (r.trans (Equiv.swap_apply_left j b).symm),e⟩

noncomputable def contacts (A : V → V → Prop) (U W : Finset V) :=
  (U ×ˢ W).filter fun t => Touch A t.1 t.2

theorem contactCount (link : Linked A D U W a b) (u : Paint A (D \ W) (a+1))
    (v : Paint A (D \ U) (b+1)) : (a+1)*(b+1) ≤ (contacts A U W).card := by
  obtain ⟨f,h⟩ := u
  obtain ⟨g,k⟩ := v
  have sub : range (a+1) ×ˢ range (b+1) ⊆
      (contacts A U W).image (fun t => (f t.1,g t.2)) := by
    rintro ⟨i,j⟩ t
    obtain ⟨l,r⟩ := mem_product.mp t
    obtain ⟨x,ux,y,vy,s,t',e⟩ := contactPair (f := f) (g := g) link h k
      (mem_range.mp l) (mem_range.mp r)
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨ux,vy⟩,e⟩,Prod.ext s t'⟩
  simpa only [card_product,card_range] using (card_le_card sub).trans card_image_le

theorem saveByGap (dis : Disjoint U W) {f g : V → ℕ}
    (hf : Good A (D \ W) (a+1) f) (hg : Good A (D \ U) (b+1) g)
    {i j : ℕ} (hi : i < a+1) (hj : j < b+1)
    (gap : ∀ x ∈ U, ∀ y ∈ W, f x = i → g y = j → ¬Touch A x y) :
    Paint A D (a+b+1) := by
  by_contra bad
  obtain ⟨x,u,y,v,l,r,e⟩ := contactPair (allPairs bad dis) hf hg hi hj
  exact gap x u y v l r e
end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

theorem fourRoom (o : Asym A) {v : V} (i : v ∈ D) (sz : D.card ≤ 4)
    (h : m+3 ≤ (S.filter (A v)).card) : m ≤ (S.filter (A v) \ D).card := by
  apply quadRoom (T := D.erase v)
  · rw [card_erase_of_mem i];omega
  intro t j e
  exact mem_erase.mpr ⟨(o.ne e).symm,j⟩

theorem centralContact (o : Asym A) (u : U ⊆ S) (v : W ⊆ S) (dis : Disjoint U W)
    (out : ∀ t ∈ W, p+q+s+(b+c+d)+3 ≤ (S.filter (A t)).card)
    (inc : ∀ t ∈ U, p+q+s+(b+c+d)+3 ≤ (S.filter (flip A t)).card)
    (hy : y ∈ W) (hw : w ∈ U) (yz : A y z) (wz : A w z)
    (dy : b+1 ≤ (W.filter (flip A y)).card)
    (hz : (z ∈ U ∧ s+1 ≤ (U.filter (A w)).card) ∨
      (z ∈ W ∧ b+c+2 ≤ (W.filter (flip A z)).card ∧ s ≤ (U.filter (A w)).card)) :
    BendRealized A S p q 0 s 0 b c d := by
  have rev : Asym (flip A) := fun i j => o j i
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (W.filter (flip A y)).card by omega)
  obtain ⟨hx,xy⟩ := mem_filter.mp i
  have h : z ∈ S := hz.elim (fun l => u l.1) (fun l => v l.1)
  let F : Finset V := {x,y,z,w}
  have sz : F.card ≤ 4 := by
    have := card_insert_le x {y,z,w}
    have := card_insert_le y {z,w}
    have := card_insert_le z {w}
    rw [card_singleton] at this
    unfold F;omega
  have ji : b ≤ ((W.filter (flip A y)).erase x).card := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hx,xy⟩)];omega
  obtain ⟨J,j,jc⟩ := exists_subset_card_eq ji
  have jj : J ⊆ S.filter (flip A y) \ F := by
    intro t k
    obtain ⟨e,r⟩ := mem_erase.mp (j k)
    obtain ⟨l,g⟩ := mem_filter.mp r
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨v l,g⟩,?_⟩
    simp only [F,mem_insert,mem_singleton,not_or]
    exact ⟨e,o.ne (show A t y from g),fun f => o _ _ yz (f ▸ g),
      fun f => disjoint_left.mp dis hw (f ▸ l)⟩
  have jw : J ⊆ W := j.trans ((erase_subset _ _).trans (filter_subset _ _))
  have ti : s ≤ ((U.filter (A w)).erase z).card := by
    rcases hz with l|l
    · rw [card_erase_of_mem (mem_filter.mpr ⟨l.1,wz⟩)];exact Nat.le_sub_one_of_lt l.2
    rw [erase_eq_of_notMem (fun g => disjoint_left.mp dis (mem_filter.mp g).1 l.1)]
    exact l.2.2
  obtain ⟨T,t,tc⟩ := exists_subset_card_eq ti
  have tu : T ⊆ U := t.trans ((erase_subset _ _).trans (filter_subset _ _))
  have tt : T ⊆ S.filter (A w) \ F := by
    intro a k
    obtain ⟨e,r⟩ := mem_erase.mp (t k)
    obtain ⟨l,g⟩ := mem_filter.mp r
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨u l,g⟩,?_⟩
    simp only [F,mem_insert,mem_singleton,not_or]
    exact ⟨fun f => disjoint_left.mp dis (f ▸ l) hx,fun f => disjoint_left.mp dis (f ▸ l) hy,
      e,(o.ne g).symm⟩
  have tj := card_union_of_disjoint (dis.mono tu jw)
  have block : ∃ K ⊆ S.filter (flip A z) \ F, K.card = c ∧ (T ∪ J ∪ K).card = s+b+c := by
    rcases hz with l|l
    · have cap := fourRoom rev (D := F) (by simp [F]) sz (inc z l.1)
      obtain ⟨K,k,kc,a⟩ := selectBlock (S.filter (flip A z) \ F) (T ∪ J) c (by omega)
      exact ⟨K,k,kc,by omega⟩
    have cap : b+c ≤ (W.filter (flip A z) \ F).card := by
      have cut : (W.filter (flip A z)) ∩ F ⊆ {x,y} := by
        intro a k
        obtain ⟨r,f⟩ := mem_inter.mp k
        obtain ⟨i,e⟩ := mem_filter.mp r
        simp only [F,mem_insert,mem_singleton] at f ⊢
        rcases f with g|g|rfl|rfl
        · exact .inl g
        · exact .inr g
        · exact (o.ne (show A _ _ from e) rfl).elim
        exact (disjoint_left.mp dis hw i).elim
      have := card_insert_le x {y}
      rw [card_singleton] at this
      have := l.2.1
      have := card_le_card cut
      have := card_sdiff_add_card_inter (W.filter (flip A z)) F
      omega
    obtain ⟨K,k,kc,a⟩ := selectBlock (W.filter (flip A z) \ F) J c (by omega)
    have kw := k.trans (sdiff_subset.trans (filter_subset _ _))
    refine ⟨K,k.trans (sdiff_subset_sdiff (filter_subset_filter _ v) Subset.rfl),kc,?_⟩
    rw [union_assoc,card_union_of_disjoint (dis.mono tu (union_subset jw kw))]
    omega
  obtain ⟨K,k,kc,a⟩ := block
  have l₀ := fourRoom rev (D := F) (by simp [F]) sz (inc w hw)
  have p₀ := fourRoom o (D := F) (by simp [F]) sz (out x hx)
  have q₀ := fourRoom o (D := F) (by simp [F]) sz (out y hy)
  obtain ⟨L,l,lc,e⟩ := selectBlock (S.filter (flip A w) \ F) (T ∪ J ∪ K) d (by omega)
  obtain ⟨P,r,pc,f⟩ := selectBlock (S.filter (A x) \ F) (T ∪ J ∪ K ∪ L) p (by omega)
  obtain ⟨Q,g,qc,h'⟩ := selectBlock (S.filter (A y) \ F) (T ∪ J ∪ K ∪ L ∪ P) q (by omega)
  refine ⟨x,v hx,y,v hy,z,h,w,u hw,xy,yz,wz,fun r => disjoint_left.mp dis hw (r ▸ hx),
    fun r => disjoint_left.mp dis hw (r ▸ hy),P,Q,∅,T,∅,J,K,L,r,g,empty_subset _,tt,empty_subset _,
    jj,k,l,pc,qc,rfl,tc,rfl,jc,kc,lc,?_⟩
  simp only [union_empty]
  rw [show P ∪ Q ∪ T ∪ J ∪ K ∪ L = T ∪ J ∪ K ∪ L ∪ P ∪ Q by ac_rfl]
  omega
end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

/-- Two independent colorings can share the selected color when their
vertices in U and W can each pay for the opposite orientation. -/
theorem contactSaving (o : Asym A) (u : U ⊆ S) (v : W ⊆ S) (dis : Disjoint U W)
    (out : ∀ t ∈ W, p+q+s+(b+c+d)+3 ≤ (S.filter (A t)).card)
    (inc : ∀ t ∈ U, p+q+s+(b+c+d)+3 ≤ (S.filter (flip A t)).card)
    {f g : V → ℕ} (hf : Good A (D \ W) (2*m+2+1) f) (hg : Good A (D \ U) (2*n+2+1) g)
    {i j : ℕ} (hi : i < 2*m+2+1) (hj : j < 2*n+2+1)
    (left : ∀ z ∈ U, f z = i → s ≤ (U.filter (A z)).card ∧
      ∃ w ∈ U, A w z ∧ s+1 ≤ (U.filter (A w)).card)
    (right : ∀ y ∈ W, g y = j → b+c+2 ≤ (W.filter (flip A y)).card ∧
      ∃ t ∈ W, A t y ∧ b+1 ≤ (W.filter (flip A t)).card)
    (no : ¬BendRealized A S p q 0 s 0 b c d) : Paint A D (2*(m+n)+5) := by
  rw [show 2*(m+n)+5 = 2*m+2+(2*n+2)+1 by omega]
  apply saveByGap dis hf hg hi hj
  intro z l y k fi gj e
  obtain ⟨sz,w,r,wz,sw⟩ := left z l fi
  obtain ⟨dy,t,a,ty,dt⟩ := right y k gj
  apply no
  rcases e with zy|yz
  · exact centralContact o u v dis out inc a l ty zy dt (.inr ⟨k,dy,sz⟩)
  exact centralContact o u v dis out inc k r yz wz (by omega) (.inl ⟨l,sw⟩)

theorem countedBarrier (o : Asym A) (fm : p+q+r+s=m) (bn : a+b+c+d=n)
    (high : ¬Paint A S (2*(m+n)+5)) (no : ¬BendRealized A S p q r s a b c d) :
    ∃ D ⊆ S, ∃ U ⊆ D, ∃ W ⊆ D, Disjoint U W ∧
      ¬Paint A D (2*(m+n)+5) ∧ Linked A D U W (2*m+2) (2*n+2) ∧
      (2*m+3)*(2*n+3) ≤ (contacts A U W).card := by
  obtain ⟨D,k,U,l,W,h,j,_,_,u,v,t,z⟩ := linkedBarrier o fm bn high no
  exact ⟨D,k,U,l,W,h,j,fun f => t (f.mono Subset.rfl (by omega)),z,contactCount z u v⟩
end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

theorem reserveEither (sum : p+q+r=m) (hp : 0 < p) (hr : 0 < r)
    (hx : m ≤ X.card+1) (hy : q ≤ Y.card) (hz : m ≤ Z.card+1)
    (j : t ∈ X) (k : t ∉ Z) : Blocks X Y Z p q r := by
  by_cases a : t ∈ Y
  · by_cases h : 0 < q
    · have u : Blocks X Z Y p r q := Blocks.reserve (by omega) (by omega) hy h a k
      exact u.rotate.swapXZ
    have : q = 0 := by omega
    subst q
    have u : Blocks X (∅ : Finset V) Z p 0 r :=
      Blocks.extra (by omega) (by simp) (by omega) hp j (notMem_empty _) k
    obtain ⟨P,Q,R,s,_,v,b,c,d,e⟩ := u
    rw [card_eq_zero.mp c] at e
    exact ⟨P,∅,R,s,empty_subset _,v,b,rfl,d,e⟩
  exact Blocks.extra (by omega) hy (by omega) hp j a k

noncomputable def completeLow (A : V → V → Prop) (U B : Finset V) (m : ℕ) :=
  (U \ B).filter fun z => m ≤ ((U \ B).filter (A z)).card+1

theorem forkLock (o : Asym A) (sum : p+q+r=m) (hp : 0 < p) (hr : 0 < r)
    (no : ¬ OutFork A U p q r)
    (sub : B ⊆ U) (big : ∀ i ∈ B, m ≤ (U.filter (A i)).card)
    (low : ∀ i ∈ U \ B, (U.filter (A i)).card < m)
    (u : x ∈ B) (v : y ∈ B) (e : A y x)
    (i : z ∈ completeLow A U B m) (g : A y z) :
    A x z ∧ ∀ t ∈ U, A x t → t ≠ z → A z t := by
  obtain ⟨j,l⟩ := mem_filter.mp i
  obtain ⟨k,nz⟩ := mem_sdiff.mp j
  have d : x ≠ z := fun a => nz (a ▸ u)
  have f := big x u
  have b := big y v
  have inc := filter_subset_filter (A z) (show U \ B ⊆ U from sdiff_subset)
  have c := card_le_card inc
  have a := low z j
  have nt : ¬A z x := by
    intro t
    have eq := eq_of_subset_of_card_le inc (by omega)
    have h : x ∈ U.filter (A z) := mem_filter.mpr ⟨sub u,t⟩
    rw [← eq] at h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 u
  constructor
  · by_contra r
    exact no (forkStrong o sum hp hr (sub u) (sub v) k d e g f b (by omega) r (fun _ => nt))
  intro t it xt tz
  by_contra zt
  have xi : m-1 ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o e (by omega) (by omega)
  have yi : q ≤ (U.filter (A y) \ {z,x,y}).card := by
    rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
    exact roomTwo o q (by omega)
  have zi : m-1 ≤ (U.filter (A z) \ {z,x,y}).card := by
    rw [insert_comm z x]
    exact threeRoom o g (by omega) (fun _ => nt)
  have ty : t ≠ y := fun h => o _ _ e (h ▸ xt)
  have h : t ∈ U.filter (A x) \ {z,x,y} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨it,xt⟩,by simp [tz,ty,(o.ne xt).symm]⟩
  exact no ⟨x,sub u,y,sub v,z,k,d,e,g,reserveEither sum hp hr (by omega) yi (by omega)
    h (fun j => zt (mem_filter.mp (mem_sdiff.mp j).1).2)⟩
end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

def scopedColor (A : V → V → Prop) (B : Finset V) (f : V → ℕ) (n : ℕ) (C : Finset V) := ∃ g : V → ℕ, (∀ x ∈ C, g x < n) ∧
    (∀ x ∈ C, ∀ y ∈ C, A x y → g x ≠ g y) ∧
    ∀ x ∈ C, ∀ y ∈ B, A x y ∨ A y x → g x ≠ f y

theorem scopedCore (o : Asym A) {f : V → ℕ} (no : ¬scopedColor A B f n S) :
    ∃ K ⊆ S, ¬scopedColor A B f n K ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ T : Finset ℕ,
      (∀ y ∈ B, A x y ∨ A y x → f y ∈ T) → n ≤ bothDeg A K x + T.card := by
  let col := scopedColor A B f n
  obtain ⟨C,u,mini⟩ := exists_min_image ((S).powerset.filter fun Z => ¬col Z)
    Finset.card ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,no⟩⟩
  obtain ⟨s,q⟩ := mem_filter.mp u
  have inc := mem_powerset.mp s
  refine ⟨C,inc,q,?_,?_⟩
  · by_contra! h
    subst C
    exact q ⟨fun _ => 0,by simp,by simp,by simp⟩
  intro x m T cover
  have small : col (C.erase x) := by
    by_contra h
    have := mini _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),h⟩)
    exact (not_lt.mpr this) (card_lt_card (erase_ssubset m))
  obtain ⟨g,b,h,e⟩ := small
  let D := C.filter (A x) ∪ C.filter (flip A x)
  by_contra! a
  have bound : (D.image g ∪ T).card < (range n).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (card_union_le _ _)) _)) a
  obtain ⟨j,t,k⟩ := exists_mem_notMem_of_card_lt_card bound
  have ok (z) (v : z ∈ D) : g z ≠ j := fun eq =>
    k (mem_union_left _ (mem_image.mpr ⟨z,v,eq⟩))
  apply q
  refine ⟨Function.update g x j,?_,?_,?_⟩
  · intro y u
    by_cases d : y = x
    · subst y; rw [Function.update_self]; exact mem_range.mp t
    rw [Function.update_of_ne d]
    exact b _ (mem_erase.mpr ⟨d,u⟩)
  · intro y u z v r
    by_cases d : y = x
    · subst y
      rw [Function.update_self,Function.update_of_ne (o.ne r).symm]
      exact (ok z (mem_union_left _ (mem_filter.mpr ⟨v,r⟩))).symm
    rw [Function.update_of_ne d]
    by_cases i : z = x
    · subst z
      rw [Function.update_self]
      exact ok y (mem_union_right _ (mem_filter.mpr ⟨u,r⟩))
    rw [Function.update_of_ne i]
    exact h _ (mem_erase.mpr ⟨d,u⟩) _ (mem_erase.mpr ⟨i,v⟩) r
  intro y u z v r
  by_cases d : y = x
  · subst y
    rw [Function.update_self]
    exact fun eq => k (mem_union_right _ (eq.symm ▸ cover z v r))
  rw [Function.update_of_ne d]
  exact e _ (mem_erase.mpr ⟨d,u⟩) z v r



theorem mergeScoped {f : V → ℕ} (g : Good A B n f)
    (col : scopedColor A B f n (U \ B)) :
    ∃ h, Good A U n h ∧ ∀ x ∈ B, h x = f x := by
  obtain ⟨lim,good⟩ := g
  obtain ⟨g,h,e,b⟩ := col

  refine ⟨fun x => if x ∈ B then f x else g x,⟨?_,?_⟩,fun x i => if_pos i⟩
  · intro x u
    dsimp only
    split
    next i => exact lim x i
    next i => exact h x (mem_sdiff.mpr ⟨u,i⟩)
  intro x u y v a
  dsimp only
  split_ifs with i j j
  · exact good x i y j a
  · exact (b y (mem_sdiff.mpr ⟨v,j⟩) x i (.inr a)).symm
  · exact b x (mem_sdiff.mpr ⟨u,i⟩) y j (.inl a)
  exact e x (mem_sdiff.mpr ⟨u,i⟩) y (mem_sdiff.mpr ⟨v,j⟩) a

end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

theorem extendSparse (o : Asym A) (sub : X ⊆ B)
    (small : ∀ x ∈ B, (B.filter (A x)).card ≤ 1)
    (closed : ∀ x ∈ X, ∀ y ∈ B, A x y → y ∈ X)
    {f : V → ℕ} (col : Good A X 3 f) : ∃ h, Good A B 3 h ∧ ∀ x ∈ X, h x = f x := by
  apply mergeScoped col
  by_contra bad
  obtain ⟨K,k,_,live,deg⟩ := scopedCore o bad
  have lt (x) (u : x ∈ K) : 2*(K.filter (A x)).card < bothDeg A K x := by
    obtain ⟨i,e⟩ := mem_sdiff.mp (k u)
    have s := small x i
    have b := (card_le_card (filter_subset_filter (A x) (k.trans sdiff_subset))).trans s
    by_cases h : ∃ y ∈ X, A x y
    · obtain ⟨y,j,r⟩ := h
      have z : K.filter (A x) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t l
        obtain ⟨v,g⟩ := mem_filter.mp l
        have a := card_le_one.mp s y (mem_filter.mpr ⟨sub j,r⟩) t
          (mem_filter.mpr ⟨(mem_sdiff.mp (k v)).1,g⟩)
        exact (mem_sdiff.mp (k v)).2 (a ▸ j)
      have d := deg x u {f y} (by
        intro t l g
        have a := card_le_one.mp s y (mem_filter.mpr ⟨sub j,r⟩) t
          (mem_filter.mpr ⟨sub l,g.resolve_right (fun tx => e (closed t l x i tx))⟩)
        simp [a])
      rw [card_singleton] at d
      rw [z,card_empty];omega
    have d := deg x u ∅ (fun y v g => (h ⟨y,v,g.resolve_right
      (fun yx => e (closed y v x i yx))⟩).elim)
    rw [card_empty] at d
    omega
  have h := sum_lt_sum_of_nonempty live lt
  rw [← mul_sum,bothMass] at h
  exact (lt_irrefl _ h)

def sinksAt (A : V → V → Prop) (B : Finset V) (x : V) := ∀ y ∈ B, ¬A x y

theorem sinkPalette (o : Asym A) (small : ∀ x ∈ B, (B.filter (A x)).card ≤ 1)
    (request : V → ℕ) (valid : ∀ x, request x = 1 ∨ request x = 2) :
    ∃ h, Good A B 3 h ∧ (∀ x ∈ B, sinksAt A B x → h x = 0) ∧
      (∀ x ∈ B, ∀ y ∈ B, A x y → sinksAt A B y → h x = request x) := by
  let X := B.filter fun x => sinksAt A B x ∨ ∃ y ∈ B, A x y ∧ sinksAt A B y
  let f (x : V) := if sinksAt A B x then 0 else request x
  have sub : X ⊆ B := filter_subset _ _
  have lock (x) (u : x ∈ X) (y) (v : y ∈ B) (e : A x y) : sinksAt A B y := by
    obtain ⟨i,j⟩ := mem_filter.mp u
    obtain ⟨z,k,g,h⟩ := j.resolve_left (fun t => t y v e)
    have d := card_le_one.mp (small x i) z (mem_filter.mpr ⟨k,g⟩) y (mem_filter.mpr ⟨v,e⟩)
    exact d ▸ h
  have col : Good A X 3 f := by
    constructor
    · intro x _
      have := valid x
      unfold f;split <;> omega
    intro x u y v e
    have t : ¬sinksAt A B x := fun b => b y (sub v) e
    have := valid x
    unfold f
    rw [if_neg t,if_pos (lock x u y (sub v) e)]
    omega
  obtain ⟨h,c,j⟩ := extendSparse o sub small (fun x u y v e =>
    mem_filter.mpr ⟨v,.inl (lock x u y v e)⟩) col
  refine ⟨h,c,?_,?_⟩
  · intro x i b
    exact (j x (mem_filter.mpr ⟨i,.inl b⟩)).trans (if_pos b)
  intro x i y k e b
  exact (j x (mem_filter.mpr ⟨i,.inr ⟨y,k,e,b⟩⟩)).trans
    (if_neg (show ¬sinksAt A B x from fun t => t y k e))
end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

theorem forkConstraints (o : Asym A) (sum : p+q+r=m) (hp : 0 < p) (hr : 0 < r)
    (no : ¬OutFork A U p q r)
    (sub : B ⊆ U) (big : ∀ i ∈ B, m ≤ (U.filter (A i)).card)
    (low : ∀ i ∈ U \ B, (U.filter (A i)).card < m) :
    (∀ y ∈ B, (B.filter (A y)).card ≤ 1) ∧
    (∀ y ∈ B, ¬sinksAt A B y → ∀ z ∈ completeLow A U B m, A y z →
      (∃ x ∈ B, A y x ∧ sinksAt A B x) ∧
      ∀ t ∈ completeLow A U B m, A y t → z = t) := by
  constructor
  · intro y j
    apply card_le_one.mpr
    intro x l z t
    obtain ⟨i,e⟩ := mem_filter.mp l
    obtain ⟨k,g⟩ := mem_filter.mp t
    by_contra d
    have xx := big x i
    have yy := big y j
    have zz := big z k
    by_cases a : A x z
    · exact no (forkStrong o sum hp hr (sub k) (sub j) (sub i) (Ne.symm d) g e zz yy
        (by omega) (o _ _ a) (by omega))
    exact no (forkStrong o sum hp hr (sub i) (sub j) (sub k) d e g xx yy
      (by omega) a (by omega))
  intro y v h z i g
  unfold sinksAt at h
  push Not at h
  obtain ⟨x,u,e⟩ := h
  have key := forkLock o sum hp hr no sub big low u v e i g
  obtain ⟨j,l⟩ := mem_filter.mp i
  obtain ⟨k,nz⟩ := mem_sdiff.mp j
  constructor
  · refine ⟨x,u,e,?_⟩
    intro t r xt
    have zt := key.2 t (sub r) xt (fun f => nz (f ▸ r))
    have inc := filter_subset_filter (A z) (show U \ B ⊆ U from sdiff_subset)
    have := card_le_card inc
    have := low z j
    have eq := eq_of_subset_of_card_le inc (by omega)
    have a : t ∈ U.filter (A z) := mem_filter.mpr ⟨sub r,zt⟩
    rw [← eq] at a
    exact (mem_sdiff.mp (mem_filter.mp a).1).2 r
  intro t r yt
  have key' := forkLock o sum hp hr no sub big low u v e r yt
  have ti := (mem_sdiff.mp (mem_filter.mp r).1).1
  by_contra d
  exact o z t (key.2 t ti key'.1 (Ne.symm d)) (key'.2 z k key.1 d)

theorem lowExtension (o : Asym A) (hm : 2 ≤ m) (sub : B ⊆ U)
    (low : ∀ i ∈ U \ B, (U.filter (A i)).card < m)
    {f g : V → ℕ} (col : Good A B 3 f) (paint : Good A (U \ B) (2*m-1) g)
    (budget : ∀ x ∈ completeLow A U B m, ∃ j : ℕ, ∀ y ∈ B, A y x → f y = 0 ∨ f y = j)
    (avoid : ∀ x ∈ completeLow A U B m, ∀ y ∈ B, A y x → g x+1 ≠ f y) :
    Paint A U (2*m) := by
  by_contra bad
  have fail : ¬scopedColor A B f (2*m) (U \ B) := by
    intro t
    have hf : Good A B (2*m) f := ⟨fun x i => by have := col.1 x i;omega,col.2⟩
    obtain ⟨h,k,_⟩ := mergeScoped hf t
    exact bad ⟨h,k⟩
  obtain ⟨K,k,no,_,deg⟩ := scopedCore o fail
  have full (x) (i : x ∈ K) (a : m ≤ (K.filter (A x)).card+1) :
      x ∈ completeLow A U B m ∧ ∀ y ∈ B, ¬A x y := by
    have s := filter_subset_filter (A x) k
    have t := filter_subset_filter (A x) (show U \ B ⊆ U from sdiff_subset)
    have := card_le_card s
    have := low x (k i)
    have e := eq_of_subset_of_card_le t (by omega)
    refine ⟨mem_filter.mpr ⟨k i,by omega⟩,?_⟩
    intro y v xy
    by_cases yU : y ∈ U
    · have h : y ∈ U.filter (A x) := mem_filter.mpr ⟨yU,xy⟩
      rw [← e] at h
      exact (mem_sdiff.mp (mem_filter.mp h).1).2 v
    exact yU (sub v)
  have cap (x) (i : x ∈ K) : (K.filter (A x)).card < m :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter _ (k.trans sdiff_subset))) (low x (k i))
  have cost (x) (i : x ∈ K) : 2*(K.filter (A x)).card ≤ bothDeg A K x := by
    by_cases a : m ≤ (K.filter (A x)).card+1
    · obtain ⟨j,b⟩ := budget x (full x i a).1
      have h := deg x i {0,j} (fun y v e => by
        simpa only [mem_insert,mem_singleton] using b y v (e.resolve_left ((full x i a).2 y v)))
      have := card_insert_le 0 {j}
      rw [card_singleton] at this
      have := cap x i
      omega
    have t := deg x i (range 3) (fun y v _ => mem_range.mpr (col.1 y v))
    rw [card_range] at t
    omega
  have eq := (sum_eq_sum_iff_of_le cost).mp (by rw [← mul_sum,bothMass];rfl)
  apply no
  refine ⟨fun x => g x+1,fun x i => by dsimp only;have := paint.1 x (k i);omega,
    fun x i y v e h => paint.2 x (k i) y (k v) e (Nat.add_right_cancel h),?_⟩
  intro x i y v e
  have t := deg x i (range 3) (fun y v _ => mem_range.mpr (col.1 y v))
  rw [card_range] at t
  have := eq x i
  obtain ⟨a,b⟩ := full x i (by omega)
  exact avoid x a y v (e.resolve_left (b y v))
end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

theorem forkSaving (o : Asym A) (sum : p+q+r=m) (hp : 0 < p) (hr : 0 < r)
    (no : ¬OutFork A U p q r) : Paint A U (2*m) := by
  let B := U.filter fun y => m ≤ (U.filter (A y)).card
  have sub : B ⊆ U := filter_subset _ _
  have big (y) (i : y ∈ B) : m ≤ (U.filter (A y)).card := (mem_filter.mp i).2
  have low (i) (u : i ∈ U \ B) : (U.filter (A i)).card < m :=
    lt_of_not_ge fun h => (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,h⟩)
  obtain ⟨small,key⟩ := forkConstraints o sum hp hr no sub big low
  have pc : Paint A (U \ B) (2*m-1) := by
    apply Paint.mono (boundedOutPaint (U := U \ B) (m := m-1) o ?_) Subset.rfl (by omega)
    intro i u
    have := low i u
    have := card_le_card (filter_subset_filter (A i) (show U \ B ⊆ U from sdiff_subset))
    omega
  obtain ⟨g,paint⟩ := pc
  let choose (y : V) := if ∃ z ∈ completeLow A U B m, A y z ∧ g z = 0 then 2 else 1
  obtain ⟨f,col,base,step⟩ := sinkPalette o small choose (by intro y;unfold choose;split <;> simp)
  have bill (x) (i : x ∈ completeLow A U B m) (y) (v : y ∈ B) (e : A y x) :
      f y = 0 ∨ f y = if g x = 0 then 2 else 1 := by
    by_cases h : sinksAt A B y
    · exact .inl (base y v h)
    obtain ⟨⟨t,k,yt,b⟩,unique⟩ := key y v h x i e
    right
    rw [step y v t k yt b]
    unfold choose
    by_cases a : g x = 0
    · rw [if_pos (show ∃ z ∈ completeLow A U B m, A y z ∧ g z = 0 from ⟨x,i,e,a⟩),if_pos a]
    rw [if_neg _,if_neg a]
    rintro ⟨z,j,r,p⟩
    exact a ((unique z j r).symm ▸ p)
  apply lowExtension o (by omega : 2 ≤ m) sub low col (g := g) paint
  · exact fun x i => ⟨_,bill x i⟩
  intro x i y v e
  rcases bill x i y v e with h|h
  · omega
  split at h <;> omega

theorem reverseSaving (o : Asym A) (hd : 0 < d)
    (no : ¬BendOut A U true 0 b c d) : Paint A U (2*(b+c+d)+2) := by
  have miss : ¬OutFork A U (b+1) c d := by
    rintro ⟨x,u,y,v,z,t,e,g,l,P,Q,R,i,j,k,hp,hq,hr,size⟩
    have f : SourceRealized (flip (flip A)) U (b+1) c d 0 0 0 :=
      ⟨x,u,y,v,z,t,e,g,l,P,Q,R,∅,∅,∅,i,j,k,empty_subset _,empty_subset _,empty_subset _,
        hp,hq,hr,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
    exact no (bendOutBack (SourceRealized.extractFirst (A := flip A) f))
  exact (forkSaving o rfl (by omega) hd miss).mono Subset.rfl (by omega)

theorem terminalIncoming (o : Asym A) (hd : 0 < d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  by_cases h : a = 0
  · subst a
    have rev : Asym (flip A) := fun i j => o j i
    exact bendLayer o (fun _ => universalFront o) (fun _ => reverseSaving rev hd) (by omega) high
  exact bendFinal o _ _ _ _ _ _ _ _ (by unfold BendKnownC BackCheap;omega) high
end ChainStar

namespace ChainStar
open Finset BurrCross
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D U W S B K X Y Z : Finset V}
  {x y z w t : V} {a b c d p q r s m n : ℕ}

theorem terminalGap (o : Asym A) (hd : 0 < d)
    (high : ¬Paint A S (2*(p+q+r+s+(0+b+c+d))+5)) :
    BendRealized A S p q r s 0 b c d := by
  obtain ⟨D,sub,h,deg⟩ := colorCore o high
  let U := D.filter (fun x => (D.filter (A x)).card ≤ p+q+r+s+(0+b+c+d)+2)
  have rev : Asym (flip A) := fun i j => o j i
  by_contra no
  have start : Paint A U (2*(p+q+r+s)+3) := by
    apply universalFront (p:=p) (q:=q) (r:=r) (s:=s) o
    intro copied
    apply no
    apply bendFront o ((filter_subset _ _).trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_filter.mp l
    have i := deg x u
    unfold bothDeg at i
    have := card_le_card (filter_subset_filter (flip A x) sub)
    omega
  have finish : Paint (flip A) (D \ U) (2*(b+c+d)+2) := by
    apply reverseSaving (b:=b) (c:=c) rev hd
    intro copied
    apply no
    apply bendBack o (sdiff_subset.trans sub) copied
    intro x l
    obtain ⟨u,t⟩ := mem_sdiff.mp l
    have i : ¬(D.filter (A x)).card ≤ p+q+r+s+(0+b+c+d)+2 :=
      fun e => t (mem_filter.mpr ⟨u,e⟩)
    have := card_le_card (filter_subset_filter (A x) sub)

    omega
  have cut : D \ (D \ U) ⊆ U := by
    intro x i
    exact Classical.byContradiction fun k => (mem_sdiff.mp i).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,k⟩)
  obtain ⟨f,hf⟩ := start.mono cut (le_refl _)
  obtain ⟨g,hg,cg⟩ := finish.rev
  have cheap := saveByGap (D := D) (U := U) (W := D \ U) (a := 2*(p+q+r+s)+2)
    (b := 2*(b+c+d)+2) (f := f) (g := g) (disjoint_left.mpr (fun _ i j => (mem_sdiff.mp j).2 i)) hf
    ⟨fun x u => Nat.lt_succ_of_lt (hg x u),cg⟩ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (fun _ _ y i _ eq => False.elim ((hg y i).ne eq))
  exact h (cheap.mono Subset.rfl (by omega))

def BendKnown12 (p q r s a b c d : ℕ) : Prop :=
  BendKnownC p q r s a b c d ∨ 0 < d

theorem bendTwelve (o : Asym A) (p q r s a b c d : ℕ) (ok : BendKnown12 p q r s a b c d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  rcases ok with ok|hd
  · exact bendFinal o _ _ _ _ _ _ _ _ ok high
  exact terminalIncoming o hd high

theorem residualTwelve (o : Asym A) (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5))
    (no : ¬BendRealized A S p q r s a b c d) :
    r=0 ∧ d=0 ∧ s>0 ∧ ((a=0 ∧ p>0 ∧ 0<b+c) ∨ (a=1 ∧ b=0)) := by
  have h : ¬BendKnown12 p q r s a b c d := fun k => no (bendTwelve o _ _ _ _ _ _ _ _ k high)
  unfold BendKnown12 BendKnownC BackCheap at h
  omega
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S B K : Finset V}
  {p q r s a b c d m n : ℕ} {x y z w t : V}

/-- When the endpoint needs at least two leaves, the parent may
have exactly m successors. All of its other successors are forced. -/
theorem sideLock (o : Asym A) (sum : p+q = m) (hp : 2 ≤ p)
    (no : ¬OutFork A U p q 0)
    (u : x ∈ U) (v : y ∈ U) (yx : A y x)
    (dx : m ≤ (U.filter (A x)).card) (dy : m ≤ (U.filter (A y)).card) :
    (U.filter (A x)).card = m ∧ ∀ z ∈ U, A y z → z ≠ x → A x z := by
  have aux (z) (t : z ∈ U) (g : A y z) (d : z ≠ x) :
      (U.filter (A x)).card = m ∧ A x z := by
    have h : q ≤ (U.filter (A y) \ {z,x,y}).card := by
      rw [show ({z,x,y} : Finset V) = {z,y,x} by ext; simp; tauto]
      exact roomTwo o q (by omega)
    by_contra bad
    have l : m ≤ (U.filter (A x) \ {z,x,y}).card :=
      threeRoom o yx dx (fun e f => bad ⟨e,f⟩)
    exact no ⟨x,u,y,v,z,t,d.symm,yx,g,Blocks.greedy (by omega) (by omega) (by omega)⟩
  obtain ⟨z,t,h⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (U.filter (A y)).card by rw [card_singleton]; omega)
  exact ⟨(aux z (mem_filter.mp t).1 (mem_filter.mp t).2
    (fun e => h (mem_singleton.mpr e))).1,fun z i g d => (aux z i g d).2⟩

/-- Taking the high successor x as the empty endpoint leaves a private
place at the parent. Two other large successors would have to form a digon. -/
theorem sideSecond (o : Asym A) (sum : p+q = m) (hp : 2 ≤ p) (hq : 0 < q)
    (no : ¬OutFork A U p q 0)
    (u : x ∈ U) (v : y ∈ U) (yx : A y x)
    (dx : m ≤ (U.filter (A x)).card) (dy : m ≤ (U.filter (A y)).card)
    (i : z ∈ U) (g : A y z) (d : z ≠ x) (dz : m ≤ (U.filter (A z)).card+1)
    (j : t ∈ U) (e : A y t) (f : t ≠ x) (l : t ≠ z) : A z t := by
  by_contra nt
  have xz := (sideLock o sum hp no u v yx dx dy).2 z i g d
  have a : m-1 ≤ (U.filter (A z) \ {x,z,y}).card :=
    threeRoom o g (by omega) (fun _ => o _ _ xz)
  have b : q ≤ (U.filter (A y) \ {x,z,y}).card := by
    rw [show ({x,z,y} : Finset V) = {x,y,z} by ext; simp; tauto]
    exact roomTwo o q (by omega)
  have r : t ∈ U.filter (A y) \ {x,z,y} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨j,e⟩,by simp [f,l,(o.ne e).symm]⟩
  have h : Blocks (U.filter (A x) \ {x,z,y}) (U.filter (A z) \ {x,z,y})
      (U.filter (A y) \ {x,z,y}) 0 p q :=
    Blocks.reserve (by rw [insert_comm x z]; exact roomTwo o _ (by omega)) (by omega) b hq r
      (fun k => nt (mem_filter.mp (mem_sdiff.mp k).1).2)
  exact no ⟨z,i,y,v,x,u,d,g,yx,h.rotate⟩
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {K : Finset V} {m : ℕ}

/-- A two-threshold count. Each arc pays 4(m-2), plus three units if
its head is near the top and two more if it is at the top. -/
theorem sideMass (hm : 3 ≤ m) (live : K.Nonempty)
    (deg : ∀ x ∈ K, 2*m-1 ≤ bothDeg A K x)
    (cap : ∀ x ∈ K, (K.filter (A x)).card ≤ m)
    (one : ∀ x ∈ K, m ≤ (K.filter (A x)).card →
      ((K.filter fun t => m ≤ (K.filter (A t)).card).filter (A x)).card ≤ 1)
    (two : ∀ x ∈ K, m ≤ (K.filter (A x)).card →
      ((K.filter fun t => m ≤ (K.filter (A t)).card+1).filter (A x)).card ≤ 2) : False := by
  let H := K.filter fun t => m ≤ (K.filter (A t)).card
  let T := K.filter fun t => m ≤ (K.filter (A t)).card+1
  let a := 2*(m-2)
  let get (D : Finset V) (x : V) := if x ∈ D then (K.filter (flip A x)).card else 0
  have balance (D : Finset V) (sub : D ⊆ K) :
      ∑ x ∈ K, (D.filter (A x)).card = ∑ x ∈ K, get D x := by
    unfold get
    rw [← sum_filter,show K.filter (· ∈ D) = D by ext; simp; exact fun h => sub h]
    exact reverseCount A K D
  let send (x : V) := a * (2*(K.filter (A x)).card) +
    3*(T.filter (A x)).card + 2*(H.filter (A x)).card
  let recv (x : V) := a * bothDeg A K x + 3*get T x + 2*get H x
  have bal : ∑ x ∈ K, send x = ∑ x ∈ K, recv x := by
    unfold send recv
    simp only [sum_add_distrib,← mul_sum,bothMass,balance H (filter_subset _ _),
      balance T (filter_subset _ _)]
    rfl
  have step (x) (i : x ∈ K) : send x ≤ recv x ∧ (send x = recv x → x ∈ H) := by
    have c := cap x i
    have d := deg x i
    have b := d
    unfold bothDeg at b
    have ht := card_le_card (filter_subset_filter (A x) (show T ⊆ K from filter_subset _ _))
    have hh := card_le_card (filter_subset_filter (A x) (show H ⊆ K from filter_subset _ _))
    have aa : a = 2*(m-2) := rfl
    by_cases h : m ≤ (K.filter (A x)).card
    · have t : x ∈ T := mem_filter.mpr ⟨i,by omega⟩
      have u : x ∈ H := mem_filter.mpr ⟨i,h⟩
      have l : (T.filter (A x)).card ≤ 2 := two x i h
      have k : (H.filter (A x)).card ≤ 1 := one x i h
      have z := Nat.mul_le_mul_left a
        (show 2*(K.filter (A x)).card ≤ bothDeg A K x + 1 by omega)
      rw [Nat.mul_add,Nat.mul_one] at z
      refine ⟨?_,fun _ => u⟩
      simp only [send,recv,get,if_pos t,if_pos u]
      omega
    suffices send x < recv x from ⟨this.le,fun f => (this.ne f).elim⟩
    by_cases t : m ≤ (K.filter (A x)).card+1
    · have u : x ∈ T := mem_filter.mpr ⟨i,t⟩
      have z := Nat.mul_le_mul_left a
        (show 2*(K.filter (A x)).card+1 ≤ bothDeg A K x by omega)
      rw [Nat.mul_add,Nat.mul_one] at z
      have g : get T x = (K.filter (flip A x)).card := if_pos u
      unfold send recv
      omega
    have z := Nat.mul_le_mul_left a
      (show 2*(K.filter (A x)).card+3 ≤ bothDeg A K x by omega)
    rw [Nat.mul_add] at z
    unfold send recv
    omega
  have eq := (sum_eq_sum_iff_of_le (fun x i => (step x i).1)).mp bal
  have kh : K ⊆ H := fun x i => (step x i).2 (eq x i)
  obtain ⟨x,i⟩ := live
  have h := (mem_filter.mp (show x ∈ K.filter fun t => m ≤ (K.filter (A t)).card from kh i)).2
  have l := (card_le_card (filter_subset_filter (A x) kh)).trans (one x i h)
  omega
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K : Finset V}
  {p q m : ℕ} {x y z : V}

/-- Delete just the sinks of the high subgraph. In the remainder the
outdegree is at most m, even for a parent with m+1 original successors. -/
theorem sideCap (o : Asym A) (sum : p+q = m) (hp : 2 ≤ p)
    (no : ¬OutFork A U p q 0) (sub : K ⊆ U)
    (nonsink : ∀ y ∈ K, m ≤ (U.filter (A y)).card →
      ∃ x ∈ U, A y x ∧ m ≤ (U.filter (A x)).card)
    (v : y ∈ K) : (K.filter (A y)).card ≤ m := by
  by_contra! bad
  have dy := bad.trans_le (card_le_card (filter_subset_filter (A y) sub))
  obtain ⟨x,u,e,dx⟩ := nonsink y v dy.le
  obtain ⟨full,cover⟩ := sideLock o sum hp no u (sub v) e dx dy.le
  have incl : (K.filter (A y)).erase x ⊆ U.filter (A x) := by
    intro z h
    obtain ⟨d,g⟩ := mem_erase.mp h
    obtain ⟨k,r⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨sub k,cover z (sub k) r d⟩
  have a := card_le_card incl
  have i : x ∈ K.filter (A y) := by
    by_contra b
    rw [erase_eq_of_notMem b] at a
    omega
  rw [card_erase_of_mem i] at a
  have eq := eq_of_subset_of_card_le incl (by rw [card_erase_of_mem i]; omega)
  obtain ⟨t,j,f,h⟩ := nonsink x (mem_filter.mp i).1 dx
  have l : t ∈ U.filter (A x) := mem_filter.mpr ⟨j,f⟩
  rw [← eq] at l
  have yt := (mem_filter.mp (mem_erase.mp l).2).2
  exact o _ _ f ((sideLock o sum hp no j (sub v) yt h dy.le).2 x u e (o.ne f))

/-- A one-sided fork with a nonempty central block and at least two
leaves at the loaded endpoint needs one color less than forkOnePaint. -/
theorem sideSaving (o : Asym A) (sum : p+q = m) (hp : 2 ≤ p) (hq : 0 < q)
    (no : ¬OutFork A U p q 0) : Paint A U (2*m) := by
  let B := U.filter fun x => m ≤ (U.filter (A x)).card
  let F := B.filter fun x => sinksAt A B x
  have paint : Paint A F 1 := by
    refine ⟨fun _ => 0,by simp,?_⟩
    intro x i y j xy
    exact ((mem_filter.mp i).2 y (mem_filter.mp j).1 xy).elim
  suffices Paint A (U \ F) (2*m-1) from (splitColors paint this).mono Subset.rfl (by omega)
  by_contra bad
  obtain ⟨K,s,notcol,deg⟩ := colorCore o bad
  have sub : K ⊆ U := s.trans sdiff_subset
  have live : K.Nonempty := by
    by_contra! h
    subst K
    exact notcol clear
  have nonsink (y) (v : y ∈ K) (dy : m ≤ (U.filter (A y)).card) :
      ∃ x ∈ U, A y x ∧ m ≤ (U.filter (A x)).card := by
    have h : ¬sinksAt A B y := fun t =>
      (mem_sdiff.mp (s v)).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨sub v,dy⟩,t⟩)
    unfold sinksAt at h
    push Not at h
    obtain ⟨x,i,e⟩ := h
    exact ⟨x,(mem_filter.mp i).1,e,(mem_filter.mp i).2⟩
  apply sideMass (by omega : 3 ≤ m) live deg (fun _ => sideCap o sum hp no sub nonsink)
  · intro y v dy
    have big := dy.trans (card_le_card (filter_subset_filter (A y) sub))
    apply card_le_one.mpr
    intro x i z j
    obtain ⟨l,e⟩ := mem_filter.mp i
    obtain ⟨t,g⟩ := mem_filter.mp j
    obtain ⟨u,dx⟩ := mem_filter.mp l
    obtain ⟨k,dz⟩ := mem_filter.mp t
    have dx' := dx.trans (card_le_card (filter_subset_filter (A x) sub))
    have dz' := dz.trans (card_le_card (filter_subset_filter (A z) sub))
    by_contra d
    exact o _ _ ((sideLock o sum hp no (sub u) (sub v) e dx' big).2 z (sub k) g (Ne.symm d))
      ((sideLock o sum hp no (sub k) (sub v) g dz' big).2 x (sub u) e d)
  intro y v dy
  have big := dy.trans (card_le_card (filter_subset_filter (A y) sub))
  obtain ⟨x,u,e,dx⟩ := nonsink y v big
  let T := (K.filter fun t => m ≤ (K.filter (A t)).card+1).filter (A y)
  have near (t) (i : t ∈ T.erase x) :
      t ∈ U ∧ A y t ∧ t ≠ x ∧ m ≤ (U.filter (A t)).card+1 := by
    obtain ⟨d,j⟩ := mem_erase.mp i
    obtain ⟨l,g⟩ := mem_filter.mp j
    obtain ⟨k,f⟩ := mem_filter.mp l
    exact ⟨sub k,g,d,f.trans (Nat.add_le_add_right
      (card_le_card (filter_subset_filter (A t) sub)) _)⟩
  have h : (T.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro z i t j
    obtain ⟨a,g,d,b⟩ := near z i
    obtain ⟨l,f,r,c⟩ := near t j
    by_contra ne
    exact o _ _ (sideSecond o sum hp hq no u (sub v) e dx big a g d b l f r (Ne.symm ne))
      (sideSecond o sum hp hq no u (sub v) e dx big l f r c a g d ne)
  change T.card ≤ 2
  by_cases k : x ∈ T
  · rw [card_erase_of_mem k] at h
    omega
  rw [erase_eq_of_notMem k] at h
  omega
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U K H : Finset V} {m : ℕ} {x y z : V}

/-- With no central leaves every predecessor, of any degree, is constrained. -/
theorem bareLock (o : Asym A) (no : ¬OutFork A U m 0 0)
    (u : x ∈ U) (v : y ∈ U) (yx : A y x)
    (dx : m ≤ (U.filter (A x)).card)
    (i : z ∈ U) (g : A y z) (d : z ≠ x) : A x z := by
  by_contra h
  have a : m ≤ (U.filter (A x) \ {z,x,y}).card := threeRoom o yx dx (fun _ => h)
  exact no ⟨x,u,y,v,z,i,d.symm,yx,g,Blocks.greedy (by omega) (by omega) (by omega)⟩

/-- Equality at the smallest possible degree m = 3 would give a low
target with at least four predecessors, but it has exactly three. -/
theorem bareEquality (o : Asym A) (live : K.Nonempty)
    (sub : H ⊆ K)
    (rule : ∀ y ∈ K, ∀ x ∈ H, A y x → ∀ z ∈ K, A y z → z ≠ x → A x z)
    (one : ∀ y ∈ K, (H.filter (A y)).card = 1)
    (full : ∀ y ∈ K, y ∉ H → (K.filter (A y)).card = 2 ∧ (K.filter (flip A y)).card = 3)
    (big : ∀ y ∈ H, 3 ≤ (K.filter (A y)).card) : False := by
  have step (y) (i : y ∈ K) : ∃ x ∈ H, A y x := by
    obtain ⟨x,k⟩ := card_pos.mp (show 0 < (H.filter (A y)).card by rw [one _ i]; decide)
    exact ⟨x,mem_filter.mp k⟩
  have other (y) (i : y ∈ K) : ∃ z ∈ K, z ∉ H ∧ A y z := by
    have a : 2 ≤ (K.filter (A y)).card := by
      by_cases h : y ∈ H
      · exact le_trans (by decide : 2 ≤ 3) (big y h)
      exact (full y i h).1.ge
    obtain ⟨z,j,h⟩ := exists_mem_notMem_of_card_lt_card
      (show (H.filter (A y)).card < (K.filter (A y)).card by rw [one _ i]; omega)
    obtain ⟨k,e⟩ := mem_filter.mp j
    exact ⟨z,k,fun f => h (mem_filter.mpr ⟨f,e⟩),e⟩
  obtain ⟨t,i⟩ := live
  obtain ⟨l,j,nl,_⟩ := other t i
  obtain ⟨z,k,nz,lz⟩ := other l j
  obtain ⟨y,v,ly⟩ := step l j
  obtain ⟨x,u,yx⟩ := step y (sub v)
  obtain ⟨w,r,xw⟩ := step x (sub u)
  have yz := rule l j y v ly z k lz (fun e => nz (e ▸ v))
  have xz := rule y (sub v) x u yx z k yz (fun e => nz (e ▸ u))
  have wz := rule x (sub u) w r xw z k xz (fun e => nz (e ▸ r))
  have yw : y ≠ w := fun e => o _ _ yx (e.symm ▸ xw)
  have hh : ({l,y,x,w} : Finset V) ⊆ K.filter (flip A z) := by
    intro a h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨j,lz⟩
    · exact mem_filter.mpr ⟨sub v,yz⟩
    · exact mem_filter.mpr ⟨sub u,xz⟩
    exact mem_filter.mpr ⟨sub r,wz⟩
  have lx : l ≠ x := fun e => nl (e ▸ u)
  have lw : l ≠ w := fun e => nl (e ▸ r)
  have b := card_le_card hh
  rw [(full z k nz).2,card_insert_of_notMem (by simp [o.ne ly,lx,lw]),
    card_insert_of_notMem (by simp [o.ne yx,yw]),card_insert_of_notMem (by simp [o.ne xw]),
    card_singleton] at b
  omega

theorem bareMass (o : Asym A) (hm : 3 ≤ m) (live : K.Nonempty)
    (deg : ∀ x ∈ K, 2*m-1 ≤ bothDeg A K x)
    (cap : ∀ x ∈ K, (K.filter (A x)).card ≤ m)
    (rule : ∀ y ∈ K, ∀ x ∈ K, m ≤ (K.filter (A x)).card → A y x →
      ∀ z ∈ K, A y z → z ≠ x → A x z) : False := by
  let H := K.filter fun x => m ≤ (K.filter (A x)).card
  have sub : H ⊆ K := filter_subset _ _
  have lock (y) (i : y ∈ K) (x) (j : x ∈ H) :=
    rule y i x (sub j) (mem_filter.mp j).2
  have one (y) (i : y ∈ K) : (H.filter (A y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x u z t
    obtain ⟨j,e⟩ := mem_filter.mp u
    obtain ⟨k,g⟩ := mem_filter.mp t
    by_contra ne
    exact o _ _ (lock y i x j e z (sub k) g (Ne.symm ne)) (lock y i z k g x (sub j) e ne)
  let get (x : V) := if x ∈ H then (K.filter (flip A x)).card else 0
  have bal : ∑ x ∈ K, (2*(K.filter (A x)).card + (H.filter (A x)).card) =
      ∑ x ∈ K, (bothDeg A K x + get x) := by
    unfold get
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,bothMass,← sum_filter,
      show K.filter (· ∈ H) = H by ext; simp; exact fun h => sub h]
    exact congrArg (_ + ·) (reverseCount A K H)
  have eq (x) (i : x ∈ K) :
      2*(K.filter (A x)).card + (H.filter (A x)).card = bothDeg A K x + get x := by
    refine (sum_eq_sum_iff_of_le ?_).mp bal x i
    intro y j
    have a := one y j
    have b := deg y j
    have c := cap y j
    unfold get; unfold bothDeg at b ⊢
    by_cases h : y ∈ H
    · rw [if_pos h];omega
    have f : ¬m ≤ (K.filter (A y)).card := fun e => h (mem_filter.mpr ⟨j,e⟩)
    rw [if_neg h];omega
  have sharp (x) (i : x ∈ K) :
      (H.filter (A x)).card = 1 ∧ (x ∈ H → m=3) ∧
        (x ∉ H → (K.filter (A x)).card+1=m ∧ (K.filter (flip A x)).card=m) := by
    have a := one x i
    have b := deg x i
    have c := cap x i
    have d := eq x i
    unfold get at d
    unfold bothDeg at b d
    by_cases h : x ∈ H
    · rw [if_pos h] at d; refine ⟨by omega,fun _ => by omega,fun f => (f h).elim⟩
    have f : ¬m ≤ (K.filter (A x)).card := fun e => h (mem_filter.mpr ⟨i,e⟩)
    rw [if_neg h] at d; refine ⟨by omega,fun k => (h k).elim,fun _ => by omega⟩
  have me : m = 3 := by
    obtain ⟨x,i⟩ := live
    obtain ⟨y,j⟩ := card_pos.mp (show 0 < (H.filter (A x)).card by rw [(sharp x i).1];decide)
    have h := (mem_filter.mp j).1
    exact (sharp y (sub h)).2.1 h
  apply bareEquality o live sub lock (fun x i => (sharp x i).1)
  · intro x i j
    have := (sharp x i).2.2 j
    omega
  intro x i
  exact hm.trans (mem_filter.mp i).2

theorem bareSaving (o : Asym A) (hm : 3 ≤ m)
    (no : ¬OutFork A U m 0 0) : Paint A U (2*m) := by
  let B := U.filter fun x => m ≤ (U.filter (A x)).card
  let F := B.filter fun x => sinksAt A B x
  have paint : Paint A F 1 := by
    refine ⟨fun _ => 0,by simp,?_⟩
    intro x i y j xy
    exact ((mem_filter.mp i).2 y (mem_filter.mp j).1 xy).elim
  suffices Paint A (U \ F) (2*m-1) from (splitColors paint this).mono Subset.rfl (by omega)
  by_contra bad
  obtain ⟨K,s,notcol,deg⟩ := colorCore o bad
  have sub : K ⊆ U := s.trans sdiff_subset
  have live : K.Nonempty := by
    by_contra! h
    subst K
    exact notcol clear
  have nonsink (y) (v : y ∈ K) (dy : m ≤ (U.filter (A y)).card) :
      ∃ x ∈ U, A y x ∧ m ≤ (U.filter (A x)).card := by
    have h : ¬sinksAt A B y := fun t =>
      (mem_sdiff.mp (s v)).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨sub v,dy⟩,t⟩)
    unfold sinksAt at h
    push Not at h
    obtain ⟨x,i,e⟩ := h
    exact ⟨x,(mem_filter.mp i).1,e,(mem_filter.mp i).2⟩
  apply bareMass o hm live deg (fun _ => sideCap o (Nat.add_zero m) (by omega) no sub nonsink)
  intro y v x i h e z j g d
  exact bareLock o no (sub i) (sub v) e (h.trans
    (card_le_card (filter_subset_filter (A x) sub))) (sub j) g d
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {b m : ℕ}

theorem sidePartition (A : V → V → Prop) (L : Finset V) (i : U ⊆ S) :
    arcs A L (S \ U) + arcs A L U = arcs A L S := by
  rw [reverseCount A L (S \ U),reverseCount A L U,reverseCount A L S]
  exact sum_sdiff i

/-- The four-color endpoint is the restricted-list argument of our earlier
BurrRenew.forkSmall, transcribed here to make the proof self-contained. -/
theorem forkSmallSide (o : Asym A) (c : LeafCore A S U 2 b) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, A y x ∧ A y z ∧ x ≠ z ∧
      (2 < (S.filter (A x)).card ∨ 2 ≤ (S.filter (A x)).card ∧ ¬A x z) := by
  by_contra! bad
  let D (x) := (U.filter (A x)).card
  let H := U.filter (fun x => 2 < D x)
  let R (x) : ℕ := if ∃ z ∈ H, A z x ∨ A x z then 3 else 4
  have high (x) : D x ≤ (S.filter (A x)).card :=
    card_le_card (filter_subset_filter _ c.sub)
  have single (x) (u : x ∈ H) (y) (v : y ∈ U) (e : A y x) : D y ≤ 1 := by
    apply card_le_one.mpr
    have unique (z) (m : z ∈ U.filter (A y)) : z = x := by
      by_contra no
      obtain ⟨a,h⟩ := mem_filter.mp u
      obtain ⟨b,g⟩ := mem_filter.mp m
      exact h.not_ge ((high x).trans (bad _ a _ v _ b e g (Ne.symm no)).1)
    exact fun _ a _ b => (unique _ a).trans (unique _ b).symm
  have no : ¬RestrictedColor A (U \ H) R := by
    rintro ⟨f,range,good⟩
    apply c.high
    refine ⟨fun x => if x ∈ H then 3 else f x,?_,?_⟩
    · intro x m
      dsimp
      split
      · decide
      next h =>
        have l := range _ (mem_sdiff.mpr ⟨m,h⟩)
        unfold R at l
        split at l <;> omega
    intro x m y u e
    dsimp
    split_ifs with a b b
    · have := single _ b _ m e
      have t : 2 < D x := (mem_filter.mp a).2
      omega
    · have r := range _ (mem_sdiff.mpr ⟨u,b⟩)
      rw [show R y = 3 from if_pos ⟨x,a,.inl e⟩] at r
      omega
    · have r := range _ (mem_sdiff.mpr ⟨m,a⟩)
      rw [show R x = 3 from if_pos ⟨y,b,.inr e⟩] at r
      omega
    exact good _ (mem_sdiff.mpr ⟨m,a⟩) _ (mem_sdiff.mpr ⟨u,b⟩) e
  obtain ⟨C,s,hard,deg⟩ := restrictedCore o no
  have cu : C ⊆ U := s.trans sdiff_subset
  let M := C.filter (fun x => 2 ≤ (C.filter (A x)).card)
  let L := C \ M
  have mc : M ⊆ C := filter_subset _ _
  have lim (x) (m : x ∈ C) : D x ≤ 2 :=
    le_of_not_gt fun q => (mem_sdiff.mp (s m)).2 (mem_filter.mpr ⟨cu m,q⟩)
  have lower (x) (m : x ∈ M) : 2 ≤ D x :=
    (le_trans (mem_filter.mp m).2 (card_le_card (filter_subset_filter _ cu))) 
  have move (x) (m : x ∈ C) (y) (v : y ∈ M) (e : A x y) :
      ∀ z ∈ U.filter (A x), z ≠ y → A y z :=
    fun z h d => (bad _ (cu (mc v)) _ (cu m) _ (mem_filter.mp h).1 e
      (mem_filter.mp h).2 d.symm).2 ((lower _ v).trans (high y))
  have one (x) (m : x ∈ C) : (M.filter (A x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y v z w
    obtain ⟨a,e⟩ := mem_filter.mp v
    obtain ⟨b,f⟩ := mem_filter.mp w
    by_contra h
    exact o _ _ (move _ m _ a e _ (mem_filter.mpr ⟨cu (mc b),f⟩) (Ne.symm h))
      (move _ m _ b f _ (mem_filter.mpr ⟨cu (mc a),e⟩) h)
  have safe (x) (m : x ∈ M) (y) (v : y ∈ M) (e : A x y) : R x = 4 := by
    apply if_neg
    rintro ⟨z,w,h|h⟩
    · obtain ⟨zu,t⟩ := mem_filter.mp w
      have avoid : ¬A z y := fun g =>
        o _ _ e ((bad _ (cu (mc v)) _ zu _ (cu (mc m)) g h (o.ne e).symm).2
          ((lower _ v).trans (high y)))
      have small : (U.filter (A z)).erase x ⊆ (U.filter (A x)).erase y := by
        intro a l
        obtain ⟨d,r⟩ := mem_erase.mp l
        obtain ⟨u,g⟩ := mem_filter.mp r
        exact mem_erase.mpr ⟨fun h => avoid (h ▸ g),mem_filter.mpr ⟨u,
          (bad _ (cu (mc m)) _ zu _ u h g d.symm).2 ((lower _ m).trans (high x))⟩⟩
      have := card_erase_add_one (mem_filter.mpr ⟨cu (mc m),h⟩ : x ∈ U.filter (A z))
      have := card_erase_add_one (mem_filter.mpr ⟨cu (mc v),e⟩ : y ∈ U.filter (A x))
      have := card_le_card small
      have := lim _ (mc m)
      unfold D at *
      omega
    have := single _ w _ (cu (mc m)) h
    have := lower _ m
    omega

  have base (x) (m : x ∈ C) : 3 ≤ bothDeg A C x := by
    have := deg _ m
    unfold R at this
    split at this <;> omega
  have cap (x) (m : x ∈ M) : (C.filter (A x)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ cu)).trans (lim x (mc m))
  have cheap (x) (m : x ∈ L) : (C.filter (A x)).card ≤ 1 := by
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    by_contra! h
    exact t (mem_filter.mpr ⟨u,h⟩)
  have mh (x) (m : x ∈ M) : 1+(M.filter (A x)).card ≤ (C.filter (flip A x)).card := by
    have b := cap _ m
    have e := base _ (mc m)
    have l := one _ (mc m)
    unfold bothDeg at e
    by_cases a : 0 < (M.filter (A x)).card
    · obtain ⟨y,w⟩ := card_pos.mp a
      obtain ⟨v,g⟩ := mem_filter.mp w
      have := deg _ (mc m)
      rw [safe _ m _ v g] at this
      unfold bothDeg at this
      omega
    omega
  have lh (x) (m : x ∈ L) : 2 ≤ (C.filter (flip A x)).card := by
    have := cheap _ m
    have e := base _ (mem_sdiff.mp m).1
    unfold bothDeg at e
    omega
  have ma : M.card + arcs A M M ≤ arcs A C M := by
    have g := sum_le_sum mh
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at g
    rw [reverseCount A C M]
    exact g
  have la : L.card*2 ≤ arcs A C L := by
    have g := sum_le_sum lh
    rw [sum_const,smul_eq_mul] at g
    rw [reverseCount A C L]
    exact g
  have mu : arcs A M C ≤ M.card*2 := by
    have g := sum_le_sum cap
    rw [sum_const,smul_eq_mul] at g
    exact g
  have lu : arcs A L C ≤ L.card := by
    have g := sum_le_sum cheap
    rw [sum_const,smul_eq_mul,mul_one] at g
    exact g
  have byM : arcs A L M + arcs A M M = arcs A C M := sum_sdiff mc
  have byL : arcs A L L + arcs A M L = arcs A C L := sum_sdiff mc
  have toL : arcs A L L + arcs A L M = arcs A L C := sidePartition A L mc
  have toM : arcs A M L + arcs A M M = arcs A M C := sidePartition A M mc
  have quiet (Y : Finset V) (lim : arcs A Y Y = 0) (x) (m : x ∈ Y)
      (z) (v : z ∈ Y) : ¬A x z := by
    intro e
    have g : (Y.filter (A x)).card ≤ arcs A Y Y :=
      single_le_sum (f := fun a => (Y.filter (A a)).card) (fun _ _ => Nat.zero_le _) m
    have := card_pos.mpr (show (Y.filter (A x)).Nonempty from ⟨z,mem_filter.mpr ⟨v,e⟩⟩)
    omega
  apply hard
  refine ⟨fun x => if x ∈ M then 1 else 0,?_,?_⟩
  · intro x _
    dsimp only
    unfold R
    split_ifs <;> decide
  intro x m y v e
  dsimp
  split_ifs with a t t
  · exact (quiet M (by omega) x a y t e).elim
  · decide
  · decide
  exact (quiet L (by omega) x (mem_sdiff.mpr ⟨m,a⟩) y (mem_sdiff.mpr ⟨v,t⟩) e).elim

theorem bareAll (o : Asym A) (hm : 2 ≤ m)
    (no : ¬OutFork A U m 0 0) : Paint A U (2*m) := by
  by_cases h : 3 ≤ m
  · exact bareSaving o h no
  have e : m = 2 := by omega
  subst m
  by_contra bad
  obtain ⟨K,k,hard,deg⟩ := colorCore o bad
  have core : LeafCore A U K 2 U.card :=
    ⟨k,hard,fun _ _ => card_le_card (filter_subset _ _),deg⟩
  obtain ⟨x,u,y,v,z,t,yx,yz,ne,g⟩ := forkSmallSide o core
  have a : 2 ≤ (U.filter (A x) \ {z,x,y}).card :=
    threeRoom o yx (by omega) (fun f => g.resolve_left (by omega) |>.2)
  exact no ⟨x,k u,y,k v,z,k t,ne,yx,yz,Blocks.greedy (by omega) (by omega) (by omega)⟩
end ChainStar

namespace ChainStar
open Finset
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {p q r s a b c d : ℕ}

theorem reverseSide (o : Asym A) (hb : 0 < b)
    (no : ¬BendOut A U true 0 b c 0) : Paint A U (2*(b+c)+2) := by
  have miss : ¬OutFork A U (b+1) c 0 := by
    rintro ⟨x,u,y,v,z,t,e,g,l,P,Q,R,i,j,k,hp,hq,hr,size⟩
    have f : SourceRealized (flip (flip A)) U (b+1) c 0 0 0 0 :=
      ⟨x,u,y,v,z,t,e,g,l,P,Q,R,∅,∅,∅,i,j,k,empty_subset _,empty_subset _,empty_subset _,
        hp,hq,hr,rfl,rfl,rfl,by simpa only [union_empty,Nat.add_zero] using size⟩
    exact no (bendOutBack (SourceRealized.extractFirst (A := flip A) f))
  by_cases h : 0 < c
  · exact (sideSaving o rfl (by omega) h miss).mono Subset.rfl (by omega)
  have e : c = 0 := by omega
  subst c
  exact (bareAll o (by omega) miss).mono Subset.rfl (by omega)

/-- There is an incoming leaf at the second vertex. All remaining
multiplicities, including those at the endpoints, are unrestricted. -/
theorem innerIncoming (o : Asym A) (hb : 0 < b)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  by_cases ha : 0 < a
  · exact bendFinal o _ _ _ _ _ _ _ _ (by unfold BendKnownC BackCheap; omega) high
  by_cases hd : 0 < d
  · exact terminalIncoming o hd high
  have za : a = 0 := by omega
  have zd : d = 0 := by omega
  subst a d
  have rev : Asym (flip A) := fun i j => o j i
  exact bendLayer o (fun _ => universalFront o) (fun _ => reverseSide rev hb) (by omega) high

def BendSide (p q r s a b c d : ℕ) : Prop :=
  BendKnown12 p q r s a b c d ∨ 0 < b

theorem bendSide (o : Asym A) (p q r s a b c d : ℕ) (ok : BendSide p q r s a b c d)
    (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5)) :
    BendRealized A S p q r s a b c d := by
  rcases ok with h|hb
  · exact bendTwelve o _ _ _ _ _ _ _ _ h high
  exact innerIncoming o hb high

theorem residualSide (o : Asym A) (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5))
    (no : ¬BendRealized A S p q r s a b c d) :
    r=0 ∧ b=0 ∧ d=0 ∧ s>0 ∧ ((a=0 ∧ p>0 ∧ c>0) ∨ a=1) := by
  have h := residualTwelve o high no
  have t : ¬0 < b := fun l => no (innerIncoming o l high)
  omega
end ChainStar
end

section
section
/-! A two-class argument for the single incoming leaf at the first end.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace BurrTri
open Finset ChainStar
open scoped Classical
variable {V : Type} {A : V → V → Prop} {U S : Finset V} {x y z w : V}
  {p q r s a b c d : ℕ}

def Free (A : V → V → Prop) (C : Finset V) :=
  ∀ x ∈ C, ∀ y ∈ C, ¬ A x y

def Hits (A : V → V → Prop) (C : Finset V) (x : V) :=
  x ∈ C ∨ ∃ y ∈ C, A x y

def Resist (A : V → V → Prop) (U : Finset V) :=
  ∀ C ⊆ U, ∀ F ⊆ U, Free A C → Free A F → ∃ i ∈ U, ¬ Hits A (C ∪ F) i

theorem extendFree (o : Asym A) {C : Finset V} (st : Free A C)
    (l : ∀ y ∈ C, ¬ A y x) (r : ∀ y ∈ C, ¬ A x y) : Free A (insert x C) := by
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|m <;> rcases mem_insert.mp hj with rfl|n
  · exact fun t => o _ _ t t
  · exact r _ n
  · exact l _ m
  exact st _ m _ n

/-- A smallest obstruction to coverage by two stable sets has at least
two successors per vertex. Remove a point and all its predecessors. -/
theorem twoSuccessors (o : Asym A) (test : Resist A U) :
    ∃ E ⊆ U, E.Nonempty ∧ Resist A E ∧ (∀ B ⊆ E, Resist A B → E.card ≤ B.card) ∧ ∀ x ∈ E, ∃ y ∈ E, ∃ w ∈ E, A x y ∧ A x w ∧ y ≠ w := by
  obtain ⟨E,e,mn⟩ := exists_min_image (U.powerset.filter (Resist A)) Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,test⟩⟩
  obtain ⟨sub,h⟩ := mem_filter.mp e
  have su := mem_powerset.mp sub
  obtain ⟨i,hi,_⟩ := h ∅ (empty_subset _) ∅ (empty_subset _) (by simp [Free]) (by simp [Free])
  refine ⟨E,su,⟨i,hi⟩,h,fun B b r => mn B (mem_filter.mpr ⟨mem_powerset.mpr (b.trans su),r⟩),?_⟩
  intro x hx
  let B := E.filter fun y => y ≠ x ∧ ¬ A y x
  have n : ¬ Resist A B := by
    intro t
    have le := mn B (mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset ..).trans su),t⟩)
    exact (not_lt.mpr le) (card_lt_card ⟨filter_subset ..,fun s => (mem_filter.mp (s hx)).2.1 rfl⟩)
  unfold Resist at n
  push Not at n
  obtain ⟨C,m,F,f,hc,hf,cov⟩ := n
  have mc := m.trans (show B ⊆ E from filter_subset ..)
  have mf := f.trans (show B ⊆ E from filter_subset ..)
  have out (P Q : Finset V) (mp : P ⊆ B) (mq : Q ⊆ E)
      (sp : Free A P) (sq : Free A Q) (eq : P ∪ Q = C ∪ F) :
      ∃ y ∈ P, y ∉ Q ∧ A x y := by
    by_contra! fail
    let L := P \ Q
    have sl : Free A L := fun u a v b => sp u (mem_sdiff.mp a).1 v (mem_sdiff.mp b).1
    have st := extendFree (x:=x) o sl (fun _ a => (mem_filter.mp (mp (mem_sdiff.mp a).1)).2.2)
      (fun y a => fail y (mem_sdiff.mp a).1 (mem_sdiff.mp a).2)
    obtain ⟨j,t,r⟩ := h (insert x L)
      (insert_subset hx (sdiff_subset.trans (mp.trans (filter_subset ..)))) Q mq st sq
    have hb : j ∈ B := mem_filter.mpr ⟨t,fun z => r (.inl (by simp [z])),
      fun z => r (.inr ⟨x,by simp,z⟩)⟩
    have s : C ∪ F ⊆ insert x L ∪ Q := by
      rw [←eq]
      intro y u
      by_cases v : y ∈ Q
      · exact mem_union_right _ v
      exact mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_union.mp u).resolve_right v,v⟩))
    exact r ((cov j hb).imp (fun m => s m) (fun ⟨y,a,b⟩ => ⟨y,s a,b⟩))
  obtain ⟨y,j,k,l⟩ := out C F m mf hc hf rfl
  obtain ⟨w,t,_,u⟩ := out F C f mc hf hc (union_comm ..)
  exact ⟨y,mc j,w,mf t,l,u,fun a => k (a.symm ▸ t)⟩

theorem packFive (o : Asym A) {t : V} (u : x ∈ U) (v : y ∈ U) (h : z ∈ U)
    (l : w ∈ U) (j : t ∈ U) (zy : A z y) (zw : A z w) (yx : A y x) (xt : A x t)
    (xw : x ≠ w) (yw : y ≠ w) (tz : t ≠ z) (tw : t ≠ w) :
    BendOut A U true 1 0 0 0 := by
  refine ⟨x,u,y,v,z,h,w,l,yx,zy,zw,xw,yw,{t},∅,∅,∅,singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨mem_filter.mpr ⟨j,xt⟩,?_⟩),empty_subset _,empty_subset _,empty_subset _,
    card_singleton _,rfl,rfl,rfl,by simp⟩
  simp only [mem_insert,mem_singleton,not_or]
  exact ⟨(o.ne xt).symm,fun e => o _ _ yx (e ▸ xt),tz,tw⟩

theorem reverseFive (o : Asym A) (test : Resist A U) :
    BendOut A U true 1 0 0 0 := by
  obtain ⟨E,m,⟨z,h⟩,_,_,deg⟩ := twoSuccessors o test
  obtain ⟨a,i,b,j,za,zb,ab⟩ := deg z h
  have pair : ∃ y ∈ E, ∃ w ∈ E, A z y ∧ A z w ∧ y ≠ w ∧ ¬ A y w := by
    by_cases t : A a b
    · exact ⟨b,j,a,i,zb,za,ab.symm,o _ _ t⟩
    exact ⟨a,i,b,j,za,zb,ab,t⟩
  obtain ⟨y,v,w,l,zy,zw,yw,no⟩ := pair
  obtain ⟨x,u,r,k,yx,yr,xr⟩ := deg y v
  have xw : x ≠ w := fun e => no (e ▸ yx)
  have rz : r ≠ z := fun e => o _ _ zy (e ▸ yr)
  have rw' : r ≠ w := fun e => no (e ▸ yr)
  obtain ⟨t,s,d,n,xt,xd,td⟩ := deg x u
  by_cases xz : A x z
  · exact packFive o (m h) (m u) (m v) (m k) (m l) yx yr xz zw rz.symm xr yw.symm rw'.symm
  by_cases tw : t = w
  · exact packFive o (m u) (m v) (m h) (m l) (m n) zy zw yx xd xw yw
      (fun e => xz (e ▸ xd)) (fun e => td (tw.trans e.symm))
  exact packFive o (m u) (m v) (m h) (m l) (m s) zy zw yx xt xw yw
    (fun e => xz (e ▸ xt)) tw
end BurrTri

end

section
/- The outdegree-two case of the directed Brooks theorem.
We include a direct proof for oriented graphs, using a smallest fragment
and a greedy extension from the two out-neighbours. -/
namespace BurrTri
open Finset ChainStar
open scoped Classical
variable {V : Type} {A : V → V → Prop} {E C F U H : Finset V} {x : V}

def Dry (A : V → V → Prop) (E : Finset V) :=
  ∀ R ⊆ E, R.Nonempty → ∃ i ∈ R, ∀ j ∈ R, ¬ A i j

def Two (A : V → V → Prop) (E : Finset V) :=
  ∃ C F, Dry A C ∧ Dry A F ∧ C ∪ F = E

theorem Dry.sub (d : Dry A E) (s : U ⊆ E) : Dry A U :=
  fun R t => d R (t.trans s)

theorem Dry.add (o : Asym A) (d : Dry A E)
    (g : (∀ i ∈ E, ¬A x i) ∨ (∀ i ∈ E, ¬A i x)) : Dry A (insert x E) := by
  intro R m h
  by_cases a : x ∈ R
  · rcases g with g|g
    · exact ⟨x,a,fun j b => (mem_insert.mp (m b)).elim
        (fun e => fun p => o.ne p e.symm) (g j)⟩
    have rm : R.erase x ⊆ E := fun _ t => (mem_insert.mp (m (mem_erase.mp t).2)).resolve_left (mem_erase.mp t).1
    by_cases n : (R.erase x).Nonempty
    · obtain ⟨i,b,t⟩ := d _ rm n
      exact ⟨i,mem_of_mem_erase b,fun j u => by
        by_cases e : j = x
        · exact e.symm ▸ g i (rm b)
        exact t j (mem_erase.mpr ⟨e,u⟩)⟩
    exact ⟨x,a,fun j u p => n ⟨j,mem_erase.mpr ⟨(o.ne p).symm,u⟩⟩⟩
  exact d R (fun _ h => (mem_insert.mp (m h)).resolve_left (fun e => a (e ▸ h))) h

theorem Dry.kernel (o : Asym A) (d : Dry A E) :
    ∃ C ⊆ E, Free A C ∧ ∀ x ∈ E, Hits A C x := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases ne : E.Nonempty
    · obtain ⟨x,h,g⟩ := d E Subset.rfl ne
      let B := E.filter fun i => i ≠ x ∧ ¬ A i x
      have sub : B ⊆ E := filter_subset ..
      obtain ⟨C,m,s,l⟩ := ih B ⟨sub,fun t => (mem_filter.mp (t h)).2.1 rfl⟩ (d.sub sub)
      refine ⟨insert x C,insert_subset h (m.trans sub),extendFree o s
        (fun _ j => (mem_filter.mp (m j)).2.2) (fun _ j => g _ (sub (m j))),?_⟩
      intro i t
      by_cases e : i = x
      · exact .inl (mem_insert.mpr (.inl e))
      by_cases p : A i x
      · exact .inr ⟨x,mem_insert_self ..,p⟩
      exact (l i (mem_filter.mpr ⟨t,e,p⟩)).imp mem_insert_of_mem
        (fun ⟨j,b,r⟩ => ⟨j,mem_insert_of_mem b,r⟩)
    exact ⟨∅,empty_subset _,by simp [Free],fun i h => (ne ⟨i,h⟩).elim⟩

theorem Two.cover (o : Asym A) (t : Two A E) : ¬Resist A E := by
  obtain ⟨C,F,c,f,rfl⟩ := t
  obtain ⟨B,s,b,v⟩ := c.kernel o
  obtain ⟨D,u,d,w⟩ := f.kernel o
  intro a
  obtain ⟨x,h,n⟩ := a _ (s.trans subset_union_left) _ (u.trans subset_union_right) b d
  rcases mem_union.mp h with i|i
  · exact n ((v x i).imp (mem_union_left _) (fun ⟨y,m,e⟩ => ⟨y,mem_union_left _ m,e⟩))
  exact n ((w x i).imp (mem_union_right _) (fun ⟨y,m,e⟩ => ⟨y,mem_union_right _ m,e⟩))

def Near (A : V → V → Prop) (i j : V) := A i j ∨ A j i

theorem Dry.glue (c : Dry A C) (f : Dry A F)
    (cut : ∀ i ∈ C, ∀ j ∈ F, Near A i j → i = x ∨ j = x)
    (same : x ∈ C ↔ x ∈ F) : Dry A (C ∪ F) := by
  intro R m ne
  by_contra! no
  have touch (B D : Finset V) (b : Dry A B) (u : R ⊆ B ∪ D)
      (w : ∀ i ∈ B, ∀ j ∈ D, Near A i j → i = x ∨ j = x)
      (s : x ∈ D → x ∈ B) (nd : ¬ R ⊆ D) :
      x ∈ R ∧ ∀ j ∈ R, j ∈ B → ¬ A x j := by
    obtain ⟨y,q,e⟩ := not_subset.mp nd
    have yb := (mem_union.mp (u q)).resolve_right e
    obtain ⟨i,a,t⟩ := b (R ∩ B) inter_subset_right ⟨y,mem_inter.mpr ⟨q,yb⟩⟩
    obtain ⟨j,z,r⟩ := no i (mem_inter.mp a).1
    have nj : j ∉ B := fun p => t j (mem_inter.mpr ⟨z,p⟩) r
    have jd := (mem_union.mp (u z)).resolve_left nj
    have eq := (w i (mem_inter.mp a).2 j jd (.inl r)).resolve_right
      (fun h => nj (h.symm ▸ s (h ▸ jd)))
    subst i
    exact ⟨(mem_inter.mp a).1,fun j a b => t j (mem_inter.mpr ⟨a,b⟩)⟩
  have fail (h : ∃ i ∈ R, ∀ j ∈ R, ¬A i j) : False := by
    obtain ⟨i,y,t⟩ := h
    obtain ⟨j,z,a⟩ := no i y
    exact t j z a
  have u := touch C F c m cut same.mpr (fun p => fail (f R p ne))
  have v := touch F C f (by rw [union_comm];exact m)
    (fun i h j l e => (cut j l i h e.symm).symm) same.mp (fun p => fail (c R p ne))
  obtain ⟨j,q,t⟩ := no x u.1
  exact (mem_union.mp (m q)).elim (fun b => u.2 j q b t) (fun b => v.2 j q b t)

theorem anchor (t : Two A E) (m : x ∈ E) :
    ∃ C F, Dry A C ∧ Dry A F ∧ C ∪ F = E ∧ x ∈ C ∧ x ∉ F := by
  obtain ⟨C,F,c,f,rfl⟩ := t
  rcases mem_union.mp m with a|a
  · exact ⟨C,F.erase x,c,f.sub (erase_subset ..),by ext; simp; grind,a,notMem_erase _ _⟩
  exact ⟨F,C.erase x,f,c.sub (erase_subset ..),by ext; simp; grind,a,notMem_erase _ _⟩

structure Sharp (A : V → V → Prop) (E : Finset V) : Prop where
  bad : ¬ Two A E
  easy : ∀ U ⊂ E, Two A U

theorem Sharp.link (h : Sharp A E) (s : U ⊆ E) (ne : U.Nonempty)
    (mx : x ∈ E) (nx : x ∉ U) (cut : ∀ i ∈ U, ∀ j ∈ E, Near A i j → j ∈ U ∨ j = x) :
    E ⊆ insert x U := by
  by_contra n
  obtain ⟨C,F,c,f,a,p,q⟩ := anchor (h.easy _ ⟨insert_subset mx s,n⟩) (mem_insert_self ..)
  obtain ⟨i,m⟩ := ne
  obtain ⟨B,G,b,g,d,r,t⟩ := anchor
    (h.easy _ ⟨sdiff_subset,fun z => (mem_sdiff.mp (z (s m))).2 m⟩) (mem_sdiff.mpr ⟨mx,nx⟩)
  have sep (u) (v : u ∈ insert x U) (j) (l : j ∈ E \ U) (e : Near A u j) :
      u = x ∨ j = x :=
    (mem_insert.mp v).imp_right fun z =>
      (cut u z _ (mem_sdiff.mp l).1 e).resolve_left (mem_sdiff.mp l).2
  apply h.bad
  refine ⟨C ∪ B,F ∪ G,c.glue b (x:=x) ?_ (iff_of_true p r),
    f.glue g (x:=x) ?_ (iff_of_false q t),?_⟩
  · exact fun u w j l => sep u (a ▸ mem_union_left _ w) j (d ▸ mem_union_left _ l)
  · exact fun u w j l => sep u (a ▸ mem_union_right _ w) j (d ▸ mem_union_right _ l)
  rw [show C ∪ B ∪ (F ∪ G) = C ∪ F ∪ (B ∪ G) by ac_rfl,a,d]
  ext j
  simp only [mem_union,mem_insert,mem_sdiff]
  grind

def Wall (A : V → V → Prop) (E U : Finset V) (a b : V) :=
  ∀ i ∈ U, ∀ j ∈ E, Near A i j → j ∈ U ∨ j = a ∨ j = b

structure Part (A : V → V → Prop) (E U : Finset V) (a b : V) : Prop where
  sub : U ⊆ E
  live : U.Nonempty
  ma : a ∈ E
  mb : b ∈ E
  na : a ∉ U
  nb : b ∉ U
  ab : a ≠ b
  wall : Wall A E U a b
  more : ∃ i ∈ E, i ∉ U ∧ i ≠ a ∧ i ≠ b

variable {a b y z : V}
theorem Part.swap (p : Part A E U a b) : Part A E U b a :=
  ⟨p.sub,p.live,p.mb,p.ma,p.nb,p.na,p.ab.symm,fun i m j n e =>
    (p.wall i m j n e).imp_right Or.symm,
    by obtain ⟨i,m,t,r,l⟩ := p.more; exact ⟨i,m,t,l,r⟩⟩

theorem Part.outside (h : Sharp A E) (p : Part A E U a b) (q : Part A E F y z)
    (hy : y ∈ U ∨ y = a ∨ y = b) (hz : z ∈ U ∨ z = a ∨ z = b)
    (na : a ∉ F) (ha : ¬(a = y ∨ a = z)) : F ⊆ U ∪ {a,b} := by
  by_contra no
  obtain ⟨w,m,t⟩ := not_subset.mp no
  let B := F \ (U ∪ {a,b})
  have n : B.Nonempty := ⟨w,mem_sdiff.mpr ⟨m,t⟩⟩
  have l : y ∈ U ∪ {a,b} := by simpa only [mem_union,mem_insert,mem_singleton] using hy
  have r : z ∈ U ∪ {a,b} := by simpa only [mem_union,mem_insert,mem_singleton] using hz
  have off : b ∉ B := by simp [B]
  have g : E ⊆ insert b B := by
    apply h.link (sdiff_subset.trans q.sub) n p.mb off
    intro i mi j mj e
    obtain ⟨fi,ni⟩ := mem_sdiff.mp mi
    by_cases t : j = b
    · exact .inr t
    have fj : j ∈ F := (q.wall i fi j mj e).resolve_right (by
      intro hj
      have k : j ∈ U ∪ {a,b} := hj.elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r)
      rcases mem_union.mp k with v|v
      · exact ni (by simpa only [mem_union,mem_insert,mem_singleton] using p.wall j v i (q.sub fi) e.symm)
      simp only [mem_insert,mem_singleton,t,or_false] at v
      exact ha (v ▸ hj))
    by_cases u : j ∈ U
    · have bad := p.wall j u i (q.sub fi) e.symm
      exact (ni (by simpa only [mem_union,mem_insert,mem_singleton] using bad)).elim
    by_cases t : j = b
    · exact .inr t
    exact .inl (mem_sdiff.mpr ⟨fj,by simp [u,t,show j ≠ a from fun e => na (e ▸ fj)]⟩)
  exact na (mem_sdiff.mp ((mem_insert.mp (g p.ma)).resolve_left p.ab)).1

theorem Part.other (q : Part A E F y z) :
    Part A E (E \ (F ∪ {y,z})) y z := by
  obtain ⟨i,t,n,r,l⟩ := q.more
  obtain ⟨j,m⟩ := q.live
  refine ⟨sdiff_subset,⟨i,by simp [t,n,r,l]⟩,q.ma,q.mb,by simp,by simp,q.ab,?_,
    j,q.sub m,by simp [m],fun a => q.na (a ▸ m),fun b => q.nb (b ▸ m)⟩
  intro u a v b e
  obtain ⟨d,f⟩ := mem_sdiff.mp a
  by_cases k : v = y ∨ v = z
  · exact .inr k
  have nv : v ∉ F := fun h => f (by simpa only [mem_union,mem_insert,mem_singleton] using q.wall _ h _ d e.symm)
  exact .inl (mem_sdiff.mpr ⟨b,by simp only [mem_union,mem_insert,mem_singleton,nv,k,or_self,not_false_eq_true]⟩)

theorem Part.shrink (h : Sharp A E) (p : Part A E U a b) (q : Part A E F y z)
    (my : y ∈ U) (mz : z ∈ U ∨ z = a ∨ z = b)
    (far : ∃ i ∈ F, i ∉ U ∧ i ≠ a ∧ i ≠ b) :
    E \ (F ∪ {y,z}) ⊂ U := by
  obtain ⟨i,m,t,r,l⟩ := far
  have far' : ¬F ⊆ U ∪ {a,b} := fun s => (by simpa [t,r,l] using s m)
  have ha : a = y ∨ a = z ∨ a ∈ F := by
    by_contra! v
    exact far' (Part.outside h p q (.inl my) mz v.2.2 (not_or.mpr ⟨v.1,v.2.1⟩))
  have hb : b = y ∨ b = z ∨ b ∈ F := by
    by_contra! v
    exact far' (by rw [pair_comm]; exact Part.outside h p.swap q (.inl my) (mz.imp_right Or.symm) v.2.2 (not_or.mpr ⟨v.1,v.2.1⟩))
  have na : a ∉ E \ (F ∪ {y,z}) := by simp; tauto
  have nb : b ∉ E \ (F ∪ {y,z}) := by simp; tauto
  have cover : E \ (F ∪ {y,z}) ⊆ U ∪ {a,b} := by
    by_cases az : a = z
    · rw [pair_comm a b]
      exact Part.outside h p.swap q.other (.inl my) (mz.imp_right Or.symm) nb
        (not_or.mpr ⟨fun e => p.nb (e.symm ▸ my),by rw [←az];exact p.ab.symm⟩)
    exact Part.outside h p q.other (.inl my) mz na (not_or.mpr ⟨fun e => p.na (e.symm ▸ my),az⟩)
  refine ⟨?_,fun s => q.other.na (s my)⟩
  intro j g
  rcases mem_union.mp (cover g) with u|u
  · exact u
  simp only [mem_insert,mem_singleton] at u
  exact (u.elim (fun e => na (e ▸ g)) (fun e => nb (e ▸ g))).elim

def Pair (A : V → V → Prop) (E : Finset V) (i : V) :=
  ∃ a ∈ E, ∃ b ∈ E, a ≠ b ∧ A i a ∧ A i b ∧ ∀ j ∈ E, A i j → j = a ∨ j = b

theorem Sharp.goodPair (o : Asym A) (h : Sharp A E) (live : E.Nonempty)
    (out : ∀ i ∈ E, Pair A E i) (inc : ∀ i ∈ E, Pair (flip A) E i) :
    ∃ i ∈ E, ∃ y ∈ E, ∃ z ∈ E, y ≠ z ∧ A i y ∧ A i z ∧ ¬∃ F, Part A E F y z := by
  by_contra! fail
  let R := E.powerset.filter (fun U => ∃ a b, Part A E U a b)
  have ne : R.Nonempty := by
    obtain ⟨i,m⟩ := live
    obtain ⟨a,u,b,v,n,r,s,_⟩ := out i m
    obtain ⟨U,t⟩ := fail i m a u b v n r s
    exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr t.sub,_,_,t⟩⟩
  obtain ⟨U,l,mn⟩ := exists_min_image R card ne
  obtain ⟨_,a,b,p⟩ := mem_filter.mp l
  have edge : ∃ i ∈ U, ∃ j ∈ U, A i j := by
    obtain ⟨i,t⟩ := p.live
    obtain ⟨g,u,j,v,n,r,s,_⟩ := out i (p.sub t)
    obtain ⟨d,w,_,_,_,f,_⟩ := inc i (p.sub t)
    by_contra! no
    have l₁ := (p.wall i t g u (.inl r)).resolve_left (fun m => no i t _ m r)
    have l₂ := (p.wall i t j v (.inl s)).resolve_left (fun m => no i t _ m s)
    have l₃ := (p.wall i t d w (.inr f)).resolve_left (fun m => no d m i t f)
    have k : d ≠ g := fun e => o _ _ r (e ▸ f)
    have q : d ≠ j := fun e => o _ _ s (e ▸ f)
    grind
  obtain ⟨i,t,y,my,iy⟩ := edge
  have other : ∃ z ∈ E, y ≠ z ∧ A i z := by
    obtain ⟨j,u,d,v,n,r,s,_⟩ := out i (p.sub t)
    by_cases j' : y = j
    · exact ⟨d,v,j' ▸ n,s⟩
    exact ⟨j,u,j',r⟩
  obtain ⟨z,w,n,iz⟩ := other
  obtain ⟨F,q⟩ := fail i (p.sub t) y (p.sub my) z w n iy iz
  have mz := p.wall i t _ w (.inl iz)
  have small (G : Finset V) (e : Part A E G y z)
      (far : ∃ j ∈ G, j ∉ U ∧ j ≠ a ∧ j ≠ b) : False := by
    exact (not_lt.mpr (mn _ (mem_filter.mpr ⟨mem_powerset.mpr e.other.sub,y,z,e.other⟩)))
      (card_lt_card (Part.shrink h p e my mz far))
  obtain ⟨j,k,d,s,r⟩ := p.more
  by_cases b₁ : j ∈ F
  · exact small F q ⟨j,b₁,d,s,r⟩
  have ny : j ≠ y := fun e => d (e.symm ▸ my)
  have nz : j ≠ z := by rintro rfl; tauto
  exact small _ q.other ⟨j,by simp [k,b₁,ny,nz],d,s,r⟩

theorem offer {R : V → V → Prop} (low : (E.filter (R x)).card ≤ 1)
    (split : C ∪ F = E) (dis : Disjoint C F) :
    (∀ i ∈ C, ¬R x i) ∨ (∀ i ∈ F, ¬R x i) := by
  by_contra! t
  obtain ⟨⟨i,m,r⟩,j,n,s⟩ := t
  have ij := disjoint_left.mp dis m
  exact ij (by
    have e : i = j := card_le_one.mp low i
      (mem_filter.mpr ⟨split ▸ mem_union_left _ m,r⟩) j
      (mem_filter.mpr ⟨split ▸ mem_union_right _ n,s⟩)
    exact e.symm ▸ n)

theorem Two.grow (o : Asym A) (t : Two A E)
    (low : (E.filter (A x)).card ≤ 1 ∨ (E.filter (flip A x)).card ≤ 1) :
    Two A (insert x E) := by
  obtain ⟨C,F,c,f,rfl⟩ := t
  have d : Disjoint C (F \ C) := disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m
  have e : C ∪ (F \ C) = C ∪ F := by ext; simp
  have g := f.sub (show F \ C ⊆ F from sdiff_subset)
  rcases low with l|l
  · rcases offer l e d with j|j
    · exact ⟨_,_,c.add o (.inl j),g,by rw [insert_union,e]⟩
    exact ⟨_,_,c,g.add o (.inl j),by rw [union_insert,e]⟩
  rcases offer l e d with j|j
  · exact ⟨_,_,c.add o (.inr j),g,by rw [insert_union,e]⟩
  exact ⟨_,_,c,g.add o (.inr j),by rw [union_insert,e]⟩

theorem Sharp.regular (o : Asym A) (h : Sharp A E)
    (bound : ∀ i ∈ E, (E.filter (A i)).card ≤ 2) :
    ∀ i ∈ E, (E.filter (A i)).card = 2 ∧ (E.filter (flip A i)).card = 2 := by
  have low (i) (m : i ∈ E) : 2 ≤ (E.filter (flip A i)).card := by
    by_contra! l
    have u := (h.easy _ (erase_ssubset m)).grow o (x:=i)
      (.inr ((card_le_card (filter_subset_filter _ (erase_subset ..))).trans (by omega)))
    rw [insert_erase m] at u
    exact h.bad u
  have eq : (∑ i ∈ E, (E.filter (flip A i)).card) = ∑ i ∈ E, (E.filter (A i)).card :=
    (reverseCount A E E).symm
  have hl := sum_le_sum low
  have hr := sum_le_sum bound
  exact fun i m => ⟨(sum_eq_sum_iff_of_le bound).mp (le_antisymm hr (hl.trans eq.le)) i m,
    ((sum_eq_sum_iff_of_le low).mp (le_antisymm hl (eq.le.trans hr)) i m).symm⟩

theorem pairOf (h : (E.filter (A x)).card = 2) : Pair A E x := by
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp h
  obtain ⟨u,v⟩ := mem_filter.mp (show i ∈ E.filter (A x) by rw [e];simp)
  obtain ⟨l,r⟩ := mem_filter.mp (show j ∈ E.filter (A x) by rw [e];simp)
  exact ⟨i,u,j,l,n,v,r,fun k t a => by
    have m := (mem_filter.mpr ⟨t,a⟩ : k ∈ E.filter (A x))
    rwa [e,mem_insert,mem_singleton] at m⟩

theorem missing {R : V → V → Prop} (s : U ⊆ E) (m : y ∈ E) (n : y ∉ U)
    (e : R x y) (two : (E.filter (R x)).card = 2) : (U.filter (R x)).card ≤ 1 := by
  have := card_lt_card (show U.filter (R x) ⊂ E.filter (R x) from
    ⟨filter_subset_filter _ s,fun t => n (mem_filter.mp (t (mem_filter.mpr ⟨m,e⟩))).1⟩)
  omega

def Ready (A : V → V → Prop) (y z : V) (E : Finset V) :=
  ∃ C F, Dry A C ∧ Dry A F ∧ C ∪ F = E ∧ y ∉ F ∧ z ∉ F

theorem Ready.grow (o : Asym A) (t : Ready A y z E)
    (ny : x ≠ y) (nz : x ≠ z)
    (low : (E.filter (A x)).card ≤ 1 ∨ (E.filter (flip A x)).card ≤ 1) :
    Ready A y z (insert x E) := by
  obtain ⟨C,F,c,f,rfl,q,r⟩ := t
  have d : Disjoint C (F \ C) := disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m
  have e : C ∪ (F \ C) = C ∪ F := by ext; simp
  have g := f.sub (show F \ C ⊆ F from sdiff_subset)
  rcases low with l|l
  · rcases offer l e d with j|j
    · exact ⟨_,_,c.add o (.inl j),g,by rw [insert_union,e],by simp [q],by simp [r]⟩
    exact ⟨_,_,c,g.add o (.inl j),by rw [union_insert,e],by simp [ny.symm,q],by simp [nz.symm,r]⟩
  rcases offer l e d with j|j
  · exact ⟨_,_,c.add o (.inr j),g,by rw [insert_union,e],by simp [q],by simp [r]⟩
  exact ⟨_,_,c,g.add o (.inr j),by rw [union_insert,e],by simp [ny.symm,q],by simp [nz.symm,r]⟩

theorem twoDry (o : Asym A) (bound : ∀ i ∈ E, (E.filter (A i)).card ≤ 2) :
    Two A E := by
  by_contra bad
  obtain ⟨H,m,mn⟩ := exists_min_image (E.powerset.filter (fun U => ¬Two A U)) card
    ⟨E,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨g,n⟩ := mem_filter.mp m
  have s := mem_powerset.mp g
  have h : Sharp A H := ⟨n,fun U d => Classical.byContradiction fun u =>
    (not_lt.mpr (mn U (mem_filter.mpr ⟨mem_powerset.mpr (d.1.trans s),u⟩))) (card_lt_card d)⟩
  have nil : Dry A ∅ := fun _ l a => (not_nonempty_empty (a.mono l)).elim
  have live : H.Nonempty := by
    by_contra! e
    exact n ⟨∅,∅,nil,nil,by simp [e]⟩
  have reg := Sharp.regular o h (fun i b =>
    (card_le_card (filter_subset_filter _ s)).trans (bound i (s b)))
  obtain ⟨i,b,y,u,z,v,yz,iy,iz,good⟩ := Sharp.goodPair o h live
    (fun j l => pairOf (reg j l).1) (fun j l => pairOf (reg j l).2)
  have ini : Dry A {y,z} := by
    have single : Dry A {z} := by
      simpa using nil.add o (x:=z) (.inl (by simp))
    apply single.add o
    by_cases p : A y z
    · exact .inr (by simpa using o y z p)
    exact .inl (by simpa)
  have pair : H.filter (A i) = {y,z} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨u,iy⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨v,iz⟩)))
    rw [(reg i b).1,card_pair yz]
  have base : ¬ Ready A y z (H \ {i}) := by
    rintro ⟨C,F,c,f,w,ny,nz⟩
    have free : ∀ j ∈ F, ¬ A i j := by
      intro j q a
      have fU : F ⊆ H \ {i} := by rw [←w]; exact subset_union_right
      have mem : j ∈ H.filter (A i) := mem_filter.mpr ⟨(mem_sdiff.mp (fU q)).1,a⟩
      rw [pair,mem_insert,mem_singleton] at mem
      exact mem.elim (fun e => ny (e ▸ q)) (fun e => nz (e ▸ q))
    exact n ⟨_,_,c,f.add o (.inl free),by rw [union_insert,w];ext; simp; grind⟩
  let B := H.powerset.filter fun U => i ∈ U ∧ y ∉ U ∧ z ∉ U ∧ ¬ Ready A y z (H \ U)
  have init : B.Nonempty :=
    ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr b),by simp,
      by simp [(o.ne iy).symm],by simp [(o.ne iz).symm],base⟩⟩
  obtain ⟨U,q,mx⟩ := exists_max_image B card init
  obtain ⟨sub,r,t,d,stuck⟩ := mem_filter.mp q
  have su := mem_powerset.mp sub
  have wall : Wall A H U y z := by
    intro j l k w e
    by_contra! miss
    obtain ⟨kn,ny,nz⟩ := miss
    let W := H \ insert k U
    have jn : j ∉ W := by simp [W,l]
    have low : (W.filter (A k)).card ≤ 1 ∨ (W.filter (flip A k)).card ≤ 1 :=
      e.elim (fun a => .inr (missing (R:=flip A) sdiff_subset (su l) jn a (reg k w).2))
        (fun a => .inl (missing sdiff_subset (su l) jn a (reg k w).1))
    have bad : ¬Ready A y z W := by
      intro ready
      have new := ready.grow o ny nz low
      have eq : insert k W = H \ U := by ext; simp [W]; grind
      exact stuck (eq ▸ new)
    have le := mx (insert k U) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset w su),
        mem_insert_of_mem r,by simp [t,ny.symm],by simp [d,nz.symm],bad⟩)
    simp [kn] at le
  have eq : H \ U = {y,z} := by
    apply Subset.antisymm _ (insert_subset (mem_sdiff.mpr ⟨u,t⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨v,d⟩)))
    intro j m
    by_contra jn
    simp only [mem_insert,mem_singleton,not_or] at jn
    exact good ⟨U,su,⟨i,r⟩,u,v,t,d,yz,wall,j,(mem_sdiff.mp m).1,(mem_sdiff.mp m).2,jn⟩
  rw [eq] at stuck
  exact stuck ⟨_,_,ini,nil,by simp,by simp,by simp⟩
end BurrTri

end

section
namespace BurrTri
open Finset ChainStar
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D S : Finset V} {p q r s a b c d : ℕ}

theorem freeColor {C : Finset V} (h : Free A C) : Paint A C 1 :=
  ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,fun _ u _ v e => (h _ u _ v e).elim⟩

end BurrTri
end
end

section

/- Order-six paths. Rafael Jerônimo de Lima e Silva and Codex.
The maximal DAG argument specializes Bessy, Gonçalves and Reinald, Lemma 11,
Remark 1. The order-four alternating case is due to Mortada, El Sahili
and El Joubbeh. The kernel presentation was suggested independently by Claude. -/
namespace BurrSix
open ChainStar Finset BurrTri
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S U Y : Finset V} {x y : V}

def Last (A : V → V → Prop) (b : Bool) (u v : V) := if b then A v u else A u v

def Four (A : V → V → Prop) (S : Finset V) (b : Bool) :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, ∃ t ∈ S, v ≠ u ∧ w ≠ u ∧ w ≠ v ∧
    t ≠ u ∧ t ≠ v ∧ t ≠ w ∧ A v u ∧ A v w ∧ Last A b w t

theorem another (h : 2 ≤ (U.filter (A x)).card) (y : V) :
    ∃ z ∈ U, A x z ∧ z ≠ y := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((U.filter (A x)).erase y).card from
    by rw [card_erase_eq_ite]; split <;> omega)
  exact ⟨z,(mem_filter.mp (mem_erase.mp hz).2).1,(mem_filter.mp (mem_erase.mp hz).2).2,
    (mem_erase.mp hz).1⟩

theorem alternatingFour (o : Asym A) (high : ¬Paint A S 3) : Four A S true := by
  obtain ⟨U,s,big,d⟩ := colorCore o high
  unfold bothDeg at d
  by_contra no
  have coincide {a b c e} (i : a ∈ U) (j : b ∈ U) (k : c ∈ U) (l : e ∈ U)
      (ba : A b a) (bc : A b c) (ec : A e c) (ca : c ≠ a) (eb : e ≠ b) : a = e := by
    by_contra ne
    exact no ⟨a,s i,b,s j,c,s k,e,s l,o.ne ba,ca,(o.ne bc).symm,Ne.symm ne,eb,o.ne ec,ba,bc,ec⟩
  have low {b c} (j : b ∈ U) (k : c ∈ U) (bc : A b c)
      (h : 2 ≤ (U.filter (A b)).card) : (U.filter (flip A c)).card ≤ 1 := by
    by_contra! r
    obtain ⟨a,i,ba,ac⟩ := another h c
    obtain ⟨e,l,ec,eb⟩ := another (A:=flip A) r b
    have ae := coincide i j k l ba bc ec ac.symm eb
    subst e
    change A a c at ec
    by_cases p : 2 ≤ (U.filter (A a)).card
    · obtain ⟨u,m,au,uc⟩ := another p c
      have eq := coincide m i k j au ec bc uc.symm eb.symm
      exact o _ _ ba (eq ▸ au)
    have r' : 2 ≤ (U.filter (flip A a)).card := by have := d a i; omega
    obtain ⟨u,m,ua,ub⟩ := another (A:=flip A) r' b
    have eq := coincide k j i m bc ba ua ac ub
    subst u
    exact o _ _ ec ua
  let H := U.filter fun x => 2 ≤ (U.filter (A x)).card
  have live : H.Nonempty := by
    by_contra dead
    apply big
    apply boundedOutPaint (m:=1) o
    intro i m
    by_contra! n
    exact dead ⟨i,mem_filter.mpr ⟨m,n⟩⟩
  have bound (i) (m : i ∈ H) : (H.filter (flip A i)).card < (H.filter (A i)).card := by
    obtain ⟨u,p⟩ := mem_filter.mp m
    have incl : U.filter (A i) ⊆ H.filter (A i) := by
      intro j n
      obtain ⟨v,e⟩ := mem_filter.mp n
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨v,by have := low u v e p; have := d j v; omega⟩,e⟩
    apply lt_of_lt_of_le _ (p.trans (card_le_card incl))
    by_contra! g
    obtain ⟨j,r⟩ := card_pos.mp (show 0 < (H.filter (flip A i)).card by omega)
    obtain ⟨v,e⟩ := mem_filter.mp r
    obtain ⟨t,z⟩ := mem_filter.mp v
    have f := (card_le_card (filter_subset_filter (flip A i) (show H ⊆ U from filter_subset ..))).trans (low t u e z)
    omega
  exact (sum_lt_sum_of_nonempty live bound).ne (reverseCount A H H).symm

theorem bentFour (o : Asym A) (high : ¬Paint A S 4) : Four A S false := by
  let C := S.filter fun x => ∀ y ∈ S, ¬ A x y
  have low : Free A C := fun _ m _ n => (mem_filter.mp m).2 _ (mem_filter.mp n).1
  have h : ¬Paint A (S \ C) 3 := fun p => high (splitColors (freeColor low) p)
  have out (u) (m : u ∈ S \ C) : ∃ t ∈ S, A u t := by
    obtain ⟨i,n⟩ := mem_sdiff.mp m
    by_contra! no
    exact n (mem_filter.mpr ⟨i,no⟩)
  have ex : ∃ v ∈ S \ C, 2 ≤ ((S \ C).filter (A v)).card := by
    by_contra! cap
    exact h (boundedOutPaint (m:=1) o (fun x m => Nat.le_of_lt_succ (cap x m)))
  obtain ⟨v,m,p⟩ := ex
  obtain ⟨u,r,w,s,wu⟩ := doublePick p
  obtain ⟨i,vu⟩ := mem_filter.mp r
  obtain ⟨j,vw⟩ := mem_filter.mp s
  obtain ⟨t,l,wt⟩ := out w j
  have a := (mem_sdiff.mp i).1
  have b := (mem_sdiff.mp m).1
  have c := (mem_sdiff.mp j).1
  by_cases eq : t = u
  · subst t
    obtain ⟨z,f,uz⟩ := out u i
    exact ⟨w,c,v,b,u,a,z,f,o.ne vw,wu.symm,(o.ne vu).symm,
      fun e => o _ _ wt (e ▸ uz),fun e => o _ _ vu (e ▸ uz),(o.ne uz).symm,vw,vu,uz⟩
  exact ⟨u,a,v,b,w,c,t,l,o.ne vu,wu,(o.ne vw).symm,eq,fun e => o _ _ vw (e ▸ wt),
    (o.ne wt).symm,vu,vw,wt⟩
end BurrSix
end

section
namespace BurrSix
open ChainStar Finset BurrTri
open scoped Classical
variable {V : Type} {A R : V → V → Prop} {S U Y : Finset V} {x y : V} {n : ℕ}

theorem dryFlip (o : Asym A) (d : Dry A Y) : Dry (flip A) Y := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases ne : Y.Nonempty
    · obtain ⟨a,h,m⟩ := d _ Subset.rfl ne
      have s := ih _ (erase_ssubset h) (d.sub (erase_subset a Y))
      have z := s.add (x:=a) (fun i j => o j i)
        (.inr (fun _ q => m _ (mem_of_mem_erase q)))
      rwa [insert_erase h] at z
    exact fun _ s p => (ne (p.mono s)).elim

theorem peel (o : Asym A) (d : Dry A Y) (sign : R = A ∨ R = flip A)
    (h : ¬Paint A Y (n+1)) :
    ∃ B ⊆ Y, Dry A B ∧ (¬Paint A B n) ∧ ∀ x ∈ B, ∃ y ∈ Y, y ∉ B ∧ R x y := by
  have dr : Dry R Y := by
    rcases sign with rfl|rfl
    · exact d
    exact dryFlip o d
  have orr : Asym R := by
    rcases sign with rfl|rfl
    · exact o
    exact fun i j => o j i
  obtain ⟨C,u,a,b⟩ := dr.kernel orr
  have c : Paint A C 1 := by
    rcases sign with rfl|rfl
    · exact freeColor a
    exact (freeColor a).rev
  refine ⟨Y \ C,sdiff_subset,d.sub sdiff_subset,fun p => h (by rw [Nat.add_comm]; exact splitColors c p),?_⟩
  intro x m
  obtain ⟨i,j⟩ := mem_sdiff.mp m
  obtain ⟨y,r,e⟩ := (b x i).resolve_left j
  exact ⟨y,u r,fun l => (mem_sdiff.mp l).2 r,e⟩

def Six (A : V → V → Prop) (S : Finset V) (b : Bool) :=
  ∃ r ∈ S, ∃ s ∈ S, ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, ∃ t ∈ S,
    r ≠ s ∧ r ≠ u ∧ r ≠ v ∧ r ≠ w ∧ r ≠ t ∧ s ≠ u ∧ s ≠ v ∧ s ≠ w ∧ s ≠ t ∧
    v ≠ u ∧ w ≠ u ∧ w ≠ v ∧ t ≠ u ∧ t ≠ v ∧ t ≠ w ∧
    A r s ∧ A s u ∧ A v u ∧ A v w ∧ Last A b w t

theorem drySix (o : Asym A) (d : Dry A Y) (h : ¬Paint A Y 5) (b : Bool) : Six A Y b := by
  obtain ⟨B,b1,d1,h1,p1⟩ := peel (R:=flip A) o d (.inr rfl) h
  obtain ⟨C,b2,d2,h2,p2⟩ := peel (R:=flip A) o d1 (.inr rfl) h1
  obtain ⟨E,b3,d3,h3,p3⟩ := peel (R:=A) o d2 (.inl rfl) h2
  obtain ⟨F,b4,d4,h4,p4⟩ := peel (R:=flip A) o d3 (.inr rfl) h3
  have sign : (fun t w => Last A b w t) = A ∨ (fun t w => Last A b w t) = flip A := by
    cases b
    · exact .inr rfl
    exact .inl rfl
  obtain ⟨G,b5,_,h5,p5⟩ := peel o d4 sign h4
  have live : G.Nonempty := by by_contra! z; subst G; exact h5 clear
  obtain ⟨t,l⟩ := live
  obtain ⟨w,k,nw,wt⟩ := p5 _ l
  obtain ⟨v,j,nv,vw⟩ := p4 _ k
  obtain ⟨u,i,nu,vu⟩ := p3 _ j
  obtain ⟨s,a,ns,su⟩ := p2 _ i
  obtain ⟨r,m,nr,rs⟩ := p1 _ a
  have ne {x y : V} {Z : Finset V} (n : x ∉ Z) (p : y ∈ Z) : x ≠ y := fun e => n (e.symm ▸ p)
  have tl := b5 l
  have wk := b4 k
  have tk := b4 tl
  have vj := b3 j
  have wj := b3 wk
  have tj := b3 tk
  exact ⟨r,m,s,b1 a,u,b1 (b2 i),v,b1 (b2 vj),w,b1 (b2 wj),t,b1 (b2 tj),
    ne nr a,ne nr (b2 i),ne nr (b2 vj),ne nr (b2 wj),ne nr (b2 tj),
    ne ns i,ne ns vj,ne ns wj,ne ns tj,(ne nu j).symm,(ne nu wk).symm,(ne nv k).symm,
    (ne nu tk).symm,(ne nv tl).symm,(ne nw l).symm,rs,su,vu,vw,wt⟩

theorem maximalDry (o : Asym A) (S : Finset V) :
    ∃ Y ⊆ S, Dry A Y ∧ ∀ u ∈ S \ Y, (∃ r ∈ Y, ∃ s ∈ Y, A r s ∧ A s u) ∧
      (∃ s ∈ Y, ∃ t ∈ Y, A s u ∧ A u t ∧ s ≠ t) := by
  obtain ⟨Y,g,maxi⟩ := exists_max_image (S.powerset.filter (Dry A)) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      fun _ f p => (not_nonempty_empty (p.mono f)).elim⟩⟩
  obtain ⟨q,d⟩ := mem_filter.mp g
  have sub := mem_powerset.mp q
  refine ⟨Y,sub,d,?_⟩
  intro u h
  obtain ⟨i,n⟩ := mem_sdiff.mp h
  have fail : ¬Dry A (insert u Y) := by
    intro m
    have z := maxi _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset i sub),m⟩)
    rw [card_insert_of_notMem n] at z
    omega
  have fail' : ¬Dry (flip A) (insert u Y) := fun m => fail (dryFlip (A:=flip A) (fun i j => o j i) m)
  unfold Dry at fail'
  push Not at fail'
  obtain ⟨D,l,p,a⟩ := fail'
  have x : u ∈ D := by
    by_contra no
    obtain ⟨v,m,b⟩ := dryFlip o d D
      (fun _ h => (mem_insert.mp (l h)).resolve_left (fun e => no (e ▸ h))) p
    obtain ⟨w,j,t⟩ := a v m
    exact b _ j t
  obtain ⟨s,j,su⟩ := a u x
  obtain ⟨r,k,rs⟩ := a s j
  change A s u at su
  change A r s at rs
  have sj := (mem_insert.mp (l j)).resolve_left (o.ne su)
  have rk := (mem_insert.mp (l k)).resolve_left (fun e => o _ _ su (e ▸ rs))
  have ex : ∃ t ∈ Y, A u t := by by_contra! no; exact fail (d.add o (.inl no))
  obtain ⟨t,b,ut⟩ := ex
  exact ⟨⟨r,rk,s,sj,rs,su⟩,⟨s,sj,t,b,su,ut,fun e => o _ _ ut (e ▸ su)⟩⟩

theorem glue (o : Asym A) {b : Bool} (base : ∀ U : Finset V, ¬Paint A U n → Four A U b)
    (h : ¬Paint A S (5+n)) : Six A S b := by
  obtain ⟨Y,sub,d,p⟩ := maximalDry o S
  by_cases c : Paint A Y 5
  · obtain ⟨u,i,v,j,w,k,t,l,vu,wu,wv,tu,tv,tw,e,f,g⟩ := base (S \ Y) (fun q => h (splitColors c q))
    obtain ⟨r,a,s,m,rs,su⟩ := (p u i).1
    have ne {x y : V} (n : x ∈ Y) (q : y ∈ S \ Y) : x ≠ y := fun z => (mem_sdiff.mp q).2 (z ▸ n)
    exact ⟨r,sub a,s,sub m,u,sdiff_subset i,v,sdiff_subset j,w,sdiff_subset k,t,sdiff_subset l,
      o.ne rs,ne a i,ne a j,ne a k,ne a l,ne m i,ne m j,ne m k,ne m l,vu,wu,wv,tu,tv,tw,rs,su,e,f,g⟩
  obtain ⟨r,a,s,m,u,i,v,j,w,k,t,l,rest⟩ := drySix o d c b
  exact ⟨r,sub a,s,sub m,u,sub i,v,sub j,w,sub k,t,sub l,rest⟩

theorem nine (o : Asym A) (h : ¬Paint A S 8) : Six A S true :=
  glue (n:=3) o (fun _ => alternatingFour o) h

theorem ten (o : Asym A) (b : Bool) (h : ¬Paint A S 9) : Six A S b := by
  cases b
  · exact glue (n:=4) o (fun _ => bentFour o) h
  exact nine o (fun c => h (c.mono Subset.rfl (by decide)))
end BurrSix
end

section
section
namespace BurrTri
open Finset ChainStar
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D S : Finset V} {p q r s a b c d : ℕ}

theorem lowPool (o : Asym A)
    (high : ¬ Paint A D (2*(p+q+r+s)+7)) (sub : D ⊆ S)
    (no : ¬ BendRealized A S p q r s 1 0 0 0) :
    Resist (flip A) (D.filter fun x => (D.filter (flip A x)).card ≤ p+q+r+s+3) := by
  intro C u F v sc sf
  let L := (D \ C) \ F
  have pure : BendOut A L false p q r s := by
    by_contra miss
    exact high ((splitColors (freeColor sc).rev (splitColors (freeColor sf).rev
      (universalFront o miss))).mono Subset.rfl (by omega))
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,wz,xw,yw,P,Q,R,T,i,j,k,l,pc,qc,rc,tc,total⟩ := pure
  have ls : L ⊆ S := sdiff_subset.trans (sdiff_subset.trans sub)
  let B := P ∪ Q ∪ R ∪ T
  let H := ({x,y,z,w} : Finset V)
  have bs : B ⊆ L := by
    exact union_subset (union_subset (union_subset (i.trans (sdiff_subset.trans (filter_subset ..)))
      (j.trans (sdiff_subset.trans (filter_subset ..)))) (k.trans (sdiff_subset.trans (filter_subset ..))))
      (l.trans (sdiff_subset.trans (filter_subset ..)))
  have hs : H ⊆ L := insert_subset hx (insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hw)))
  have off (t) (m : t ∈ D) (e : A t x) (n : t ∉ B ∪ H) : False := by
    have a : ∀ h : V → Prop, L.filter h \ H ⊆ S.filter h \ H :=
      fun _ => sdiff_subset_sdiff (filter_subset_filter _ ls) Subset.rfl
    obtain ⟨nb,nh⟩ := not_or.mp (mt mem_union.mpr n)
    refine no ⟨x,ls hx,y,ls hy,z,ls hz,w,ls hw,xy,yz,wz,xw,yw,
      P,Q,R,T,{t},∅,∅,∅,i.trans (a _),j.trans (a _),k.trans (a _),l.trans (a _),
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub m,e⟩,nh⟩),
      empty_subset _,empty_subset _,empty_subset _,pc,qc,rc,tc,card_singleton _,rfl,rfl,rfl,?_⟩
    simp only [union_empty,union_singleton,Nat.add_zero]
    rw [card_insert_of_notMem (show t ∉ P ∪ Q ∪ R ∪ T from nb),total]
  have bd : D.filter (flip A x) ⊆ B ∪ {y,z,w} := by
    intro t m
    obtain ⟨mt,e⟩ := mem_filter.mp m
    have h : t ∈ B ∪ H := Classical.byContradiction fun n => off t mt e n
    rcases mem_union.mp h with b|h
    · exact mem_union_left _ b
    exact mem_union_right _ ((mem_insert.mp h).resolve_left (o.ne (show A t x from e)))
  have cap := card_le_card bd
  have n := card_union_le B {y,z,w}
  have z' := card_insert_le y {z,w}
  have w' := card_insert_le z {w}
  rw [card_singleton] at w'
  change B.card = _ at total
  have isD : L ⊆ D := sdiff_subset.trans sdiff_subset
  have free : ∀ t ∈ L, t ∉ C ∪ F :=
    fun t h g => (mem_union.mp g).elim (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_sdiff.mp h).2
  refine ⟨x,mem_filter.mpr ⟨isD hx,by omega⟩,?_⟩
  rintro (a|⟨t,m,e⟩)
  · exact free _ hx a
  exact off t (mem_filter.mp ((mem_union.mp m).elim (fun b => u b) (fun b => v b))).1 e
    (fun h => free t (union_subset bs hs h) m)

theorem firstIncoming (o : Asym A)
    (high : ¬ Paint A S (2*(p+q+r+s+(1+0+0+0))+5)) :
    BendRealized A S p q r s 1 0 0 0 := by
  by_contra no
  obtain ⟨D,sub,big,deg⟩ := colorCore o high
  have test := lowPool o (p:=p) (q:=q) (r:=r) (s:=s)
    (fun h => big (h.mono Subset.rfl (by omega))) sub no
  have rev : Asym (flip A) := fun x y => o y x
  apply no
  apply bendBack o ((filter_subset ..).trans sub) (reverseFive rev test)
  intro i hi
  obtain ⟨m,v⟩ := mem_filter.mp hi
  have d := deg i m
  unfold bothDeg at d
  have := card_le_card (filter_subset_filter (A i) sub)
  omega

theorem residual (o : Asym A) (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5))
    (no : ¬BendRealized A S p q r s a b c d) :
    r = 0 ∧ b = 0 ∧ d = 0 ∧ 0 < s ∧ 0 < c ∧ (a = 1 ∨ (a = 0 ∧ 0 < p)) := by
  obtain ⟨hr,hb,hd,hs,h⟩ := residualSide o high no
  have imp : a = 1 → c ≠ 0 := by
    intro ha hc
    subst a b c d
    exact no (firstIncoming o high)
  omega
end BurrTri

end

section
namespace BurrTri
open Finset ChainStar
open scoped Classical
variable {V : Type} {A : V → V → Prop} {D S : Finset V} {p q r s a b c d : ℕ}

theorem sinkPool (o : Asym A)
    (high : ¬ Paint A D (2*(p+q+r+s)+7)) (sub : D ⊆ S)
    (no : ¬ BendRealized A S p q r s 0 0 1 0) :
    Resist (flip A) (D.filter fun x => (D.filter (flip A x)).card ≤ p+q+r+s+3) := by
  intro C u F v sc sf
  let L := (D \ C) \ F
  have pure : BendOut A L false p q r s := by
    by_contra miss
    exact high ((splitColors (freeColor sc).rev (splitColors (freeColor sf).rev
      (universalFront o miss))).mono Subset.rfl (by omega))
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,yz,wz,xw,yw,P,Q,R,T,i,j,k,l,pc,qc,rc,tc,total⟩ := pure
  have ls : L ⊆ S := sdiff_subset.trans (sdiff_subset.trans sub)
  let B := P ∪ Q ∪ R ∪ T
  let H := ({x,y,z,w} : Finset V)
  have bs : B ⊆ L := by
    exact union_subset (union_subset (union_subset (i.trans (sdiff_subset.trans (filter_subset ..)))
      (j.trans (sdiff_subset.trans (filter_subset ..)))) (k.trans (sdiff_subset.trans (filter_subset ..))))
      (l.trans (sdiff_subset.trans (filter_subset ..)))
  have hs : H ⊆ L := insert_subset hx (insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hw)))
  have off (t) (m : t ∈ D) (e : A t z) (n : t ∉ B ∪ H) : False := by
    have a : ∀ h : V → Prop, L.filter h \ H ⊆ S.filter h \ H :=
      fun _ => sdiff_subset_sdiff (filter_subset_filter _ ls) Subset.rfl
    obtain ⟨nb,nh⟩ := not_or.mp (mt mem_union.mpr n)
    refine no ⟨x,ls hx,y,ls hy,z,ls hz,w,ls hw,xy,yz,wz,xw,yw,
      P,Q,R,T,∅,∅,{t},∅,i.trans (a _),j.trans (a _),k.trans (a _),l.trans (a _),
      empty_subset _,empty_subset _,singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub m,e⟩,nh⟩),
      empty_subset _,pc,qc,rc,tc,rfl,rfl,card_singleton _,rfl,?_⟩
    simp only [union_empty,union_singleton,Nat.add_zero]
    rw [card_insert_of_notMem (show t ∉ P ∪ Q ∪ R ∪ T from nb),total]
  have bd : D.filter (flip A z) ⊆ B ∪ {x,y,w} := by
    intro t m
    obtain ⟨mt,e⟩ := mem_filter.mp m
    have h : t ∈ B ∪ H := Classical.byContradiction fun n => off t mt e n
    rcases mem_union.mp h with b|h
    · exact mem_union_left _ b
    apply mem_union_right
    have ne := o.ne (show A t z from e)
    simp only [H,mem_insert,mem_singleton,ne,false_or] at h ⊢
    exact h
  have cap := card_le_card bd
  have n := card_union_le B {x,y,w}
  have z' := card_insert_le x {y,w}
  have w' := card_insert_le y {w}
  rw [card_singleton] at w'
  change B.card = _ at total
  have isD : L ⊆ D := sdiff_subset.trans sdiff_subset
  have free : ∀ t ∈ L, t ∉ C ∪ F :=
    fun t h g => (mem_union.mp g).elim (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_sdiff.mp h).2
  refine ⟨z,mem_filter.mpr ⟨isD hz,by omega⟩,?_⟩
  rintro (a|⟨t,m,e⟩)
  · exact free _ hz a
  exact off t (mem_filter.mp ((mem_union.mp m).elim (fun b => u b) (fun b => v b))).1 e
    (fun h => free t (union_subset bs hs h) m)

variable {x y z w t : V} {E : Finset V}

theorem sinkBack (o : Asym A) (sub : E ⊆ S)
    (deg : ∀ i ∈ E, p+q+r+s+4 ≤ (S.filter (A i)).card)
    (u : x ∈ E) (v : y ∈ E) (m : z ∈ E) (l : w ∈ E) (ht : t ∈ S)
    (xy : A x y) (yz : A y z) (wz : A w z) (tz : A t z)
    (xw : x ≠ w) (yw : y ≠ w) (xt : x ≠ t) (yt : y ≠ t) (wt : w ≠ t) :
    BendRealized A S p q r s 0 0 1 0 := by
  let H := ({x,y,z,w} : Finset V)
  have room (i) (a : i ∈ E) (e : i ∈ H) : p+q+r+s+1 ≤ (S.filter (A i) \ H).card := by
    apply quadRoom (T := H.erase i)
    · have := deg i a
      rw [card_erase_of_mem e]
      have bound : H.card ≤ 4 := by
        unfold H
        have := card_insert_le x {y,z,w}
        have := card_insert_le y {z,w}
        have := card_insert_le z {w}
        rw [card_singleton] at this
        omega
      omega
    intro j h f
    exact mem_erase.mpr ⟨(o.ne f).symm,h⟩
  have dx := room x u (by simp [H])
  have dy := room y v (by simp [H])
  have dz := room z m (by simp [H])
  have dw := room w l (by simp [H])
  have th : ({t} : Finset V).card = 1 := card_singleton _
  obtain ⟨P,hP,sP,dP⟩ := selectBlock (S.filter (A x) \ H) {t} p (by omega)
  obtain ⟨Q,hQ,sQ,dQ⟩ := selectBlock (S.filter (A y) \ H) ({t} ∪ P) q (by omega)
  obtain ⟨R,hR,sR,dR⟩ := selectBlock (S.filter (A z) \ H) ({t} ∪ P ∪ Q) r (by omega)
  obtain ⟨T,hT,sT,dT⟩ := selectBlock (S.filter (A w) \ H) ({t} ∪ P ∪ Q ∪ R) s (by omega)
  refine ⟨x,sub u,y,sub v,z,sub m,w,sub l,xy,yz,wz,xw,yw,P,Q,R,T,∅,∅,{t},∅,
    hP,hQ,hR,hT,empty_subset _,empty_subset _,singleton_subset_iff.mpr
    (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,tz⟩,?_⟩),empty_subset _,sP,sQ,sR,sT,rfl,rfl,th,rfl,?_⟩
  · simp [xt.symm,yt.symm,o.ne tz,wt.symm]
  simp only [union_empty]
  rw [show P ∪ Q ∪ R ∪ T ∪ {t} = {t} ∪ P ∪ Q ∪ R ∪ T by ac_rfl]
  omega

theorem sinkPair (o : Asym A) (sub : E ⊆ S)
    (deg : ∀ i ∈ E, p+q+r+s+4 ≤ (S.filter (A i)).card)
    (two : ∀ i ∈ E, ∃ a ∈ E, ∃ b ∈ E, A a i ∧ A b i ∧ a ≠ b)
    (no : ¬BendRealized A S p q r s 0 0 1 0) (hz : z ∈ E) :
    ∃ y ∈ E, ∃ w ∈ E, y ≠ w ∧ S.filter (flip A z) = {y,w} := by
  obtain ⟨y,v,w,l,yz,wz,yw⟩ := two z hz
  refine ⟨y,v,w,l,yw,Subset.antisymm ?_ (insert_subset (mem_filter.mpr ⟨sub v,yz⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨sub l,wz⟩)))⟩
  intro t h
  obtain ⟨m,tz⟩ := mem_filter.mp h
  by_contra miss
  simp only [mem_insert,mem_singleton,not_or] at miss
  have force (a b : V) (i : a ∈ E) (j : b ∈ E) (az : A a z) (bz : A b z)
      (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) : A b a := by
    by_contra ban
    obtain ⟨x,u,d,n,xa,da,xd⟩ := two a i
    by_cases xt : x = t
    · exact no (sinkBack o sub deg n i hz j m da az bz tz (fun e => ban (e ▸ da)) ab
        (fun e => xd (xt.trans e.symm)) at' bt)
    exact no (sinkBack o sub deg u i hz j m xa az bz tz (fun e => ban (e ▸ xa)) ab xt at' bt)
  exact o _ _ (force y w v l yz wz yw (Ne.symm miss.1) (Ne.symm miss.2))
    (force w y l v wz yz yw.symm (Ne.symm miss.2) (Ne.symm miss.1))

theorem sinkSource (o : Asym A) (high : ¬ Paint A D (2*(p+q+r+s)+7))
    (deg : ∀ i ∈ D, 2*(p+q+r+s)+7 ≤ bothDeg A D i)
    (no : ¬ BendRealized A D p q r s 0 0 1 0) :
    ∃ E ⊆ D, E.Nonempty ∧ Resist (flip A) E ∧
      (∀ B ⊆ E, Resist (flip A) B → E.card ≤ B.card) ∧
      ∀ z ∈ E, ∃ y ∈ E, ∃ w ∈ E, y ≠ w ∧ D.filter (flip A z) = {y,w} := by
  have obs := sinkPool o high Subset.rfl no
  obtain ⟨E,m,h,t,f,d⟩ := twoSuccessors (A:=flip A) (fun i j => o j i) obs
  have sub : E ⊆ D := m.trans (filter_subset ..)
  refine ⟨E,sub,h,t,f,fun _ a => sinkPair o sub ?_ d no a⟩
  intro i l
  have b := (mem_filter.mp (m l)).2
  have g := deg i (sub l)
  unfold bothDeg at g
  omega
end BurrTri

end

section
namespace BurrTri
open Finset ChainStar
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S : Finset V} {p q r s a b c d : ℕ}

theorem sinkIncoming (o : Asym A)
    (high : ¬ Paint A S (2*(p+q+r+s+(0+0+1+0))+5)) :
    BendRealized A S p q r s 0 0 1 0 := by
  by_contra no
  have h : ¬ Paint A S (2*(p+q+r+s)+7) := fun u => high (u.mono Subset.rfl (by omega))
  obtain ⟨D,sub,big,deg⟩ := colorCore o h
  have miss : ¬BendRealized A D p q r s 0 0 1 0 := by
    rintro ⟨x,m,y,n,z,u,w,v,xy,yz,wz,xw,yw,P,Q,R,T,I,J,K,L,i,j,k,l,e,f,g,t,rest⟩
    have lift : ∀ B : V → Prop, D.filter B \ {x,y,z,w} ⊆ S.filter B \ {x,y,z,w} :=
      fun _ => sdiff_subset_sdiff (filter_subset_filter _ sub) Subset.rfl
    exact no ⟨x,sub m,y,sub n,z,sub u,w,sub v,xy,yz,wz,xw,yw,P,Q,R,T,I,J,K,L,
      i.trans (lift _),j.trans (lift _),k.trans (lift _),l.trans (lift _),
      e.trans (lift _),f.trans (lift _),g.trans (lift _),t.trans (lift _),rest⟩
  obtain ⟨E,m,_,test,_,pair⟩ := sinkSource o big deg miss
  have rev : Asym (flip A) := fun i j => o j i
  apply Two.cover rev _ test
  apply twoDry rev
  intro i h
  obtain ⟨y,_,w,_,n,eq⟩ := pair i h
  exact (card_le_card (filter_subset_filter _ m)).trans (by rw [eq,card_pair n])

theorem finalResidual (o : Asym A) (high : ¬Paint A S (2*(p+q+r+s+(a+b+c+d))+5))
    (no : ¬BendRealized A S p q r s a b c d) :
    r = 0 ∧ b = 0 ∧ d = 0 ∧ 0 < s ∧ 0 < c ∧ (a = 1 ∨ (a = 0 ∧ 0 < p ∧ 2 ≤ c)) := by
  obtain ⟨hr,hb,hd,hs,hc,h⟩ := residual o high no
  have imp : a = 0 → c ≠ 1 := by
    intro ha h1
    subst a b c d
    exact no (sinkIncoming o high)
  omega
end BurrTri

end

section
open BurrEighteen BurrFifteen
/- Extracts from our FU02, FU07 and FU12B. Tree edge partition from Erdos548
   (Adamczewski / Epoch AI, as credited in BurrFC14). -/
namespace BurrRenew
open Finset BurrMixed SimpleGraph
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
variable {V : Type} {A : V → V → Prop} {k : ℕ} {T : Digraph (Fin k)}
  {S C : Finset V} {J : Finset (Fin k)} {f : Fin k → V} {p : V → V}
  {i u : Fin k}
def JoinedSeed (T : Digraph (Fin k)) (J : Finset (Fin k)) :=
  ∀ D : Set (Fin k), ∀ i ∈ J, ∀ j ∈ J, i ∈ D → j ∉ D →
    ∃ a ∈ J, ∃ b ∈ J, a ∈ D ∧ b ∉ D ∧ (fromRel T.Adj).Adj a b

theorem seedOne (T : Digraph (Fin k)) (i : Fin k) : JoinedSeed T {i} := by
  intro D a m b n h g
  rw [mem_singleton.mp m] at h
  exact (g ((mem_singleton.mp n).symm ▸ h)).elim

theorem seedInsert (con : JoinedSeed T J) (m : i ∈ J) (e : (fromRel T.Adj).Adj i u) :
    JoinedSeed T (insert u J) := by
  intro D a r b s h g
  by_cases v : i ∈ D
  · by_cases w : u ∈ D
    · have l := (mem_insert.mp s).resolve_left (fun t => g (t.symm ▸ w))
      obtain ⟨x,q,y,t,z⟩ := con D i m b l v g
      exact ⟨x,mem_insert_of_mem q,y,mem_insert_of_mem t,z⟩
    exact ⟨i,mem_insert_of_mem m,u,mem_insert_self _ _,v,w,e⟩
  by_cases w : u ∈ D
  · exact ⟨u,mem_insert_self _ _,i,mem_insert_of_mem m,w,v,e.symm⟩
  have l := (mem_insert.mp r).resolve_left (fun t => w (t ▸ h))
  obtain ⟨x,q,y,t,z⟩ := con D a l i m h v
  exact ⟨x,mem_insert_of_mem q,y,mem_insert_of_mem t,z⟩

theorem seedBoundary (tr : IsOrientedTree T) (con : JoinedSeed T J)
    (ne : J.Nonempty) (proper : J ≠ univ) :
    ∃ i ∈ J, ∃ u ∉ J, (fromRel T.Adj).Adj i u ∧
      ∀ j ∈ J, (fromRel T.Adj).Adj j u → j = i := by
  obtain ⟨a,ha⟩ := ne
  have edge : ∃ i ∈ J, ∃ u ∉ J, (fromRel T.Adj).Adj i u := by
    by_contra! no
    apply proper
    apply eq_univ_of_forall
    intro b
    obtain ⟨w⟩ := tr.2.connected.preconnected a b
    clear con proper
    induction w with
    | nil => exact ha
    | @cons x y z e _ ih =>
      apply ih
      by_contra hn
      exact no x ha y hn e
  obtain ⟨b,m,c,n,e⟩ := edge
  obtain ⟨D,d,h,_,_,cut⟩ := Erdos548.tree_edge_partition _ tr.2 b c e
  refine ⟨b,m,c,n,e,?_⟩
  intro j l t
  by_cases y : j ∈ D
  · exact (cut j y c h t).1
  obtain ⟨r,_,s,q,v,w,g⟩ := con D b m j l d y
  exact (n ((cut r v s w g).2 ▸ q)).elim

end BurrRenew
namespace BurrRenew
open SimpleGraph Finset BurrMixed
open scoped Classical
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
variable {V : Type} {A : V → V → Prop} {k : ℕ} {T : Digraph (Fin k)}
  {S C : Finset V} {J : Finset (Fin k)} {f : Fin k → V} {p : V → V}
  {i u a b c d : Fin k}

theorem seedParent (tr : IsOrientedTree T) (con : JoinedSeed T J)
    (m : i ∈ J) (n : u ∉ J) (e : (fromRel T.Adj).Adj i u)
    (t : Fits A T J C f) (ok : arcOk A T u i (f u) (f i))
    (l : f u ∈ C) (fresh : f u ∉ J.image f) : Fits A T (insert u J) C f := by
  obtain ⟨D,g,h,_,_,cut⟩ := Erdos548.tree_edge_partition _ tr.2 i u e
  have uniq (j) (q : j ∈ J) (r : (fromRel T.Adj).Adj j u) : j = i := by
    by_cases v : j ∈ D
    · exact (cut j v u h r).1
    obtain ⟨x,_,y,w,s,o,z⟩ := con D i m j q g v
    exact (n ((cut x s y o z).2 ▸ w)).elim
  have links (j) (q : j ∈ J) : arcOk A T u j (f u) (f j) := by
    constructor
    · intro r
      obtain rfl := uniq j q (adjOf tr r).symm
      exact ok.1 r
    intro r
    obtain rfl := uniq j q (adjOf tr r)
    exact ok.2 r
  simpa using addAt tr t l fresh n links

end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}

def rev (T : Digraph (Fin k)) : Digraph (Fin k) := ⟨flip T.Adj⟩
theorem reverseCritical (cr : Critical A T S) : Critical (flip A) (rev T) S := by
  have eq : fromRel (rev T).Adj = fromRel T.Adj := by
    ext i j
    simp only [fromRel_adj,rev,flip,or_comm]
  refine ⟨fun i j => cr.ori j i,⟨fun i j => cr.tree.1 j i,by rw [eq]; exact cr.tree.2⟩,
    cr.size,?_,?_,fun p => cr.big p.rev,fun i m => (cr.del i m).rev,?_,?_⟩
  · obtain ⟨i,j,l,a,b⟩ := cr.mixed
    exact ⟨l,j,i,b,a⟩
  · unfold Long
    rw [eq]
    exact cr.long
  · intro I p q t U s h
    rw [eq] at t
    obtain ⟨u,a,b,c⟩ := cr.low I p q t U s (fun w => h w.rev)
    exact ⟨u,a,b,fun i r j l e => c j l i r e⟩
  rintro ⟨u,a,b,c⟩
  exact cr.fail ⟨u,a,b,fun i r j l e => c j l i r e⟩
def Touch (T : Digraph (Fin k)) (i j : Fin k) := T.Adj i j ∨ T.Adj j i
def accepts (A : V → V → Prop) (T : Digraph (Fin k)) (v j : Fin k)
    (x y : V) := (T.Adj v j → A x y) ∧ (T.Adj j v → A y x)

def SingleParent (T : Digraph (Fin k)) (t a : Fin k) :=
  Touch T t a ∧ ∀ i, Touch T t i → i = a

theorem SingleParent.links (p : SingleParent T t a) (h : accepts A T t a z (f a)) :
    ∀ i, Touch T t i → accepts A T t i z (f i) :=
  fun i m => by rw [p.2 i m]; exact h

def LeafSet (T : Digraph (Fin k)) (O : Finset (Fin k)) (p : Fin k → Fin k) :=
  ∀ i ∈ O, SingleParent T i (p i)

theorem LeafSet.inside (leaf : LeafSet T O p) (cr : Critical A T S) (m : i ∈ O) :
    p i ∈ Oᶜ := by
  apply mem_compl.mpr
  intro b
  have q := leaf i m
  have adj : (fromRel T.Adj).Adj i (p i) := q.1.elim (adjOf cr.tree)
    (fun e => (adjOf cr.tree e).symm)
  have con := seedInsert (seedOne T i) (mem_singleton_self _) adj
  have n : ({p i,i} : Finset (Fin k)) ≠ univ := by
    intro e
    have h := congrArg card e
    rw [card_pair adj.ne.symm,card_univ,Fintype.card_fin] at h
    have := cr.size
    omega
  obtain ⟨c,r,d,l,h,_⟩ := seedBoundary cr.tree con ⟨_,mem_insert_self _ _⟩ n
  have edge := ((fromRel_adj _ _ _).mp h).2
  apply l
  rcases mem_insert.mp r with rfl|r
  · have q' := leaf _ b
    have u := q'.2 i q.1.symm
    exact mem_insert_of_mem (mem_singleton.mpr ((q'.2 _ edge).trans u.symm))
  rw [mem_singleton.mp r] at edge
  exact mem_insert.mpr (.inl (q.2 _ edge))

theorem LeafSet.cover (leaf : LeafSet T O p) (cr : Critical A T S) :
    covers T Oᶜ := by
  intro i j e
  by_cases m : i ∈ O
  · right
    rw [(leaf _ m).2 _ (.inl e)]
    exact leaf.inside cr m
  exact .inl (mem_compl.mpr m)

theorem dropCut (cr : Critical A T S) (cov : covers T Oᶜ) (fit : Fits A T Oᶜ S f) :
    ∃ D ⊆ O, D.Nonempty ∧
      (pool (pins A T Oᶜ f) (S \ Oᶜ.image f) D).card < D.card := by
  have h := BurrFourteen.blocked (D := O) cr cov fit (by rw [union_comm,union_compl])
    (disjoint_left.mpr fun _ q l => mem_compl.mp l q)
  have u : ¬rep O (S \ Oᶜ.image f) (pins A T Oᶜ f) := fun v => h (restrictStock v sdiff_subset)
  have d : V := f ⟨0,by have := cr.size; omega⟩
  rw [repHall _ _ _ d] at u
  push Not at u
  obtain ⟨D,s,q⟩ := u
  exact ⟨D,s,card_pos.mp (by omega),q⟩

def Requests (R : V → V → Prop) (A : V → V → Prop)
    (T : Digraph (Fin k)) (P : Finset (Fin k)) (p : Fin k → Fin k) :=
  ∀ t ∈ P, ∀ x y, R x y ↔ accepts A T t (p t) y x

theorem requestsOut (cr : Critical A T S) (out : ∀ i ∈ P, T.Adj (p i) i) :
    Requests A A T P p := by
  intro i m x y
  have b := out i m
  exact ⟨fun e => ⟨fun h => (cr.tree.1 _ _ b h).elim,fun _ => e⟩,fun h => h.2 b⟩

theorem requestsIn (cr : Critical A T S) (inc : ∀ i ∈ P, T.Adj i (p i)) :
    Requests (flip A) A T P p := by
  intro i m x y
  have b := inc i m
  exact ⟨fun e => ⟨fun _ => e,fun h => (cr.tree.1 _ _ b h).elim⟩,fun h => h.1 b⟩

noncomputable def qty (P : Finset (Fin k)) (p : Fin k → Fin k) (i : Fin k) :=
  (P.filter (fun t => p t = i)).card

end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}



variable {l₀ : Fin k}

theorem fourQty (lj : l₀ ≠ j) (la : l₀ ≠ a) (li : l₀ ≠ i)
    (ja : j ≠ a) (ji : j ≠ i) (ai : a ≠ i)
    (sub : ∀ t ∈ P, p t ∈ ({i,a,j,l₀} : Finset (Fin k))) :
    qty P p l₀ + qty P p j + qty P p a + qty P p i = P.card := by
  have h := card_eq_sum_card_fiberwise (s := P) (f := p) (t := {i,a,j,l₀}) sub
  rw [sum_insert (by simp [ai.symm,ji.symm,li.symm]),sum_insert (by simp [ja.symm,la.symm]),
    sum_insert (by simp [lj.symm]),sum_singleton] at h
  unfold qty
  omega



def FourImage (A : V → V → Prop) (S : Finset V) (p q r s a b c d : ℕ) :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, x ≠ w ∧ A x y ∧ A y z ∧ A z w ∧
    ∃ B C E G I J K L : Finset V,
      B ⊆ S.filter (A x) \ {x,y,z,w} ∧ C ⊆ S.filter (A y) \ {x,y,z,w} ∧
      E ⊆ S.filter (A z) \ {x,y,z,w} ∧ G ⊆ S.filter (A w) \ {x,y,z,w} ∧
      I ⊆ S.filter (flip A x) \ {x,y,z,w} ∧ J ⊆ S.filter (flip A y) \ {x,y,z,w} ∧
      K ⊆ S.filter (flip A z) \ {x,y,z,w} ∧ L ⊆ S.filter (flip A w) \ {x,y,z,w} ∧
      B.card = p ∧ C.card = q ∧ E.card = r ∧ G.card = s ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ L.card = d ∧
      (B ∪ C ∪ E ∪ G ∪ I ∪ J ∪ K ∪ L).card = p+q+r+s+(a+b+c+d)

theorem fourLeafCut (cr : Critical A T S)
    (le : LeafSet T (P ∪ N) p) (out : ∀ t ∈ P, T.Adj (p t) t)
    (inc : ∀ t ∈ N, T.Adj t (p t)) (eq : (P ∪ N)ᶜ = {i,a,j,l₀})
    (e1 : T.Adj l₀ j) (e2 : T.Adj j a) (e3 : T.Adj a i) (li : l₀ ≠ i)
    (ready : FourImage A S (qty P p l₀) (qty P p j) (qty P p a) (qty P p i) (qty N p l₀) (qty N p j) (qty N p a) (qty N p i)) : False := by
  have lj := (adjOf cr.tree e1).ne
  have ja := (adjOf cr.tree e2).ne
  have ai := (adjOf cr.tree e3).ne
  have la : l₀ ≠ a := by rintro rfl; exact cr.tree.1 _ _ e1 e2
  have ji : j ≠ i := by rintro rfl; exact cr.tree.1 _ _ e2 e3
  have cut (C : Finset (Fin k)) (h : C ⊆ P ∪ N) :=
    fourQty (P := C) (p := p) lj la li ja ji ai (fun t m => eq ▸ le.inside cr (h m))
  have ps := cut P subset_union_left
  have ns := cut N subset_union_right
  have dis : Disjoint P N := disjoint_left.mpr
    fun _ m b => cr.tree.1 _ _ (out _ m) (inc _ b)
  have len := card_add_card_compl (P ∪ N)
  have sz : (P ∪ N)ᶜ.card = 4 := by simp [eq,ai.symm,ji.symm,li.symm,ja.symm,la.symm,lj.symm]
  rw [Fintype.card_fin,card_union_of_disjoint dis,sz] at len
  obtain ⟨x,ux,y,uy,z,uz,w,uw,xw,xy,yz,zw,
    B,C,E,G,I,J,K,L,b1,b2,b3,b4,b5,b6,b7,b8,k1,k2,k3,k4,k5,k6,k7,k8,whole⟩ := ready
  have xz : x ≠ z := by rintro rfl; exact cr.ori _ _ xy yz
  have yw : y ≠ w := by rintro rfl; exact cr.ori _ _ yz zw
  let f := fun t => if t = i then w else if t = a then z else if t = j then y else x
  have fi : f i = w := by simp [f]
  have fa : f a = z := by simp [f,ai]
  have fj : f j = y := by simp [f,ji,ja]
  have fl : f l₀ = x := by simp [f,li,la,lj]
  have base : Fits A T {l₀} S f := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,fl] using ux
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun h => (Asym.ne cr.tree.1 h rfl).elim
  have con := seedOne T l₀
  have t1 : Fits A T {j,l₀} S f := by
    refine seedParent cr.tree con (mem_singleton_self _) (by simp [lj.symm])
      (adjOf cr.tree e1) base ?_ (by rwa [fj]) ?_
    · rw [fj,fl]
      exact ⟨fun q => (cr.tree.1 _ _ e1 q).elim,fun _ => xy⟩
    simp [fj,fl,(cr.ori.ne xy).symm]
  have co1 := seedInsert con (mem_singleton_self _) (adjOf cr.tree e1)
  have t2 : Fits A T {a,j,l₀} S f := by
    refine seedParent cr.tree co1 (mem_insert_self _ _) (by simp [la.symm,ja.symm])
      (adjOf cr.tree e2) t1 ?_ (by rwa [fa]) ?_
    · rw [fa,fj]
      exact ⟨fun q => (cr.tree.1 _ _ e2 q).elim,fun _ => yz⟩
    simp [fa,fj,fl,(cr.ori.ne yz).symm,xz.symm]
  have co2 := seedInsert co1 (mem_insert_self _ _) (adjOf cr.tree e2)
  have fit : Fits A T (P ∪ N)ᶜ S f := by
    rw [eq]
    refine seedParent cr.tree co2 (mem_insert_self _ _) (by simp [li.symm,ji.symm,ai.symm])
      (adjOf cr.tree e3) t2 ?_ (by rwa [fi]) ?_
    · rw [fi,fa]
      exact ⟨fun q => (cr.tree.1 _ _ e3 q).elim,fun _ => zw⟩
    simp [fi,fa,fj,fl,(cr.ori.ne zw).symm,xw.symm,yw.symm]
  obtain ⟨D,s,_,bad⟩ := dropCut cr (le.cover cr) fit
  let U := pool (pins A T (P ∪ N)ᶜ f) (S \ (P ∪ N)ᶜ.image f) D
  change U.card < D.card at bad
  have block (G : Finset (Fin k)) (R : V → V → Prop) (req : Requests R A T G p)
      (b : Fin k) (r : V) (fr : f b = r) (Z : Finset V)
      (sub : Z ⊆ S.filter (R r) \ {x,y,z,w}) (num : Z.card = qty G p b) :
      (Z \ U).card + qty (D ∩ G) p b ≤ Z.card := by
    by_cases hh : ∃ t ∈ D ∩ G, p t = b
    · obtain ⟨t,mt,pt⟩ := hh
      obtain ⟨dt,gt⟩ := mem_inter.mp mt
      have l : Z ⊆ U := by
        intro α m
        obtain ⟨c1,c2⟩ := mem_sdiff.mp (sub m)
        obtain ⟨sm,g⟩ := mem_filter.mp c1
        have nn : α ∉ (P ∪ N)ᶜ.image f := by
          rwa [eq,image_insert,image_insert,image_insert,image_singleton,fi,fa,fj,fl,
            show ({w,z,y,x} : Finset V) = {x,y,z,w} by ext; simp; tauto]
        have d := (req t gt (f (p t)) α).mp (by rwa [pt,fr])
        refine enterPool (mem_sdiff.mpr ⟨sm,nn⟩) ⟨t,dt,?_⟩
        intro a h
        exact ⟨iff_of_false (fun q => mem_compl.mp h (q ▸ s dt))
          (fun q => nn (mem_image.mpr ⟨_,h,q.symm⟩)),
          fun q => ((le _ (s dt)).links (f := f) d a (.inl q)).1 q,
          fun q => ((le _ (s dt)).links (f := f) d a (.inr q)).2 q⟩

      have lt : qty (D ∩ G) p b ≤ Z.card := (card_le_card (filter_subset_filter _ inter_subset_right)).trans num.ge
      rw [sdiff_eq_empty_iff_subset.mpr l,card_empty,zero_add]
      exact lt
    have z0 : qty (D ∩ G) p b = 0 := by
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t m =>
        hh ⟨t,(mem_filter.mp m).1,(mem_filter.mp m).2⟩)
    rw [z0,add_zero]
    exact card_le_card sdiff_subset
  have d1 := block P A (requestsOut cr out) l₀ x fl B b1 k1
  have d2 := block P A (requestsOut cr out) j y fj C b2 k2
  have d3 := block P A (requestsOut cr out) a z fa E b3 k3
  have d4 := block P A (requestsOut cr out) i w fi G b4 k4
  have d5 := block N (flip A) (requestsIn cr inc) l₀ x fl I b5 k5
  have d6 := block N (flip A) (requestsIn cr inc) j y fj J b6 k6
  have d7 := block N (flip A) (requestsIn cr inc) a z fa K b7 k7
  have d8 := block N (flip A) (requestsIn cr inc) i w fi L b8 k8
  have ps' := cut (D ∩ P) (inter_subset_right.trans subset_union_left)
  have ns' := cut (D ∩ N) (inter_subset_right.trans subset_union_right)
  have dx : D = D ∩ P ∪ D ∩ N := by rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  have dl : D.card ≤ (D ∩ P).card + (D ∩ N).card :=
    (congrArg card dx).le.trans (card_union_le _ _)
  have lo := card_le_card_sdiff_add_card (s := B ∪ C ∪ E ∪ G ∪ I ∪ J ∪ K ∪ L) (t := U)
  simp only [union_sdiff_distrib] at lo
  have h1 := card_union_le ((B \ U)) (C \ U)
  have h2 := card_union_le ((B \ U) ∪ (C \ U)) (E \ U)
  have h3 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U)) (G \ U)
  have h4 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U)) (I \ U)
  have h5 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U) ∪ (I \ U)) (J \ U)
  have h6 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U) ∪ (I \ U) ∪ (J \ U)) (K \ U)
  have h7 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U) ∪ (I \ U) ∪ (J \ U) ∪ (K \ U)) (L \ U)
  omega
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}



variable {l₀ : Fin k}

def BentImage (A : V → V → Prop) (S : Finset V) (p q r s a b c d : ℕ) :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S, x ≠ w ∧ A x y ∧ A y z ∧ A w z ∧ y ≠ w ∧
    ∃ B C E G I J K L : Finset V,
      B ⊆ S.filter (A x) \ {x,y,z,w} ∧ C ⊆ S.filter (A y) \ {x,y,z,w} ∧
      E ⊆ S.filter (A z) \ {x,y,z,w} ∧ G ⊆ S.filter (A w) \ {x,y,z,w} ∧
      I ⊆ S.filter (flip A x) \ {x,y,z,w} ∧ J ⊆ S.filter (flip A y) \ {x,y,z,w} ∧
      K ⊆ S.filter (flip A z) \ {x,y,z,w} ∧ L ⊆ S.filter (flip A w) \ {x,y,z,w} ∧
      B.card = p ∧ C.card = q ∧ E.card = r ∧ G.card = s ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ L.card = d ∧
      (B ∪ C ∪ E ∪ G ∪ I ∪ J ∪ K ∪ L).card = p+q+r+s+(a+b+c+d)

theorem bentLeafCut (cr : Critical A T S)
    (le : LeafSet T (P ∪ N) p) (out : ∀ t ∈ P, T.Adj (p t) t)
    (inc : ∀ t ∈ N, T.Adj t (p t)) (eq : (P ∪ N)ᶜ = {i,a,j,l₀})
    (e1 : T.Adj l₀ j) (e2 : T.Adj j a) (e3 : T.Adj i a) (ji : j ≠ i) (li : l₀ ≠ i)
    (ready : BentImage A S (qty P p l₀) (qty P p j) (qty P p a) (qty P p i) (qty N p l₀) (qty N p j) (qty N p a) (qty N p i)) : False := by
  have lj := (adjOf cr.tree e1).ne
  have ja := (adjOf cr.tree e2).ne
  have ai := (adjOf cr.tree e3).ne.symm
  have la : l₀ ≠ a := by rintro rfl; exact cr.tree.1 _ _ e1 e2

  have cut (C : Finset (Fin k)) (h : C ⊆ P ∪ N) :=
    fourQty (P := C) (p := p) lj la li ja ji ai (fun t m => eq ▸ le.inside cr (h m))
  have ps := cut P subset_union_left
  have ns := cut N subset_union_right
  have dis : Disjoint P N := disjoint_left.mpr
    fun _ m b => cr.tree.1 _ _ (out _ m) (inc _ b)
  have len := card_add_card_compl (P ∪ N)
  have sz : (P ∪ N)ᶜ.card = 4 := by simp [eq,ai.symm,ji.symm,li.symm,ja.symm,la.symm,lj.symm]
  rw [Fintype.card_fin,card_union_of_disjoint dis,sz] at len
  obtain ⟨x,ux,y,uy,z,uz,w,uw,xw,xy,yz,zw,yw,
    B,C,E,G,I,J,K,L,b1,b2,b3,b4,b5,b6,b7,b8,k1,k2,k3,k4,k5,k6,k7,k8,whole⟩ := ready
  have xz : x ≠ z := by rintro rfl; exact cr.ori _ _ xy yz

  let f := fun t => if t = i then w else if t = a then z else if t = j then y else x
  have fi : f i = w := by simp [f]
  have fa : f a = z := by simp [f,ai]
  have fj : f j = y := by simp [f,ji,ja]
  have fl : f l₀ = x := by simp [f,li,la,lj]
  have base : Fits A T {l₀} S f := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,fl] using ux
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun h => (Asym.ne cr.tree.1 h rfl).elim
  have con := seedOne T l₀
  have t1 : Fits A T {j,l₀} S f := by
    refine seedParent cr.tree con (mem_singleton_self _) (by simp [lj.symm])
      (adjOf cr.tree e1) base ?_ (by rwa [fj]) ?_
    · rw [fj,fl]
      exact ⟨fun q => (cr.tree.1 _ _ e1 q).elim,fun _ => xy⟩
    simp [fj,fl,(cr.ori.ne xy).symm]
  have co1 := seedInsert con (mem_singleton_self _) (adjOf cr.tree e1)
  have t2 : Fits A T {a,j,l₀} S f := by
    refine seedParent cr.tree co1 (mem_insert_self _ _) (by simp [la.symm,ja.symm])
      (adjOf cr.tree e2) t1 ?_ (by rwa [fa]) ?_
    · rw [fa,fj]
      exact ⟨fun q => (cr.tree.1 _ _ e2 q).elim,fun _ => yz⟩
    simp [fa,fj,fl,(cr.ori.ne yz).symm,xz.symm]
  have co2 := seedInsert co1 (mem_insert_self _ _) (adjOf cr.tree e2)
  have fit : Fits A T (P ∪ N)ᶜ S f := by
    rw [eq]
    refine seedParent cr.tree co2 (mem_insert_self _ _) (by simp [li.symm,ji.symm,ai.symm])
      (adjOf cr.tree e3).symm t2 ?_ (by rwa [fi]) ?_
    · rw [fi,fa]
      exact ⟨fun _ => zw,fun q => (cr.tree.1 _ _ e3 q).elim⟩
    simp [fi,fa,fj,fl,cr.ori.ne zw,xw.symm,yw.symm]
  obtain ⟨D,s,_,bad⟩ := dropCut cr (le.cover cr) fit
  let U := pool (pins A T (P ∪ N)ᶜ f) (S \ (P ∪ N)ᶜ.image f) D
  change U.card < D.card at bad
  have block (G : Finset (Fin k)) (R : V → V → Prop) (req : Requests R A T G p)
      (b : Fin k) (r : V) (fr : f b = r) (Z : Finset V)
      (sub : Z ⊆ S.filter (R r) \ {x,y,z,w}) (num : Z.card = qty G p b) :
      (Z \ U).card + qty (D ∩ G) p b ≤ Z.card := by
    by_cases hh : ∃ t ∈ D ∩ G, p t = b
    · obtain ⟨t,mt,pt⟩ := hh
      obtain ⟨dt,gt⟩ := mem_inter.mp mt
      have l : Z ⊆ U := by
        intro α m
        obtain ⟨c1,c2⟩ := mem_sdiff.mp (sub m)
        obtain ⟨sm,g⟩ := mem_filter.mp c1
        have nn : α ∉ (P ∪ N)ᶜ.image f := by
          rwa [eq,image_insert,image_insert,image_insert,image_singleton,fi,fa,fj,fl,
            show ({w,z,y,x} : Finset V) = {x,y,z,w} by ext; simp; tauto]
        have d := (req t gt (f (p t)) α).mp (by rwa [pt,fr])
        refine enterPool (mem_sdiff.mpr ⟨sm,nn⟩) ⟨t,dt,?_⟩
        intro a h
        exact ⟨iff_of_false (fun q => mem_compl.mp h (q ▸ s dt))
          (fun q => nn (mem_image.mpr ⟨_,h,q.symm⟩)),
          fun q => ((le _ (s dt)).links (f := f) d a (.inl q)).1 q,
          fun q => ((le _ (s dt)).links (f := f) d a (.inr q)).2 q⟩

      have lt : qty (D ∩ G) p b ≤ Z.card := (card_le_card (filter_subset_filter _ inter_subset_right)).trans num.ge
      rw [sdiff_eq_empty_iff_subset.mpr l,card_empty,zero_add]
      exact lt
    have z0 : qty (D ∩ G) p b = 0 := by
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t m =>
        hh ⟨t,(mem_filter.mp m).1,(mem_filter.mp m).2⟩)
    rw [z0,add_zero]
    exact card_le_card sdiff_subset
  have d1 := block P A (requestsOut cr out) l₀ x fl B b1 k1
  have d2 := block P A (requestsOut cr out) j y fj C b2 k2
  have d3 := block P A (requestsOut cr out) a z fa E b3 k3
  have d4 := block P A (requestsOut cr out) i w fi G b4 k4
  have d5 := block N (flip A) (requestsIn cr inc) l₀ x fl I b5 k5
  have d6 := block N (flip A) (requestsIn cr inc) j y fj J b6 k6
  have d7 := block N (flip A) (requestsIn cr inc) a z fa K b7 k7
  have d8 := block N (flip A) (requestsIn cr inc) i w fi L b8 k8
  have ps' := cut (D ∩ P) (inter_subset_right.trans subset_union_left)
  have ns' := cut (D ∩ N) (inter_subset_right.trans subset_union_right)
  have dx : D = D ∩ P ∪ D ∩ N := by rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  have dl : D.card ≤ (D ∩ P).card + (D ∩ N).card :=
    (congrArg card dx).le.trans (card_union_le _ _)
  have lo := card_le_card_sdiff_add_card (s := B ∪ C ∪ E ∪ G ∪ I ∪ J ∪ K ∪ L) (t := U)
  simp only [union_sdiff_distrib] at lo
  have h1 := card_union_le ((B \ U)) (C \ U)
  have h2 := card_union_le ((B \ U) ∪ (C \ U)) (E \ U)
  have h3 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U)) (G \ U)
  have h4 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U)) (I \ U)
  have h5 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U) ∪ (I \ U)) (J \ U)
  have h6 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U) ∪ (I \ U) ∪ (J \ U)) (K \ U)
  have h7 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (G \ U) ∪ (I \ U) ∪ (J \ U) ∪ (K \ U)) (L \ U)
  omega
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}



variable {l₀ : Fin k}


abbrev Profile4 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def Feasible4 (M : Profile4) (T : Digraph (Fin k)) : Prop :=
  ∃ (P N : Finset (Fin k)) (p : Fin k → Fin k) (l₀ j a i : Fin k),
    LeafSet T (P ∪ N) p ∧ (∀ t ∈ P, T.Adj (p t) t) ∧ (∀ t ∈ N, T.Adj t (p t)) ∧
    (P ∪ N)ᶜ = {i,a,j,l₀} ∧ T.Adj l₀ j ∧ T.Adj j a ∧ T.Adj a i ∧ l₀ ≠ i ∧
    M (qty P p l₀) (qty P p j) (qty P p a) (qty P p i)
      (qty N p l₀) (qty N p j) (qty N p a) (qty N p i)

def Proved4 (M : Profile4) (A : V → V → Prop) (S : Finset V) :=
  ∀ p q r s a b c d : ℕ, M p q r s a b c d →
    ¬ChainStar.Paint A S (2*(p+q+r+s+(a+b+c+d))+5) →
    ChainStar.QuadRealized A S p q r s a b c d

theorem fourTransfer (cr : Critical A T S) {M : Profile4} (ready : Proved4 M A S) :
    ¬Feasible4 M T := by
  rintro ⟨P,N,p,l₀,j,a,i,le,out,inc,eq,e1,e2,e3,li,ok⟩
  have lj := (adjOf cr.tree e1).ne
  have ja := (adjOf cr.tree e2).ne
  have ai := (adjOf cr.tree e3).ne
  have la : l₀ ≠ a := by rintro rfl; exact cr.tree.1 _ _ e1 e2
  have ji : j ≠ i := by rintro rfl; exact cr.tree.1 _ _ e2 e3
  have cut (C : Finset (Fin k)) (h : C ⊆ P ∪ N) :=
    fourQty (P := C) (p := p) lj la li ja ji ai (fun t m => eq ▸ le.inside cr (h m))
  have ps := cut P subset_union_left
  have ns := cut N subset_union_right
  have dis : Disjoint P N := disjoint_left.mpr
    fun _ m b => cr.tree.1 _ _ (out _ m) (inc _ b)
  have len := card_add_card_compl (P ∪ N)
  have sz : (P ∪ N)ᶜ.card = 4 := by simp [eq,ai.symm,ji.symm,li.symm,ja.symm,la.symm,lj.symm]
  rw [Fintype.card_fin,card_union_of_disjoint dis,sz] at len
  obtain ⟨x,u,y,v,z,w,t,o,xy,yz,zt,xt,r⟩ := ready _ _ _ _ _ _ _ _ ok
    (by rw [ps,ns,show 2*(P.card+N.card)+5 = 2*k-3 by omega]; exact cr.big)
  exact fourLeafCut cr le out inc eq e1 e2 e3 li ⟨x,u,y,v,z,w,t,o,xt,xy,yz,zt,r⟩

end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}



variable {l₀ : Fin k}


def Bent4 (M : Profile4) (T : Digraph (Fin k)) : Prop :=
  ∃ (P N : Finset (Fin k)) (p : Fin k → Fin k) (l₀ j a i : Fin k),
    LeafSet T (P ∪ N) p ∧ (∀ t ∈ P, T.Adj (p t) t) ∧ (∀ t ∈ N, T.Adj t (p t)) ∧
    (P ∪ N)ᶜ = {i,a,j,l₀} ∧ T.Adj l₀ j ∧ T.Adj j a ∧ T.Adj i a ∧ j ≠ i ∧ l₀ ≠ i ∧
    M (qty P p l₀) (qty P p j) (qty P p a) (qty P p i)
      (qty N p l₀) (qty N p j) (qty N p a) (qty N p i)

def SolvedBent (M : Profile4) (A : V → V → Prop) (S : Finset V) :=
  ∀ p q r s a b c d : ℕ, M p q r s a b c d →
    ¬ChainStar.Paint A S (2*(p+q+r+s+(a+b+c+d))+5) →
    BentImage A S p q r s a b c d

theorem bentTransfer (cr : Critical A T S) {M : Profile4} (ready : SolvedBent M A S) :
    ¬Bent4 M T := by
  rintro ⟨P,N,p,l₀,j,a,i,le,out,inc,eq,e1,e2,e3,ji,li,ok⟩
  have lj := (adjOf cr.tree e1).ne
  have ja := (adjOf cr.tree e2).ne
  have ai := (adjOf cr.tree e3).ne.symm
  have la : l₀ ≠ a := by rintro rfl; exact cr.tree.1 _ _ e1 e2

  have cut (C : Finset (Fin k)) (h : C ⊆ P ∪ N) :=
    fourQty (P := C) (p := p) lj la li ja ji ai (fun t m => eq ▸ le.inside cr (h m))
  have ps := cut P subset_union_left
  have ns := cut N subset_union_right
  have dis : Disjoint P N := disjoint_left.mpr
    fun _ m b => cr.tree.1 _ _ (out _ m) (inc _ b)
  have len := card_add_card_compl (P ∪ N)
  have sz : (P ∪ N)ᶜ.card = 4 := by simp [eq,ai.symm,ji.symm,li.symm,ja.symm,la.symm,lj.symm]
  rw [Fintype.card_fin,card_union_of_disjoint dis,sz] at len
  exact bentLeafCut cr le out inc eq e1 e2 e3 ji li (ready _ _ _ _ _ _ _ _ ok
    (by rw [ps,ns,show 2*(P.card+N.card)+5 = 2*k-3 by omega]; exact cr.big))

end BurrRenew

end

section
/-! From terminal leaf counts to an orientation restriction on the tight FC cut.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. -/
namespace BurrTri
open Finset SimpleGraph BurrMixed BurrRenew
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k : ℕ} {A : V → V → Prop} {T : Digraph (Fin k)}
    {S : Finset V} {P N I J : Finset (Fin k)} {p : Fin k → Fin k} {x y z w : Fin k}

def LeftOver (p _q r s a b c d : ℕ) : Prop :=
  r = 0 ∧ b = 0 ∧ d = 0 ∧ 0 < s ∧ 0 < c ∧ (a = 1 ∨ (a = 0 ∧ 0 < p ∧ 2 ≤ c))

theorem treeResidual (cr : Critical A T S) :
    ¬Bent4 (fun p q r s a b c d => ¬LeftOver p q r s a b c d) T := by
  apply bentTransfer cr
  intro p q r s a b c d miss high
  have yes : ChainStar.BendRealized A S p q r s a b c d :=
    Classical.byContradiction fun no => miss (finalResidual cr.ori high no)
  obtain ⟨x,u,y,v,z,t,w,l,xy,yz,wz,ne,nw,h⟩ := yes
  exact ⟨x,u,y,v,z,t,w,l,ne,xy,yz,wz,nw,h⟩

/-- If the first two arcs are consecutive, there is a leaf entering
their last vertex. The third arc must point to that same vertex. -/
theorem consecutive (cr : Critical A T S)
    (le : LeafSet T (P ∪ N) p) (out : ∀ t ∈ P, T.Adj (p t) t)
    (inc : ∀ t ∈ N, T.Adj t (p t)) (eq : (P ∪ N)ᶜ = {x,y,z,w})
    (e : T.Adj x y) (f : T.Adj y z) (g : (fromRel T.Adj).Adj z w)
    (yw : y ≠ w) (xw : x ≠ w) :
    T.Adj w z ∧ 0 < qty N p z ∧ qty N p y = 0 ∧ qty P p z = 0 ∧
      qty N p w = 0 ∧ 0 < qty P p w ∧ qty N p x ≤ 1 := by
  have perm : (P ∪ N)ᶜ = {w,z,y,x} := by rw [eq]; ext; simp; tauto
  rcases ((fromRel_adj _ _ _).mp g).2 with t|t
  · have r : Proved4 (fun _ _ _ _ _ _ _ _ => True) A S :=
      fun _ _ _ _ _ _ _ _ _ => ChainStar.directedFour cr.ori _ _ _ _ _ _ _ _
    exact (fourTransfer cr r ⟨P,N,p,x,y,z,w,le,out,inc,perm,e,f,t,xw,trivial⟩).elim
  have r : LeftOver (qty P p x) (qty P p y) (qty P p z) (qty P p w)
      (qty N p x) (qty N p y) (qty N p z) (qty N p w) :=
    Classical.byContradiction fun a => treeResidual cr ⟨P,N,p,x,y,z,w,le,out,inc,perm,e,f,t,yw,xw,a⟩
  unfold LeftOver at r
  exact ⟨t,r.2.2.2.2.1,r.2.1,r.1,r.2.2.1,r.2.2.2.1,by omega⟩

theorem noRun (cr : Critical A T S)
    (le : LeafSet T (P ∪ N) p) (out : ∀ t ∈ P, T.Adj (p t) t)
    (inc : ∀ t ∈ N, T.Adj t (p t)) (eq : (P ∪ N)ᶜ = {x,y,z,w})
    (g : (fromRel T.Adj).Adj z w) (yw : y ≠ w) (xw : x ≠ w)
    (bare : ∀ t ∈ P ∪ N, p t ≠ z) :
    (T.Adj x y → ¬T.Adj y z) ∧ (T.Adj y x → ¬T.Adj z y) := by
  have zero (B : Finset (Fin k)) (s : B ⊆ P ∪ N) : qty B p z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i m =>
      bare i (s (mem_filter.mp m).1) (mem_filter.mp m).2)
  constructor
  · intro e f
    exact (zero N subset_union_right).not_gt (consecutive cr le out inc eq e f g yw xw).2.1
  intro e f
  have lr : LeafSet (rev T) (N ∪ P) p := by
    rw [union_comm]
    exact fun i m => ⟨(le i m).1.symm,fun j v => (le i m).2 j v.symm⟩
  have gr : (fromRel (rev T).Adj).Adj z w := by
    simpa only [fromRel_adj,rev,flip,or_comm] using g
  exact (zero P subset_union_left).not_gt (consecutive (reverseCritical cr) lr inc out
    (by rw [union_comm]; exact eq) e f gr yw xw).2.1

def Alternates (T : Digraph (Fin k)) (x y z w : Fin k) :=
  (T.Adj x y ∧ T.Adj z y ∧ T.Adj z w) ∨ (T.Adj y x ∧ T.Adj y z ∧ T.Adj w z)

theorem alternating (cr : Critical A T S)
    (le : LeafSet T (P ∪ N) p) (out : ∀ t ∈ P, T.Adj (p t) t)
    (inc : ∀ t ∈ N, T.Adj t (p t)) (eq : (P ∪ N)ᶜ = {x,y,z,w})
    (e : (fromRel T.Adj).Adj x y) (f : (fromRel T.Adj).Adj y z) (g : (fromRel T.Adj).Adj z w)
    (xz : x ≠ z) (yw : y ≠ w) (xw : x ≠ w)
    (bare : ∀ t ∈ P ∪ N, p t = x ∨ p t = w) : Alternates T x y z w := by
  have a := noRun cr le out inc eq g yw xw
    (fun t m => (bare t m).elim (fun h => h.symm ▸ xz) (fun h => h.symm ▸ g.ne.symm))
  have perm : (P ∪ N)ᶜ = {w,z,y,x} := by rw [eq]; ext; simp; tauto
  have b := noRun cr le out inc perm e.symm xz.symm xw.symm
    (fun t m => (bare t m).elim (fun h => h.symm ▸ e.ne) (fun h => h.symm ▸ yw.symm))
  have h₁ := ((fromRel_adj _ _ _).mp e).2
  have h₂ := ((fromRel_adj _ _ _).mp f).2
  have h₃ := ((fromRel_adj _ _ _).mp g).2
  unfold Alternates
  tauto

end BurrTri
end
end

section
/- Recombination of FU09B by Rafael Jerônimo de Lima e Silva with Codex. -/
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrEighteen BurrFifteen BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}


def SpineThree (T : Digraph (Fin k)) : Prop :=
  ∃ (P N : Finset (Fin k)) (p : Fin k → Fin k) (i j a : Fin k),
    LeafSet T (P ∪ N) p ∧ (∀ t ∈ P, T.Adj (p t) t) ∧ (∀ t ∈ N, T.Adj t (p t)) ∧
    (P ∪ N)ᶜ = {j,i,a} ∧ T.Adj a i ∧ T.Adj j a ∧ i ≠ j

theorem qtySum (ij : i ≠ j) (ai : a ≠ i) (aj : a ≠ j)
    (sub : ∀ t ∈ P, p t ∈ ({j,i,a} : Finset (Fin k))) :
    qty P p i + qty P p a + qty P p j = P.card := by
  have h := card_eq_sum_card_fiberwise (s := P) (f := p) (t := {j,i,a}) sub
  rw [sum_insert (by simp [ij.symm,aj.symm]),sum_insert (by simp [ai.symm]),sum_singleton] at h
  unfold qty
  omega

def SpineWitness (A : V → V → Prop) (S : Finset V) :=
  ∀ p q r a b c : ℕ, ¬ChainStar.Paint A S (2*(p+q+r+(a+b+c))+3) →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, A z y ∧ A y x ∧
    ∃ P Q R I J K : Finset V, P ⊆ S.filter (A x) \ {z,x,y} ∧
      Q ⊆ S.filter (A y) \ {z,x,y} ∧ R ⊆ S.filter (A z) \ {z,x,y} ∧
      I ⊆ S.filter (flip A x) \ {z,x,y} ∧ J ⊆ S.filter (flip A y) \ {z,x,y} ∧
      K ⊆ S.filter (flip A z) \ {z,x,y} ∧ P.card = p ∧ Q.card = q ∧ R.card = r ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c)

theorem spineCut (cr : Critical A T S) (ready : SpineWitness A S) : ¬SpineThree T := by
  rintro ⟨P,N,p,i,j,a,le,out,inc,eq,a1,edge,ij⟩
  have ai' := (adjOf cr.tree a1).ne
  have aj' := (adjOf cr.tree edge).ne.symm
  have cut (C : Finset (Fin k)) (h : C ⊆ P ∪ N) :=
    qtySum (P := C) (p := p) ij ai' aj' (fun t m => eq ▸ le.inside cr (h m))
  have ps := cut P subset_union_left
  have ns := cut N subset_union_right
  have dis : Disjoint P N := disjoint_left.mpr
    fun _ m b => cr.tree.1 _ _ (out _ m) (inc _ b)
  have len := card_add_card_compl (P ∪ N)
  have sz : (P ∪ N)ᶜ.card = 3 := by simp [eq,ij.symm,aj'.symm,ai'.symm]
  rw [Fintype.card_fin,card_union_of_disjoint dis,sz] at len
  obtain ⟨x,u,y,v,z,w,zy',yx,B,C,E,I,J,K,b1,b2,b3,b4,b5,b6,k1,k2,k3,k4,k5,k6,whole⟩ :=
    ready (qty P p i) (qty P p a) (qty P p j) (qty N p i) (qty N p a) (qty N p j)
      (by rw [ps,ns,show 2*(P.card+N.card)+3 = 2*k-3 by omega]; exact cr.big)
  have ne : x ≠ z := by rintro rfl; exact cr.ori _ _ yx zy'
  have a2 : Touch T a j := .inr edge
  have e' : arcOk A T j a z y := ⟨fun _ => zy',fun t => (cr.tree.1 _ _ edge t).elim⟩
  have e : arcOk A T i a x y := ⟨fun q => (cr.tree.1 _ _ a1 q).elim,fun _ => yx⟩
  have ai := adjOf cr.tree a1
  have xy := (cr.ori.ne yx).symm
  have aj : (fromRel T.Adj).Adj a j := a2.elim (adjOf cr.tree) (fun t => (adjOf cr.tree t).symm)
  have zy : z ≠ y := a2.elim (fun t => (cr.ori.ne (e'.2 t)).symm) (fun t => cr.ori.ne (e'.1 t))
  let f := fun t => if t = i then x else if t = j then z else y
  have fi : f i = x := by simp [f]
  have fj : f j = z := by simp [f,ij.symm]
  have fa : f a = y := by simp [f,ai.ne,aj.ne]
  have base : Fits A T {a} S f := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,fa] using v
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun h => (Asym.ne cr.tree.1 h rfl).elim
  have l := seedOne T a
  have t : Fits A T {i,a} S f := by
    refine seedParent cr.tree l (mem_singleton_self _) (by simp [ai.ne.symm]) ai base ?_ ?_ ?_
    · rwa [fi,fa]
    · rwa [fi]
    simp [fi,fa,xy]
  have fit : Fits A T (P ∪ N)ᶜ S f := by
    rw [eq]
    refine seedParent cr.tree (seedInsert l (mem_singleton_self _) ai)
      (mem_insert_of_mem (mem_singleton_self _)) (by simp [ij.symm,aj.ne.symm]) aj t ?_ ?_ ?_
    · rwa [fj,fa]
    · rwa [fj]
    simp [fj,fi,fa,zy,ne.symm]



  obtain ⟨D,s,_,bad⟩ := dropCut cr (le.cover cr) fit
  let U := pool (pins A T (P ∪ N)ᶜ f) (S \ (P ∪ N)ᶜ.image f) D
  change U.card < D.card at bad
  have block (G : Finset (Fin k)) (R : V → V → Prop) (req : Requests R A T G p)
      (b : Fin k) (r : V) (fr : f b = r) (Z : Finset V)
      (sub : Z ⊆ S.filter (R r) \ {z,x,y}) (num : Z.card = qty G p b) :
      (Z \ U).card + qty (D ∩ G) p b ≤ Z.card := by
    by_cases hh : ∃ t ∈ D ∩ G, p t = b
    · obtain ⟨t,mt,pt⟩ := hh
      obtain ⟨dt,gt⟩ := mem_inter.mp mt
      have l : Z ⊆ U := by
        intro α m
        obtain ⟨c1,c2⟩ := mem_sdiff.mp (sub m)
        obtain ⟨sm,g⟩ := mem_filter.mp c1
        have nn : α ∉ (P ∪ N)ᶜ.image f := by
          rwa [eq,image_insert,image_insert,image_singleton,fi,fj,fa]
        have d := (req t gt (f (p t)) α).mp (by rwa [pt,fr])
        refine enterPool (mem_sdiff.mpr ⟨sm,nn⟩) ⟨t,dt,?_⟩
        intro a h
        exact ⟨iff_of_false (fun q => mem_compl.mp h (q ▸ s dt))
          (fun q => nn (mem_image.mpr ⟨_,h,q.symm⟩)),
          fun q => ((le _ (s dt)).links (f := f) d a (.inl q)).1 q,
          fun q => ((le _ (s dt)).links (f := f) d a (.inr q)).2 q⟩

      have lt : qty (D ∩ G) p b ≤ Z.card := (card_le_card (filter_subset_filter _ inter_subset_right)).trans num.ge
      rw [sdiff_eq_empty_iff_subset.mpr l,card_empty,zero_add]
      exact lt
    have z0 : qty (D ∩ G) p b = 0 := by
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t m =>
        hh ⟨t,(mem_filter.mp m).1,(mem_filter.mp m).2⟩)
    rw [z0,add_zero]
    exact card_le_card sdiff_subset
  have q1 := block P A (requestsOut cr out) i x fi B b1 k1
  have q2 := block P A (requestsOut cr out) a y fa C b2 k2
  have q3 := block P A (requestsOut cr out) j z fj E b3 k3
  have q4 := block N (flip A) (requestsIn cr inc) i x fi I b4 k4
  have q5 := block N (flip A) (requestsIn cr inc) a y fa J b5 k5
  have q6 := block N (flip A) (requestsIn cr inc) j z fj K b6 k6
  have ps' := cut (D ∩ P) (inter_subset_right.trans subset_union_left)
  have ns' := cut (D ∩ N) (inter_subset_right.trans subset_union_right)
  have dx : D = D ∩ P ∪ D ∩ N := by rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  have dl : D.card ≤ (D ∩ P).card + (D ∩ N).card :=
    (congrArg card dx).le.trans (card_union_le _ _)
  have lo := card_le_card_sdiff_add_card (s := B ∪ C ∪ E ∪ I ∪ J ∪ K) (t := U)
  simp only [union_sdiff_distrib] at lo
  have h1 := card_union_le ((B \ U)) (C \ U)
  have h2 := card_union_le ((B \ U) ∪ (C \ U)) (E \ U)
  have h3 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U)) (I \ U)
  have h4 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (I \ U)) (J \ U)
  have h5 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (I \ U) ∪ (J \ U)) (K \ U)
  omega
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrEighteen BurrFifteen BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}


theorem uniformRestriction (cr : Critical A T S) : ¬SpineThree T := by
  apply spineCut cr
  exact ChainStar.uniformSpine cr.ori
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrEighteen BurrFifteen BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}


def SourceThree (T : Digraph (Fin k)) : Prop :=
  ∃ (P N : Finset (Fin k)) (p : Fin k → Fin k) (i j a : Fin k),
    LeafSet T (P ∪ N) p ∧ (∀ t ∈ P, T.Adj (p t) t) ∧ (∀ t ∈ N, T.Adj t (p t)) ∧
    (P ∪ N)ᶜ = {j,i,a} ∧ T.Adj a i ∧ T.Adj a j ∧ i ≠ j ∧
    (0 < qty P p i + qty P p j ∨ (qty P p a < qty N p a ∧ 0 < qty N p i ∧ 0 < qty N p j) ∨ qty P p i + qty P p a + qty P p j = 0)

def SourceWitness (A : V → V → Prop) (S : Finset V) :=
  ∀ p q r a b c : ℕ, (0 < p+r ∨ (q < b ∧ 0 < a ∧ 0 < c) ∨ p+q+r = 0) → ¬ChainStar.Paint A S (2*(p+q+r+(a+b+c))+3) →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ z ∧ A y x ∧ A y z ∧
    ∃ P Q R I J K : Finset V, P ⊆ S.filter (A x) \ {z,x,y} ∧
      Q ⊆ S.filter (A y) \ {z,x,y} ∧ R ⊆ S.filter (A z) \ {z,x,y} ∧
      I ⊆ S.filter (flip A x) \ {z,x,y} ∧ J ⊆ S.filter (flip A y) \ {z,x,y} ∧
      K ⊆ S.filter (flip A z) \ {z,x,y} ∧ P.card = p ∧ Q.card = q ∧ R.card = r ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c)

theorem forkCut (cr : Critical A T S) (ready : SourceWitness A S) : ¬SourceThree T := by
  rintro ⟨P,N,p,i,j,a,le,out,inc,eq,a1,edge,ij,active⟩
  have ai' := (adjOf cr.tree a1).ne
  have aj' := (adjOf cr.tree edge).ne
  have cut (C : Finset (Fin k)) (h : C ⊆ P ∪ N) :=
    qtySum (P := C) (p := p) ij ai' aj' (fun t m => eq ▸ le.inside cr (h m))
  have ps := cut P subset_union_left
  have ns := cut N subset_union_right
  have dis : Disjoint P N := disjoint_left.mpr
    fun _ m b => cr.tree.1 _ _ (out _ m) (inc _ b)
  have len := card_add_card_compl (P ∪ N)
  have sz : (P ∪ N)ᶜ.card = 3 := by simp [eq,ij.symm,aj'.symm,ai'.symm]
  rw [Fintype.card_fin,card_union_of_disjoint dis,sz] at len
  obtain ⟨x,u,y,v,z,w,ne,yx,yz,B,C,E,I,J,K,b1,b2,b3,b4,b5,b6,k1,k2,k3,k4,k5,k6,whole⟩ :=
    ready (qty P p i) (qty P p a) (qty P p j) (qty N p i) (qty N p a) (qty N p j) active
      (by rw [ps,ns,show 2*(P.card+N.card)+3 = 2*k-3 by omega]; exact cr.big)
  have a2 : Touch T a j := .inl edge
  have e' : arcOk A T j a z y := ⟨fun t => (cr.tree.1 _ _ edge t).elim,fun _ => yz⟩
  have e : arcOk A T i a x y := ⟨fun q => (cr.tree.1 _ _ a1 q).elim,fun _ => yx⟩
  have ai := adjOf cr.tree a1
  have xy := (cr.ori.ne yx).symm
  have aj : (fromRel T.Adj).Adj a j := a2.elim (adjOf cr.tree) (fun t => (adjOf cr.tree t).symm)
  have zy : z ≠ y := a2.elim (fun t => (cr.ori.ne (e'.2 t)).symm) (fun t => cr.ori.ne (e'.1 t))
  let f := fun t => if t = i then x else if t = j then z else y
  have fi : f i = x := by simp [f]
  have fj : f j = z := by simp [f,ij.symm]
  have fa : f a = y := by simp [f,ai.ne,aj.ne]
  have base : Fits A T {a} S f := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,fa] using v
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun h => (Asym.ne cr.tree.1 h rfl).elim
  have l := seedOne T a
  have t : Fits A T {i,a} S f := by
    refine seedParent cr.tree l (mem_singleton_self _) (by simp [ai.ne.symm]) ai base ?_ ?_ ?_
    · rwa [fi,fa]
    · rwa [fi]
    simp [fi,fa,xy]
  have fit : Fits A T (P ∪ N)ᶜ S f := by
    rw [eq]
    refine seedParent cr.tree (seedInsert l (mem_singleton_self _) ai)
      (mem_insert_of_mem (mem_singleton_self _)) (by simp [ij.symm,aj.ne.symm]) aj t ?_ ?_ ?_
    · rwa [fj,fa]
    · rwa [fj]
    simp [fj,fi,fa,zy,ne.symm]



  obtain ⟨D,s,_,bad⟩ := dropCut cr (le.cover cr) fit
  let U := pool (pins A T (P ∪ N)ᶜ f) (S \ (P ∪ N)ᶜ.image f) D
  change U.card < D.card at bad
  have block (G : Finset (Fin k)) (R : V → V → Prop) (req : Requests R A T G p)
      (b : Fin k) (r : V) (fr : f b = r) (Z : Finset V)
      (sub : Z ⊆ S.filter (R r) \ {z,x,y}) (num : Z.card = qty G p b) :
      (Z \ U).card + qty (D ∩ G) p b ≤ Z.card := by
    by_cases hh : ∃ t ∈ D ∩ G, p t = b
    · obtain ⟨t,mt,pt⟩ := hh
      obtain ⟨dt,gt⟩ := mem_inter.mp mt
      have l : Z ⊆ U := by
        intro α m
        obtain ⟨c1,c2⟩ := mem_sdiff.mp (sub m)
        obtain ⟨sm,g⟩ := mem_filter.mp c1
        have nn : α ∉ (P ∪ N)ᶜ.image f := by
          rwa [eq,image_insert,image_insert,image_singleton,fi,fj,fa]
        have d := (req t gt (f (p t)) α).mp (by rwa [pt,fr])
        refine enterPool (mem_sdiff.mpr ⟨sm,nn⟩) ⟨t,dt,?_⟩
        intro a h
        exact ⟨iff_of_false (fun q => mem_compl.mp h (q ▸ s dt))
          (fun q => nn (mem_image.mpr ⟨_,h,q.symm⟩)),
          fun q => ((le _ (s dt)).links (f := f) d a (.inl q)).1 q,
          fun q => ((le _ (s dt)).links (f := f) d a (.inr q)).2 q⟩

      have lt : qty (D ∩ G) p b ≤ Z.card := (card_le_card (filter_subset_filter _ inter_subset_right)).trans num.ge
      rw [sdiff_eq_empty_iff_subset.mpr l,card_empty,zero_add]
      exact lt
    have z0 : qty (D ∩ G) p b = 0 := by
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t m =>
        hh ⟨t,(mem_filter.mp m).1,(mem_filter.mp m).2⟩)
    rw [z0,add_zero]
    exact card_le_card sdiff_subset
  have q1 := block P A (requestsOut cr out) i x fi B b1 k1
  have q2 := block P A (requestsOut cr out) a y fa C b2 k2
  have q3 := block P A (requestsOut cr out) j z fj E b3 k3
  have q4 := block N (flip A) (requestsIn cr inc) i x fi I b4 k4
  have q5 := block N (flip A) (requestsIn cr inc) a y fa J b5 k5
  have q6 := block N (flip A) (requestsIn cr inc) j z fj K b6 k6
  have ps' := cut (D ∩ P) (inter_subset_right.trans subset_union_left)
  have ns' := cut (D ∩ N) (inter_subset_right.trans subset_union_right)
  have dx : D = D ∩ P ∪ D ∩ N := by rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  have dl : D.card ≤ (D ∩ P).card + (D ∩ N).card :=
    (congrArg card dx).le.trans (card_union_le _ _)
  have lo := card_le_card_sdiff_add_card (s := B ∪ C ∪ E ∪ I ∪ J ∪ K) (t := U)
  simp only [union_sdiff_distrib] at lo
  have h1 := card_union_le ((B \ U)) (C \ U)
  have h2 := card_union_le ((B \ U) ∪ (C \ U)) (E \ U)
  have h3 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U)) (I \ U)
  have h4 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (I \ U)) (J \ U)
  have h5 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (I \ U) ∪ (J \ U)) (K \ U)
  omega
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrEighteen BurrFifteen BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}


theorem sourceRestriction (cr : Critical A T S) : ¬SourceThree T := by
  apply forkCut cr
  intro p q r a b c active high
  by_cases h : 0 < p+r
  · exact ChainStar.sourceSpine cr.ori p q r a b c h high
  have l : p = 0 := by omega
  have u : r = 0 := by omega
  subst p r
  rcases active with t|⟨g,ha,hc⟩|e
  · omega
  · exact ChainStar.centerDominant cr.ori ha hc g high
  have z : q = 0 := by omega
  subst q
  exact ChainStar.sourceEmpty cr.ori a b c high
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrEighteen BurrFifteen BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}

theorem tipLeaf (cr : Critical A T S)
    (le : LeafSet T (P ∪ N) p) (none : qty P p j = 0)
    (eq : (P ∪ N)ᶜ = {j,i,a}) (a1 : T.Adj a i) (edge : T.Adj a j) (ij : i ≠ j) :
    0 < qty N p j := by
  unfold qty
  rw [card_pos]
  simp only [Finset.Nonempty,mem_filter]
  by_contra! no
  obtain ⟨D,m,h,_,_,cut⟩ := Erdos548.tree_edge_partition _ cr.tree.2 a j (adjOf cr.tree edge)
  have ai := adjOf cr.tree a1
  have inside : i ∈ D := by
    by_contra u
    exact ij (cut a m i u ai).2
  have only (t) (e : (fromRel T.Adj).Adj j t) : t = a := by
    by_cases l : t ∈ P ∪ N
    · have g := (le _ l).2 _ ((fromRel_adj _ _ _).mp e.symm).2
      rcases mem_union.mp l with b|b
      · exact ((card_pos.mpr (show (P.filter fun t => p t = j).Nonempty from ⟨t,mem_filter.mpr ⟨b,g.symm⟩⟩)).ne' none).elim
      exact (no _ b g.symm).elim
    have u := mem_compl.mpr l
    rw [eq] at u
    rcases mem_insert.mp u with b|b
    · exact (e.ne b.symm).elim
    rcases mem_insert.mp b with b|b
    · exact (cut t (b.symm ▸ inside) j h e.symm).1
    exact mem_singleton.mp b
  have mid {b c d} (u : (fromRel T.Adj).Adj b c) (w : (fromRel T.Adj).Adj c d)
      (ne : b ≠ d) : c ∈ ({i,a} : Finset (Fin k)) := by
    have t : c ∈ (P ∪ N)ᶜ := by
      apply mem_compl.mpr
      intro mc
      exact ne (((le c mc).2 b ((fromRel_adj _ _ _).mp u.symm).2).trans
        ((le c mc).2 d ((fromRel_adj _ _ _).mp w).2).symm)
    rw [eq] at t
    rcases mem_insert.mp t with rfl|s
    · exact (ne ((only _ u.symm).trans (only _ w).symm)).elim
    exact s
  obtain ⟨b,c,d,e,f,bc,cd,de,ef,bd,ce,df⟩ := BurrFC.spine cr.long
  have s := mid bc cd bd
  have t := mid cd de ce
  have u := mid de ef df
  have v := cd.ne
  have w := de.ne
  simp only [mem_insert,mem_singleton] at s t u
  rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> rcases u with rfl|rfl <;> contradiction


theorem sourceResidue (cr : Critical A T S)
    (le : LeafSet T (P ∪ N) p) (out : ∀ t ∈ P, T.Adj (p t) t)
    (inc : ∀ t ∈ N, T.Adj t (p t)) (eq : (P ∪ N)ᶜ = {j,i,a})
    (ai : T.Adj a i) (aj : T.Adj a j) (ij : i ≠ j) :
    qty P p i = 0 ∧ qty P p j = 0 ∧ 0 < qty N p i ∧ 0 < qty N p j ∧
    0 < qty N p a ∧ qty N p a ≤ qty P p a := by
  have r := sourceRestriction cr
  have ban : ¬ (0 < qty P p i + qty P p j ∨
      (qty P p a < qty N p a ∧ 0 < qty N p i ∧ 0 < qty N p j) ∨
      qty P p i + qty P p a + qty P p j = 0) :=
    fun h => r ⟨P,N,p,i,j,a,le,out,inc,eq,ai,aj,ij,h⟩
  have pi : qty P p i = 0 := by omega
  have pj : qty P p j = 0 := by omega
  have nj := tipLeaf cr le pj eq ai aj ij
  have ni := tipLeaf cr le pi (eq.trans (insert_comm _ _ _)) aj ai ij.symm
  refine ⟨pi,pj,ni,nj,?_,by omega⟩
  obtain ⟨D,m,h,_,_,cut⟩ := Erdos548.tree_edge_partition _ cr.tree.2 a j (adjOf cr.tree aj)
  have inside : i ∈ D := by
    by_contra u
    exact ij (cut a m i u (adjOf cr.tree ai)).2
  have miss : ¬ (fromRel T.Adj).Adj i j :=
    fun e => (adjOf cr.tree ai).ne.symm (cut i inside j h e).1
  have arrow {u v} (e : T.Adj u v) (l : u ∉ P ∪ N) (b : v ∉ P ∪ N) :
      u = a ∧ v ≠ a := by
    have f := mem_compl.mpr l
    have g := mem_compl.mpr b
    rw [eq] at f g
    simp only [mem_insert,mem_singleton] at f g
    have ne := (adjOf cr.tree e).ne
    rcases f with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;>
      first | exact ⟨rfl,ne.symm⟩ | exact (ne rfl).elim |
        exact (miss (adjOf cr.tree e)).elim | exact (miss (adjOf cr.tree e).symm).elim |
        exact (cr.tree.1 _ _ ai e).elim | exact (cr.tree.1 _ _ aj e).elim
  obtain ⟨u,v,w,e,g⟩ := cr.mixed
  have nv : v ∉ P ∪ N := by
    intro b
    have fv := (le _ b).2 u (.inr e)
    have gv := (le _ b).2 w (.inl g)
    exact cr.tree.1 _ _ e ((fv.trans gv.symm).symm ▸ g)
  have center : v = a := by
    by_cases b : w ∈ P ∪ N
    · have d := (le _ b).2 v (.inr g)
      rcases mem_union.mp b with wp|wn
      · have f := mem_compl.mpr nv
        rw [eq] at f
        simp only [mem_insert,mem_singleton] at f
        rcases f with h|h|h
        · exact ((card_pos.mpr (show (P.filter fun t => p t = j).Nonempty from
            ⟨w,mem_filter.mpr ⟨wp,d.symm.trans h⟩⟩)).ne' pj).elim
        · exact ((card_pos.mpr (show (P.filter fun t => p t = i).Nonempty from
            ⟨w,mem_filter.mpr ⟨wp,d.symm.trans h⟩⟩)).ne' pi).elim
        exact h
      exact (cr.tree.1 _ _ g (d.symm ▸ inc w wn)).elim
    exact (arrow g nv b).1
  by_cases b : u ∈ P ∪ N
  · have d := (le _ b).2 v (.inl e)
    rcases mem_union.mp b with up|un
    · exact (cr.tree.1 _ _ e (d.symm ▸ out u up)).elim
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨un,d.symm.trans center⟩⟩
  exact ((arrow e b nv).2 center).elim
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrEighteen BurrFifteen BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}


def FullFork (A : V → V → Prop) (S : Finset V) :=
  ∀ p q r a b c : ℕ, (0 < p+r ∨ (0 < b ∧ 0 < a ∧ 0 < c) ∨ p+q+r = 0) → ¬ChainStar.Paint A S (2*(p+q+r+(a+b+c))+3) →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ z ∧ A y x ∧ A y z ∧
    ∃ P Q R I J K : Finset V, P ⊆ S.filter (A x) \ {z,x,y} ∧
      Q ⊆ S.filter (A y) \ {z,x,y} ∧ R ⊆ S.filter (A z) \ {z,x,y} ∧
      I ⊆ S.filter (flip A x) \ {z,x,y} ∧ J ⊆ S.filter (flip A y) \ {z,x,y} ∧
      K ⊆ S.filter (flip A z) \ {z,x,y} ∧ P.card = p ∧ Q.card = q ∧ R.card = r ∧
      I.card = a ∧ J.card = b ∧ K.card = c ∧ (P ∪ Q ∪ R ∪ I ∪ J ∪ K).card = p+q+r+(a+b+c)

theorem fullForkCut (cr : Critical A T S) (ready : FullFork A S) (le : LeafSet T (P ∪ N) p) (out : ∀ t ∈ P, T.Adj (p t) t)
    (inc : ∀ t ∈ N, T.Adj t (p t)) (eq : (P ∪ N)ᶜ = {j,i,a})
    (a1 : T.Adj a i) (edge : T.Adj a j) (ij : i ≠ j) : False := by
  obtain ⟨_,_,ni,nj,na,_⟩ := sourceResidue cr le out inc eq a1 edge ij
  have active : 0 < qty P p i + qty P p j ∨ (0 < qty N p a ∧ 0 < qty N p i ∧ 0 < qty N p j) ∨ qty P p i + qty P p a + qty P p j = 0 := .inr (.inl ⟨na,ni,nj⟩)
  have ai' := (adjOf cr.tree a1).ne
  have aj' := (adjOf cr.tree edge).ne
  have cut (C : Finset (Fin k)) (h : C ⊆ P ∪ N) :=
    qtySum (P := C) (p := p) ij ai' aj' (fun t m => eq ▸ le.inside cr (h m))
  have ps := cut P subset_union_left
  have ns := cut N subset_union_right
  have dis : Disjoint P N := disjoint_left.mpr
    fun _ m b => cr.tree.1 _ _ (out _ m) (inc _ b)
  have len := card_add_card_compl (P ∪ N)
  have sz : (P ∪ N)ᶜ.card = 3 := by simp [eq,ij.symm,aj'.symm,ai'.symm]
  rw [Fintype.card_fin,card_union_of_disjoint dis,sz] at len
  obtain ⟨x,u,y,v,z,w,ne,yx,yz,B,C,E,I,J,K,b1,b2,b3,b4,b5,b6,k1,k2,k3,k4,k5,k6,whole⟩ :=
    ready (qty P p i) (qty P p a) (qty P p j) (qty N p i) (qty N p a) (qty N p j) active
      (by rw [ps,ns,show 2*(P.card+N.card)+3 = 2*k-3 by omega]; exact cr.big)
  have a2 : Touch T a j := .inl edge
  have e' : arcOk A T j a z y := ⟨fun t => (cr.tree.1 _ _ edge t).elim,fun _ => yz⟩
  have e : arcOk A T i a x y := ⟨fun q => (cr.tree.1 _ _ a1 q).elim,fun _ => yx⟩
  have ai := adjOf cr.tree a1
  have xy := (cr.ori.ne yx).symm
  have aj : (fromRel T.Adj).Adj a j := a2.elim (adjOf cr.tree) (fun t => (adjOf cr.tree t).symm)
  have zy : z ≠ y := a2.elim (fun t => (cr.ori.ne (e'.2 t)).symm) (fun t => cr.ori.ne (e'.1 t))
  let f := fun t => if t = i then x else if t = j then z else y
  have fi : f i = x := by simp [f]
  have fj : f j = z := by simp [f,ij.symm]
  have fa : f a = y := by simp [f,ai.ne,aj.ne]
  have base : Fits A T {a} S f := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,fa] using v
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun h => (Asym.ne cr.tree.1 h rfl).elim
  have l := seedOne T a
  have t : Fits A T {i,a} S f := by
    refine seedParent cr.tree l (mem_singleton_self _) (by simp [ai.ne.symm]) ai base ?_ ?_ ?_
    · rwa [fi,fa]
    · rwa [fi]
    simp [fi,fa,xy]
  have fit : Fits A T (P ∪ N)ᶜ S f := by
    rw [eq]
    refine seedParent cr.tree (seedInsert l (mem_singleton_self _) ai)
      (mem_insert_of_mem (mem_singleton_self _)) (by simp [ij.symm,aj.ne.symm]) aj t ?_ ?_ ?_
    · rwa [fj,fa]
    · rwa [fj]
    simp [fj,fi,fa,zy,ne.symm]



  obtain ⟨D,s,_,bad⟩ := dropCut cr (le.cover cr) fit
  let U := pool (pins A T (P ∪ N)ᶜ f) (S \ (P ∪ N)ᶜ.image f) D
  change U.card < D.card at bad
  have block (G : Finset (Fin k)) (R : V → V → Prop) (req : Requests R A T G p)
      (b : Fin k) (r : V) (fr : f b = r) (Z : Finset V)
      (sub : Z ⊆ S.filter (R r) \ {z,x,y}) (num : Z.card = qty G p b) :
      (Z \ U).card + qty (D ∩ G) p b ≤ Z.card := by
    by_cases hh : ∃ t ∈ D ∩ G, p t = b
    · obtain ⟨t,mt,pt⟩ := hh
      obtain ⟨dt,gt⟩ := mem_inter.mp mt
      have l : Z ⊆ U := by
        intro α m
        obtain ⟨c1,c2⟩ := mem_sdiff.mp (sub m)
        obtain ⟨sm,g⟩ := mem_filter.mp c1
        have nn : α ∉ (P ∪ N)ᶜ.image f := by
          rwa [eq,image_insert,image_insert,image_singleton,fi,fj,fa]
        have d := (req t gt (f (p t)) α).mp (by rwa [pt,fr])
        refine enterPool (mem_sdiff.mpr ⟨sm,nn⟩) ⟨t,dt,?_⟩
        intro a h
        exact ⟨iff_of_false (fun q => mem_compl.mp h (q ▸ s dt))
          (fun q => nn (mem_image.mpr ⟨_,h,q.symm⟩)),
          fun q => ((le _ (s dt)).links (f := f) d a (.inl q)).1 q,
          fun q => ((le _ (s dt)).links (f := f) d a (.inr q)).2 q⟩

      have lt : qty (D ∩ G) p b ≤ Z.card := (card_le_card (filter_subset_filter _ inter_subset_right)).trans num.ge
      rw [sdiff_eq_empty_iff_subset.mpr l,card_empty,zero_add]
      exact lt
    have z0 : qty (D ∩ G) p b = 0 := by
      exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun t m =>
        hh ⟨t,(mem_filter.mp m).1,(mem_filter.mp m).2⟩)
    rw [z0,add_zero]
    exact card_le_card sdiff_subset
  have q1 := block P A (requestsOut cr out) i x fi B b1 k1
  have q2 := block P A (requestsOut cr out) a y fa C b2 k2
  have q3 := block P A (requestsOut cr out) j z fj E b3 k3
  have q4 := block N (flip A) (requestsIn cr inc) i x fi I b4 k4
  have q5 := block N (flip A) (requestsIn cr inc) a y fa J b5 k5
  have q6 := block N (flip A) (requestsIn cr inc) j z fj K b6 k6
  have ps' := cut (D ∩ P) (inter_subset_right.trans subset_union_left)
  have ns' := cut (D ∩ N) (inter_subset_right.trans subset_union_right)
  have dx : D = D ∩ P ∪ D ∩ N := by rw [← inter_union_distrib_left,inter_eq_left.mpr s]
  have dl : D.card ≤ (D ∩ P).card + (D ∩ N).card :=
    (congrArg card dx).le.trans (card_union_le _ _)
  have lo := card_le_card_sdiff_add_card (s := B ∪ C ∪ E ∪ I ∪ J ∪ K) (t := U)
  simp only [union_sdiff_distrib] at lo
  have h1 := card_union_le ((B \ U)) (C \ U)
  have h2 := card_union_le ((B \ U) ∪ (C \ U)) (E \ U)
  have h3 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U)) (I \ U)
  have h4 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (I \ U)) (J \ U)
  have h5 := card_union_le ((B \ U) ∪ (C \ U) ∪ (E \ U) ∪ (I \ U) ∪ (J \ U)) (K \ U)
  omega

noncomputable def innerSet (T : Digraph (Fin k)) :=
  univ.filter fun t => ¬ ∃ v, SingleParent T t v

theorem innerLower (cr : Critical A T S) (h : FullFork A S)
    (hr : FullFork (flip A) S) : 4 ≤ (innerSet T).card := by
  obtain ⟨b,j,a,i,e,bj,ja,ai,ie,ba,ji,ae⟩ := BurrFC.spine cr.long
  have center {u v w} (uv : (fromRel T.Adj).Adj u v)
      (vw : (fromRel T.Adj).Adj v w) (d : u ≠ w) : v ∈ innerSet T := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨t,s⟩
    exact d ((s.2 _ ((fromRel_adj _ _ _).mp uv.symm).2).trans
      (s.2 _ ((fromRel_adj _ _ _).mp vw).2).symm)
  have l : ({j,i,a} : Finset (Fin k)) ⊆ innerSet T :=
    insert_subset (center bj ja ba) (insert_subset (center ai ie ae)
      (singleton_subset_iff.mpr (center ja ai ji)))
  by_contra! small
  have sz : ({j,i,a} : Finset (Fin k)).card = 3 := by simp [ji,ja.ne,ai.ne.symm]
  have eq0 := eq_of_subset_of_card_le l (by omega)
  have get (t : Fin k) : ∃ z, t ∉ innerSet T → SingleParent T t z := by
    by_cases m : t ∈ innerSet T
    · exact ⟨t,fun n => (n m).elim⟩
    have d : ∃ v, SingleParent T t v := by
      by_contra q
      exact m (mem_filter.mpr ⟨mem_univ _,q⟩)
    exact ⟨d.choose,fun _ => d.choose_spec⟩
  choose p g using get
  let O := (innerSet T)ᶜ
  let P := O.filter fun t => T.Adj (p t) t
  let N := O \ P
  have eq1 : P ∪ N = O := union_sdiff_of_subset (filter_subset _ _)
  have eq : (P ∪ N)ᶜ = {j,i,a} := by rw [eq1,eq0]; exact compl_compl _
  have le : LeafSet T (P ∪ N) p := by
    rw [eq1]
    exact fun t m => g t (mem_compl.mp m)
  have out (t) (m : t ∈ P) : T.Adj (p t) t := (mem_filter.mp m).2
  have inc (t) (m : t ∈ N) : T.Adj t (p t) := by
    obtain ⟨u,v⟩ := mem_sdiff.mp m
    exact ((g t (mem_compl.mp u)).1).resolve_right fun z => v (mem_filter.mpr ⟨u,z⟩)
  rcases ((fromRel_adj _ _ _).mp ja).2 with t|t <;>
    rcases ((fromRel_adj _ _ _).mp ai).2 with u|u
  · exact uniformRestriction cr ⟨P,N,p,i,j,a,le,out,inc,eq,u,t,ji.symm⟩
  · have leaf : LeafSet (rev T) (N ∪ P) p := by
      rw [union_comm]
      intro v m
      have b := le v m
      exact ⟨Or.symm b.1,fun w e => b.2 w (Or.symm e)⟩
    exact fullForkCut (reverseCritical cr) hr leaf inc out (by rw [union_comm]; exact eq)
      u t ji.symm
  · exact fullForkCut cr h le out inc eq u t ji.symm
  exact uniformRestriction cr ⟨P,N,p,j,i,a,le,out,inc,eq.trans (insert_comm _ _ _),t,u,ji⟩
end BurrRenew
namespace BurrRenew
open Finset SimpleGraph BurrMixed
open BurrEighteen BurrFifteen BurrThirteen BurrFourteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
open OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R3
variable {V : Type} {k : ℕ} {A R : V → V → Prop} {T : Digraph (Fin k)}
  {S U W L B H X Y : Finset V} {x y z w : V} {v i j a t : Fin k}
  {I J O K D P N F : Finset (Fin k)} {f g : Fin k → V}
  {p : Fin k → Fin k} {b n d h m r l q : ℕ}


theorem fullReady (o : ChainStar.Asym A) : FullFork A S := by
  intro p q r a b c active high
  by_cases h : 0 < p+r
  · exact ChainStar.sourceSpine o p q r a b c h high
  have l : p = 0 := by omega
  have u : r = 0 := by omega
  subst p r
  by_cases d : 0 < q
  · have hb : 0 < b := by omega
    have ha : 0 < a := by omega
    have hc : 0 < c := by omega
    exact ChainStar.extraSpine o q a b c d ha hb hc high
  have z : q = 0 := by omega
  subst q
  exact ChainStar.sourceEmpty o a b c high

theorem fourInternal (cr : Critical A T S) : 4 ≤ (innerSet T).card :=
  innerLower cr (fullReady cr.ori) (fullReady (reverseCritical cr).ori)
end BurrRenew
end

section
namespace BurrSix
open Finset SimpleGraph BurrMixed BurrRenew BurrTri BurrFifteen BurrEighteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {k : ℕ} {T : Digraph (Fin k)}
  {S : Finset V} {J : Finset (Fin k)} {a b c d e f : Fin k}

theorem pStar [Fintype V] (D : Digraph V) (h : (9 : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ r s u v w t : V, [r,s,u,v,w,t].Nodup ∧ D.Adj r s ∧ D.Adj s u ∧ D.Adj v u ∧
      D.Adj v w ∧ D.Adj t w := by
  obtain ⟨R,o,eq,sub⟩ := orient D
  have big : ¬ChainStar.Paint R univ 8 := by
    intro col
    rw [← eq] at h
    exact (ENat.natCast_lt_natCast.mpr (show 8 < 9 by decide)).not_ge
      ((show ((9 : ℕ) : ℕ∞) ≤ _ by simpa using h).trans (asColor (A:=R) (n:=8) col))
  obtain ⟨r,_,s,_,u,_,v,_,w,_,t,_,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
    rs,su,vu,vw,tw⟩ := nine (A:=R) o big
  exact ⟨r,s,u,v,w,t,by simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10.symm,h11.symm,h12.symm,
    h13.symm,h14.symm,h15.symm],sub _ _ rs,sub _ _ su,sub _ _ vu,sub _ _ vw,sub _ _ tw⟩

structure Row (T : Digraph (Fin k)) (a b c d e f : Fin k) : Prop where
  nd : [a,b,c,d,e,f].Nodup
  ab : (fromRel T.Adj).Adj a b
  bc : (fromRel T.Adj).Adj b c
  cd : (fromRel T.Adj).Adj c d
  de : (fromRel T.Adj).Adj d e
  ef : (fromRel T.Adj).Adj e f

theorem Row.back (p : Row T a b c d e f) : Row T f e d c b a :=
  ⟨by simpa using (List.nodup_reverse.mpr p.nd),p.ef.symm,p.de.symm,p.cd.symm,p.bc.symm,p.ab.symm⟩

theorem Row.dual (p : Row T a b c d e f) : Row (rev T) a b c d e f := by
  have eq : fromRel (rev T).Adj = fromRel T.Adj := by
    ext i j
    simp only [fromRel_adj,rev,flip,or_comm]
  exact ⟨p.nd,eq.symm ▸ p.ab,eq.symm ▸ p.bc,eq.symm ▸ p.cd,eq.symm ▸ p.de,eq.symm ▸ p.ef⟩

theorem single (tr : IsOrientedTree T) (con : JoinedSeed T J) (m : b ∈ J) (n : a ∉ J)
    (ab : (fromRel T.Adj).Adj a b)
    (inside : ∀ z, (fromRel T.Adj).Adj a z → z ∈ J) : SingleParent T a b := by
  obtain ⟨D,g,h,_,_,cut⟩ := Erdos548.tree_edge_partition _ tr.2 b a ab.symm
  refine ⟨((fromRel_adj _ _ _).mp ab).2,?_⟩
  intro j r
  have t : (fromRel T.Adj).Adj a j := r.elim (adjOf tr) (fun e => (adjOf tr e).symm)
  by_cases v : j ∈ D
  · exact (cut j v a h t.symm).1
  obtain ⟨x,_,y,w,s,o,z⟩ := con D b m j (inside _ t) g v
  exact (n ((cut x s y o z).2 ▸ w)).elim

theorem endLeaf (tr : IsOrientedTree T) (nd : [a,b,c,d,e].Nodup)
    (ab : (fromRel T.Adj).Adj a b) (bc : (fromRel T.Adj).Adj b c)
    (cd : (fromRel T.Adj).Adj c d) (de : (fromRel T.Adj).Adj d e)
    (no : ¬∃ i j l m n t, Row T i j l m n t) : SingleParent T a b := by
  have s := seedInsert (seedOne T e) (mem_singleton_self _) de.symm
  have t := seedInsert s (mem_insert_self ..) cd.symm
  have u := seedInsert t (mem_insert_self ..) bc.symm
  refine single tr u (mem_insert_self ..) (by simpa using nd.notMem) ab ?_
  intro z h
  by_contra q
  apply no
  exact ⟨z,a,b,c,d,e, List.nodup_cons.mpr ⟨by simpa [h.ne.symm] using q,nd⟩,h.symm,ab,bc,cd,de⟩

theorem rowOf (cr : Critical A T S) (small : k ≤ 6) : ∃ a b c d e f, Row T a b c d e f := by
  by_contra no
  obtain ⟨x,y,p,hp,len⟩ := cr.long
  have dif (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (ne : i ≠ j) :
      p.getVert i ≠ p.getVert j :=
    fun eq => ne (hp.getVert_injOn (show i ≤ p.length by omega)
      (show j ≤ p.length by omega) eq)
  have path : ∃ a b c d e, [a,b,c,d,e].Nodup ∧ (fromRel T.Adj).Adj a b ∧
      (fromRel T.Adj).Adj b c ∧ (fromRel T.Adj).Adj c d ∧ (fromRel T.Adj).Adj d e := by
    refine ⟨p.getVert 0,p.getVert 1,p.getVert 2,p.getVert 3,p.getVert 4,?_,
      p.adj_getVert_succ (i:=0) (by omega),p.adj_getVert_succ (i:=1) (by omega),
      p.adj_getVert_succ (i:=2) (by omega),p.adj_getVert_succ (i:=3) (by omega)⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
    repeat' first | constructor | exact dif _ _ (by decide) (by decide) (by decide)
  obtain ⟨a,b,c,d,e,nd,ab,bc,cd,de⟩ := path
  have l := endLeaf cr.tree nd ab bc cd de no
  have r := endLeaf cr.tree (a:=e) (e:=a) (by simpa using (List.nodup_reverse.mpr nd)) de.symm cd.symm bc.symm ab.symm no
  let J : Finset (Fin k) := {a,b,c,d,e}
  have cardJ : J.card = 5 := by
    have q := List.toFinset_card_of_nodup nd
    simpa [J] using q
  have con : JoinedSeed T J :=
    seedInsert (seedInsert (seedInsert (seedInsert (seedOne T e) (mem_singleton_self _) de.symm)
      (mem_insert_self ..) cd.symm) (mem_insert_self ..) bc.symm) (mem_insert_self ..) ab.symm
  have outside (z) (n : z ∉ J) : ∃ w, SingleParent T z w := by
    have only (v) (q : v ∉ J) : v = z := by
      by_contra ne
      have sz := card_le_univ (insert v (insert z J))
      rw [card_insert_of_notMem (by simp [ne,q]),card_insert_of_notMem n,cardJ,Fintype.card_fin] at sz
      omega
    obtain ⟨i,m,u,h,t,_⟩ := seedBoundary cr.tree con ⟨a,mem_insert_self ..⟩
      (fun eq => n (eq.symm ▸ mem_univ z))
    obtain rfl := only u h
    exact ⟨i,single cr.tree con m h t.symm (fun w g => by_contra fun q => g.ne (only w q).symm)⟩
  have incl : innerSet T ⊆ {b,c,d} := by
    intro i m
    have bad := (mem_filter.mp m).2
    have z : i ∈ J := by_contra fun n => bad (outside i n)
    simp only [J,mem_insert,mem_singleton] at z ⊢
    rcases z with rfl|q|q|q|rfl
    · exact (bad ⟨b,l⟩).elim
    · exact .inl q
    · exact .inr (.inl q)
    · exact .inr (.inr q)
    exact (bad ⟨d,r⟩).elim
  have t := (fourInternal cr).trans (card_le_card incl)
  simp [bc.ne,cd.ne,show b ≠ d by have := nd.of_cons.notMem; simp at this; exact this.2.1] at t
end BurrSix
end

section
namespace BurrSix
open Finset SimpleGraph BurrMixed BurrRenew BurrTri BurrFifteen BurrEighteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {k : ℕ} {T : Digraph (Fin k)}
  {S : Finset V} {a b c d e f : Fin k}

theorem Row.all (p : Row T a b c d e f) (small : k ≤ 6) :
    ({a,b,c,d,e,f} : Finset (Fin k)) = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,Fintype.card_fin]
  have q := List.toFinset_card_of_nodup p.nd
  simpa using small.trans q.ge

theorem Row.left (p : Row T a b c d e f) (small : k ≤ 6) (tr : IsOrientedTree T) :
    SingleParent T a b := by
  have s := seedInsert (seedOne T f) (mem_singleton_self _) p.ef.symm
  have t := seedInsert s (mem_insert_self ..) p.de.symm
  have u := seedInsert t (mem_insert_self ..) p.cd.symm
  have v := seedInsert u (mem_insert_self ..) p.bc.symm
  refine single tr v (mem_insert_self ..) (by simpa using p.nd.notMem) p.ab ?_
  intro z q
  have h := mem_univ z
  rw [← p.all small] at h
  exact (mem_insert.mp h).resolve_left q.ne.symm

theorem Row.alt (p : Row T a b c d e f) (small : k ≤ 6) (cr : Critical A T S) :
    Alternates T b c d e := by
  let par := fun i => if i = a then b else e
  let O : Finset (Fin k) := {a,f}
  let P := O.filter fun i => T.Adj (par i) i
  let N := O \ P
  have eq : P ∪ N = O := union_sdiff_of_subset (filter_subset _ _)
  have nd := p.nd
  simp at nd
  have le : LeafSet T (P ∪ N) par := by
    rw [eq]
    intro i m
    rcases mem_insert.mp m with rfl|h
    · simpa [par] using p.left small cr.tree
    rw [mem_singleton.mp h]
    simpa [par,Ne.symm nd.1.2.2.2.2] using p.back.left small cr.tree
  have co : (P ∪ N)ᶜ = {b,c,d,e} := by
    rw [eq]
    ext i
    have z := mem_univ i
    rw [← p.all small] at z
    simp only [O,mem_compl,mem_insert,mem_singleton] at z ⊢
    grind
  refine alternating cr le (fun _ m => (mem_filter.mp m).2) ?_ co p.bc p.cd p.de
    nd.2.1.2.1 nd.2.2.1.2.1 nd.2.1.2.2.1 (fun i _ => by unfold par; split <;> simp)
  intro i m
  exact (le i (mem_union_right _ m)).1.resolve_right fun t =>
    (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,t⟩)


theorem Row.fit (p : Row T a b c d e f) (small : k ≤ 6) (tr : IsOrientedTree T)
    {g : Fin k → V} (ndg : [g a,g b,g c,g d,g e,g f].Nodup)
    (ha : g a ∈ S)
    (hb : g b ∈ S)
    (hc : g c ∈ S)
    (hd : g d ∈ S)
    (he : g e ∈ S)
    (hf : g f ∈ S)
    (ja : arcOk A T a b (g a) (g b))
    (jb : arcOk A T b c (g b) (g c))
    (jc : arcOk A T c d (g c) (g d))
    (jd : arcOk A T d e (g d) (g e))
    (je : arcOk A T e f (g e) (g f))
    : Fits A T univ S g := by
  have nd := p.nd
  simp at nd ndg
  obtain ⟨⟨ab,ac,ad,ae,af⟩,⟨bc,bd,be,bf⟩,⟨cd,ce,cf⟩,⟨de,df⟩,ef⟩ := nd
  obtain ⟨⟨rs,ru,rv,rw,rt⟩,⟨su,sv,sw,st⟩,⟨uv,uw,ut⟩,⟨vw,vt⟩,wt⟩ := ndg

  have s0 := seedOne T f
  have t0 : Fits A T {f} S g := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo] using hf
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun h => (Asym.ne tr.1 h rfl).elim
  have t1 : Fits A T {e,f} S g := by
    refine seedParent tr s0 (by simp) (by simp [ef]) p.ef.symm t0 je he ?_
    simp [wt]
  have s1 := seedInsert s0 (by simp) p.ef.symm
  have t2 : Fits A T {d,e,f} S g := by
    refine seedParent tr s1 (by simp) (by simp [de,df]) p.de.symm t1 jd hd ?_
    simp [vw,vt]
  have s2 := seedInsert s1 (by simp) p.de.symm
  have t3 : Fits A T {c,d,e,f} S g := by
    refine seedParent tr s2 (by simp) (by simp [cd,ce,cf]) p.cd.symm t2 jc hc ?_
    simp [uv,uw,ut]
  have s3 := seedInsert s2 (by simp) p.cd.symm
  have t4 : Fits A T {b,c,d,e,f} S g := by
    refine seedParent tr s3 (by simp) (by simp [bc,bd,be,bf]) p.bc.symm t3 jb hb ?_
    simp [su,sv,sw,st]
  have s4 := seedInsert s3 (by simp) p.bc.symm
  have t5 : Fits A T {a,b,c,d,e,f} S g := by
    refine seedParent tr s4 (by simp) (by simp [ab,ac,ad,ae,af]) p.ab.symm t4 ja ha ?_
    simp [rs,ru,rv,rw,rt]
  rwa [p.all small] at t5


theorem Row.noStart (p : Row T a b c d e f) (small : k ≤ 6) (cr : Critical A T S)
    (h : T.Adj a b) (i : T.Adj b c) (j : T.Adj d c) (l : T.Adj d e) : False := by
  have high : ¬ChainStar.Paint A S 9 := fun q => cr.big
    (by have m := p.all small; have sz := List.toFinset_card_of_nodup p.nd
        have g : ({a,b,c,d,e,f} : Finset (Fin k)).card = 6 := by simpa using sz
        rw [m,card_univ,Fintype.card_fin] at g
        rw [g]; exact q)
  let sign := decide (T.Adj f e)
  obtain ⟨r,hr,s,hs,u,hu,v,hv,w,hw,t,ht,rs,ru,rv,rw',rt,su,sv,sw,st,vu,wu,wv,tu,tv,tw,
    ar,as',av,aw,at'⟩ := ten (A:=A) cr.ori sign high
  have endok : arcOk A T e f w t := by
    by_cases q : T.Adj f e
    · exact ⟨fun z => (cr.tree.1 _ _ q z).elim,fun _ => by simpa [Last,sign,q] using at'⟩
    exact ⟨fun _ => by simpa [Last,sign,q] using at',fun z => (q z).elim⟩
  have nd := p.nd
  simp at nd
  obtain ⟨⟨ab,ac,ad,ae,af⟩,⟨bc,bd,be,bf⟩,⟨cd,ce,cf⟩,⟨de,df⟩,ef⟩ := nd
  let g := fun x => if x = a then r else if x = b then s else if x = c then u else if x = d then v else if x = e then w else t
  have ga : g a = r := by simp [g]
  have gb : g b = s := by simp [g,Ne.symm ab]
  have gc : g c = u := by simp [g,Ne.symm ac,Ne.symm bc]
  have gd : g d = v := by simp [g,Ne.symm ad,Ne.symm bd,Ne.symm cd]
  have ge : g e = w := by simp [g,Ne.symm ae,Ne.symm be,Ne.symm ce,Ne.symm de]
  have gf : g f = t := by simp [g,Ne.symm af,Ne.symm bf,Ne.symm cf,Ne.symm df,Ne.symm ef]

  apply cr.fail
  refine ⟨g,p.fit small cr.tree ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp [ga,gb,gc,gd,ge,gf,rs,ru,rv,rw',rt,su,sv,sw,st,vu.symm,wu.symm,wv.symm,tu.symm,tv.symm,tw.symm]
  · rwa [ga]
  · rwa [gb]
  · rwa [gc]
  · rwa [gd]
  · rwa [ge]
  · rwa [gf]

  · rw [ga,gb]; exact ⟨fun _ => ar,fun z => (cr.tree.1 _ _ h z).elim⟩
  · rw [gb,gc]; exact ⟨fun _ => as',fun z => (cr.tree.1 _ _ i z).elim⟩
  · rw [gc,gd]; exact ⟨fun z => (cr.tree.1 _ _ j z).elim,fun _ => av⟩
  · rw [gd,ge]; exact ⟨fun _ => aw,fun z => (cr.tree.1 _ _ l z).elim⟩
  rwa [ge,gf]
end BurrSix

namespace BurrSix
open Finset SimpleGraph BurrMixed BurrRenew BurrTri BurrFifteen BurrEighteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {k : ℕ} {T : Digraph (Fin k)}
  {S : Finset V} {a b c d e f : Fin k}

theorem Row.noAlt (p : Row T a b c d e f) (small : k ≤ 6) (cr : Critical A T S)
    (i : T.Adj b c) (j : T.Adj d c) (l : T.Adj d e) : False := by
  have ba := ((fromRel_adj _ _ _).mp p.ab).2.resolve_left
    (fun h => p.noStart small cr h i j l)
  have fe := ((fromRel_adj _ _ _).mp p.ef).2.resolve_left
    (fun h => p.back.dual.noStart small (reverseCritical cr) h l j i)
  let B : Finset (Fin k) := {b,d,f}
  let R := fun x y => x ∈ B ∧ y ∉ B
  have nd := p.nd
  simp at nd
  obtain ⟨⟨ab,ac,ad,ae,af⟩,⟨bc,bd,be,bf⟩,⟨cd,ce,cf⟩,⟨de,df⟩,ef⟩ := nd
  have ua : a ∉ B := by simp [B,ab,ad,af]
  have uc : c ∉ B := by simp [B,Ne.symm bc,cd,cf]
  have ue : e ∉ B := by simp [B,Ne.symm be,Ne.symm de,ef]
  have hb : b ∈ B := by simp [B]
  have hd : d ∈ B := by simp [B]
  have hf : f ∈ B := by simp [B]
  have hit : Fits R T univ univ id := p.fit small cr.tree p.nd
    (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
    ⟨fun z => (cr.tree.1 _ _ ba z).elim,fun _ => ⟨hb,ua⟩⟩
    ⟨fun _ => ⟨hb,uc⟩,fun z => (cr.tree.1 _ _ i z).elim⟩
    ⟨fun z => (cr.tree.1 _ _ j z).elim,fun _ => ⟨hd,uc⟩⟩
    ⟨fun _ => ⟨hd,ue⟩,fun z => (cr.tree.1 _ _ l z).elim⟩
    ⟨fun z => (cr.tree.1 _ _ fe z).elim,fun _ => ⟨hf,ue⟩⟩
  obtain ⟨x,y,z,xy,yz⟩ := cr.mixed
  exact (hit.2.2 x (mem_univ _) y (mem_univ _) xy).2
    (hit.2.2 y (mem_univ _) z (mem_univ _) yz).1

theorem noSmall (cr : Critical A T S) (small : k ≤ 6) : False := by
  obtain ⟨a,b,c,d,e,f,p⟩ := rowOf cr small
  rcases p.alt small cr with ⟨i,j,l⟩|⟨i,j,l⟩
  · exact p.noAlt small cr i j l
  exact p.dual.noAlt small (reverseCritical cr) i j l

/-- The original Burr threshold restricted to orders 2 through 6. -/
theorem burrThroughSix (k : ℕ) (hk : 2 ≤ k) (small : k ≤ 6)
    (V : Type) [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T) : ContainsSubdigraph D T := by
  by_contra miss
  have fk := failed (n:=0) hk hc tree miss (.inl rfl) (fun _ _ _ _ _ _ => Nat.zero_le _)
  have bad : ∃ j, Fails 0 j := ⟨k,fk⟩
  have bound := (Nat.find_min' bad fk).trans small
  let j := Nat.find bad
  obtain ⟨two,W,inst,R,U,o,tree,span,sep,big,no⟩ := Nat.find_spec bad
  let D₁ : Digraph W := ⟨R⟩
  have notin : ¬ ContainsSubdigraph D₁ U := by
    rintro ⟨f,inj,a⟩
    exact no ⟨f,fun _ _ => mem_univ _,inj.injOn,fun x _ y _ => a x y⟩
  obtain ⟨size,mix,long⟩ := residual two D₁ (high o two big) tree notin
  let F := univ.powerset.filter fun B => ¬Paint R B (2*j-3)
  have mem : univ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),big⟩
  obtain ⟨B,ok,minim⟩ := exists_min_image F Finset.card ⟨_,mem⟩
  refine noSmall (A:=R) (T:=U) (S:=B) ⟨o,tree,size,mix,long,(mem_filter.mp ok).2,?_,
    lower_of_min o tree span sep (fun _ => Nat.find_min bad) B,?_⟩ bound
  · intro x hx
    by_contra h
    exact (card_lt_card (erase_ssubset hx)).not_ge (minim _
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩))
  rintro ⟨f,_,a⟩
  exact no ⟨f,fun _ _ => mem_univ _,a⟩
end BurrSix
end

/-!
# A conditional proof of Burr's bound through order seven

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Claude contributed
the order-five fork (lemma C), the Hall extension and a separate census.
The proof uses ThroughSix and its credits. The 128 orientation branches
below are proved by Lean, without any external enumeration certificate.

BurrSeven.Inputs lists all remaining embedding hypotheses. The path
inputs are motivated by Gallai–Roy, the two-block theorem, Mortada,
El Sahili and El Joubbeh (2021), and Mortada, El Sahili and Mohsen,
doi:10.1007/s00026-025-00789-4. The AP5 input is motivated by Karneeb
(arXiv:2611.23460) and Claude's transversal argument. No citation
or unproved assertion is installed as a Lean axiom.
-/

section

/-!
# Extensions in a maximum induced acyclic digraph

Rafael Jerônimo de Lima e Silva with Codex. The kernel argument and
the acyclic-set strengthening of the exchange lemma were proposed by Claude.
-/
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {Y S W : Finset V}
  {k : ℕ} {T : Digraph (Fin k)} {J : Finset (Fin k)} {i u : Fin k}

def CanGrow (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k)) :=
  ∀ Y : Finset V, Dry A Y → ¬ Paint A Y (J.card-1) → ∃ f, Fits A T J Y f

theorem grow (o : Asym A) (tr : IsOrientedTree T)
    (_con : JoinedSeed T J) (m : i ∈ J) (n : u ∉ J) (e : (fromRel T.Adj).Adj i u)
    (uniq : ∀ j ∈ J, (fromRel T.Adj).Adj j u → j = i) (ih : CanGrow A T J) : CanGrow A T (insert u J) := by
  intro Y d high
  rw [card_insert_of_notMem n, Nat.add_sub_cancel] at high
  have pos := card_pos.mpr (show J.Nonempty from ⟨i,m⟩)
  have h : ¬Paint A Y (J.card-1+1) := by rwa [Nat.sub_add_cancel pos]
  let R := if T.Adj i u then A else flip A
  have s : R = A ∨ R = flip A := by unfold R; split <;> simp
  obtain ⟨B,sub,dry,big,edge⟩ := peel o d s h
  obtain ⟨f,t⟩ := ih B dry big
  obtain ⟨x,hx,ns,ex⟩ := edge _ (t.1 m)
  have l : arcOk A T u i x (f i) := by
    constructor
    · intro a
      simpa [R,tr.1 _ _ a,flip] using ex
    · intro a
      simpa [R,a] using ex
  have old : Fits A T J Y f := ⟨fun _ q => sub (t.1 q), t.2⟩
  refine ⟨_,addAt tr old hx ?_ n ?_⟩
  · intro b
    obtain ⟨j,q,rfl⟩ := mem_image.mp b
    exact ns (t.1 q)
  intro j q
  constructor
  · intro r
    obtain rfl := uniq j q (adjOf tr r).symm
    exact l.1 r
  intro r
  obtain rfl := uniq j q (adjOf tr r)
  exact l.2 r

theorem dag (o : Asym A) (tr : IsOrientedTree T) (hk : 0 < k)
    (d : Dry A Y) (high : ¬ Paint A Y (k-1)) : ∃ f, Fits A T univ Y f := by
  let a : Fin k := ⟨0,hk⟩
  have h : CanGrow A T {a} := by
    intro B _ big
    have ne : B.Nonempty := by
      by_contra! e
      subst B
      exact big ChainStar.clear
    obtain ⟨x,hx⟩ := ne
    refine ⟨fun _ => x,?_,?_,?_⟩
    · exact fun _ _ => hx
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (tr.1 _ _ r r).elim
  obtain ⟨J,b,maxi⟩ := exists_max_image
    (univ.powerset.filter (fun J => J.Nonempty ∧ JoinedSeed T J ∧ CanGrow A T J)) card
    ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),singleton_nonempty _,seedOne T a,h⟩⟩
  obtain ⟨_,ne,con,z⟩ := mem_filter.mp b
  have full : J = univ := by
    by_contra q
    obtain ⟨i,m,u,n,e,uniq⟩ := seedBoundary tr con ne q
    have le := maxi (insert u J) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      insert_nonempty _ _,seedInsert con m e,grow o tr con m n e uniq z⟩)
    rw [card_insert_of_notMem n] at le
    omega
  subst J
  exact z _ d (by simpa using high)

open BurrThirteen
def MaxDAG (A : V → V → Prop) (S Y : Finset V) :=
  Y ⊆ S ∧ Dry A Y ∧ ∀ B ⊆ S, Dry A B → B.card ≤ Y.card

theorem maximum (A : V → V → Prop) (S : Finset V) : ∃ Y, MaxDAG A S Y := by
  obtain ⟨Y,g,mx⟩ := exists_max_image (S.powerset.filter (Dry A)) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      fun _ f p => (not_nonempty_empty (p.mono f)).elim⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp g
  exact ⟨Y,mem_powerset.mp a,b,fun B l d => mx B (mem_filter.mpr ⟨mem_powerset.mpr l,d⟩)⟩

theorem MaxDAG.reverse (m : MaxDAG A S Y) (o : ChainStar.Asym A) :
    MaxDAG (flip A) S Y :=
  ⟨m.1,dryFlip o m.2.1,fun B l d => m.2.2 B l
    (dryFlip (A:=flip A) (fun i j => o j i) d)⟩

theorem hallBound (m : MaxDAG A S Y) (s : W ⊆ S \ Y) (d : Dry A W) :
    W.card ≤ (Y.filter fun y => ∃ w ∈ W, A w y).card := by
  let N := Y.filter fun y => ∃ w ∈ W, A w y
  have sub : N ⊆ Y := filter_subset ..
  have g : Dry A ((Y \ N) ∪ W) := by
    intro B t ne
    by_cases e : (B ∩ W).Nonempty
    · obtain ⟨u,q,h⟩ := d _ inter_subset_right e
      refine ⟨u,(mem_inter.mp q).1,?_⟩
      intro v r a
      rcases mem_union.mp (t r) with f|f
      · obtain ⟨y,b⟩ := mem_sdiff.mp f
        exact b (mem_filter.mpr ⟨y,_,(mem_inter.mp q).2,a⟩)
      exact h v (mem_inter.mpr ⟨r,f⟩) a
    apply m.2.1 B _ ne
    intro v r
    exact (mem_sdiff.mp ((mem_union.mp (t r)).resolve_right
      (fun f => e ⟨v,mem_inter.mpr ⟨r,f⟩⟩))).1
  have dis : Disjoint (Y \ N) W := disjoint_left.mpr fun _ y w =>
    (mem_sdiff.mp (s w)).2 (mem_sdiff.mp y).1
  have le := m.2.2 _ (union_subset (sdiff_subset.trans m.1) (s.trans sdiff_subset)) g
  rw [card_union_of_disjoint dis,card_sdiff_of_subset sub] at le
  change W.card ≤ N.card
  omega

theorem hallOut (m : MaxDAG A S Y) (s : W ⊆ S \ Y) (d : Dry A W) :
    rep W Y A := by
  by_cases ne : Nonempty V
  · exact (repHall W Y A ne.some).mpr fun _ l => hallBound m (l.trans s) (d.sub l)
  exact ⟨id,Set.injOn_id _,fun x _ => (ne ⟨x⟩).elim⟩

theorem hallIn (o : ChainStar.Asym A) (m : MaxDAG A S Y) (s : W ⊆ S \ Y)
    (d : Dry A W) : rep W Y (flip A) := hallOut (m.reverse o) s (dryFlip o d)

theorem pairOut (o : ChainStar.Asym A) (m : MaxDAG A S Y) {a b : V}
    (ha : a ∈ S \ Y) (hb : b ∈ S \ Y) (ne : a ≠ b) :
    ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ A a u ∧ A b v := by
  have z : Dry A ∅ := fun _ l q => (not_nonempty_empty (q.mono l)).elim
  have one : Dry A {b} := z.add o (.inl (by simp))
  have two : Dry A {a,b} := one.add o (by simp; exact or_iff_not_imp_left.mpr (fun r => o _ _ (not_not.mp r)))
  obtain ⟨f,j,h⟩ := hallOut m (insert_subset ha (singleton_subset_iff.mpr hb)) two
  have u := h a (by simp)
  have v := h b (by simp)
  exact ⟨_,u.1,_,v.1,fun e => ne (j (show a ∈ ({a,b} : Finset V) by simp)
    (show b ∈ ({a,b} : Finset V) by simp) e),u.2,v.2⟩
end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}

structure D5 (a b c d e : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  cd : c ≠ d
  ce : c ≠ e
  de : d ≠ e

structure In5 (S : Finset V) (a b c d e : V) : Prop where
  nd : D5 a b c d e
  ma : a ∈ S
  mb : b ∈ S
  mc : c ∈ S
  md : d ∈ S
  me : e ∈ S
structure D7 (a b c d e f g : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  ae : a ≠ e
  af : a ≠ f
  ag : a ≠ g
  bc : b ≠ c
  bd : b ≠ d
  be : b ≠ e
  bf : b ≠ f
  bg : b ≠ g
  cd : c ≠ d
  ce : c ≠ e
  cf : c ≠ f
  cg : c ≠ g
  de : d ≠ e
  df : d ≠ f
  dg : d ≠ g
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g

structure In7 (S : Finset V) (a b c d e f g : V) : Prop where
  nd : D7 a b c d e f g
  ma : a ∈ S
  mb : b ∈ S
  mc : c ∈ S
  md : d ∈ S
  me : e ∈ S
  mf : f ∈ S
  mg : g ∈ S

theorem D7.all {p q r s t u v : Fin 7} (l : D7 p q r s t u v) :
    ({p,q,r,s,t,u,v} : Finset (Fin 7)) = univ := by
  apply eq_univ_of_card
  have n : [p,q,r,s,t,u,v].Nodup := by
    simp [l.ab, l.ac, l.ad, l.ae, l.af, l.ag, l.bc, l.bd, l.be, l.bf, l.bg, l.cd, l.ce, l.cf, l.cg, l.de, l.df, l.dg, l.ef, l.eg, l.fg]
  simpa using List.toFinset_card_of_nodup n

theorem D7.table {r s t u v w x : V} (l : D7 a b c d e f g) :
    ∃ F : Fin 7 → V, F a = r ∧ F b = s ∧ F c = t ∧ F d = u ∧ F e = v ∧ F f = w ∧ F g = x := by
  refine ⟨fun i => if i = a then r else if i = b then s else if i = c then t else if i = d then u else if i = e then v else if i = f then w else x,?_⟩
  simp [l.ab.symm, l.ac.symm, l.ad.symm, l.ae.symm, l.af.symm, l.ag.symm, l.bc.symm, l.bd.symm, l.be.symm, l.bf.symm, l.bg.symm, l.cd.symm, l.ce.symm, l.cf.symm, l.cg.symm, l.de.symm, l.df.symm, l.dg.symm, l.ef.symm, l.eg.symm, l.fg.symm]

def Edge (T : Digraph (Fin 7)) (a b : Fin 7) := (fromRel T.Adj).Adj a b

theorem Edge.turn {i j : Fin 7} (h : Edge T i j) : T.Adj i j ∨ T.Adj j i :=
  ((fromRel_adj _ _ _).mp h).2

theorem Edge.dual {i j : Fin 7} (h : Edge T i j) : Edge (rev T) i j := by
  simpa only [Edge,fromRel_adj,rev,flip,or_comm] using h

theorem okay (tr : IsOrientedTree T) {i j : Fin 7} {r s : V}
    (u : T.Adj i j) (h : A r s) : arcOk A T i j r s :=
  ⟨fun _ => h,fun e => (tr.1 _ _ u e).elim⟩

theorem okay' (tr : IsOrientedTree T) {i j : Fin 7} {r s : V}
    (u : T.Adj j i) (h : A s r) : arcOk A T i j r s :=
  ⟨fun e => (tr.1 _ _ u e).elim,fun _ => h⟩

theorem addOne (tr : IsOrientedTree T) {J : Finset (Fin 7)} {i j : Fin 7}
    {F : Fin 7 → V} (con : JoinedSeed T J) (m : i ∈ J) (n : j ∉ J)
    (e : Edge T i j) (prev : Fits A T J S F) (h : arcOk A T i j (F i) (F j))
    (x : F j ∈ S) (y : F j ∉ J.image F) : Fits A T (insert j J) S F :=
  seedParent tr con m n e prev ⟨h.2,h.1⟩ x y

theorem killpath (cr : Critical A T S) (l : D7 a b c d e f g)
    {r s t u v w x : V} (m : In7 S r s t u v w x)
    (j0 : Edge T a b) (e0 : arcOk A T a b r s)
    (j1 : Edge T b c) (e1 : arcOk A T b c s t)
    (j2 : Edge T c d) (e2 : arcOk A T c d t u)
    (j3 : Edge T d e) (e3 : arcOk A T d e u v)
    (j4 : Edge T e f) (e4 : arcOk A T e f v w)
    (j5 : Edge T f g) (e5 : arcOk A T f g w x)
    : False := by
  obtain ⟨F,ha,hb,hc,hd,he,hf,hg⟩ := l.table (r:=r) (s:=s) (t:=t) (u:=u) (v:=v) (w:=w) (x:=x)
  have c0 := seedOne T a
  have t0 : Fits A T {a} S F := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,ha] using m.ma
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (cr.tree.1 _ _ r r).elim
  have t1 := addOne cr.tree c0 (i:=a) (j:=b) (by simp) (by simp [l.ab.symm]) j0 t0
    (by rw [ha,hb]; exact e0) (by rw [hb]; exact m.mb)
    (by simp [ha, hb, m.nd.ab.symm])
  have c1 := seedInsert c0 (i:=a) (u:=b) (by simp) j0
  have t2 := addOne cr.tree c1 (i:=b) (j:=c) (by simp) (by simp [l.ac.symm, l.bc.symm]) j1 t1
    (by rw [hb,hc]; exact e1) (by rw [hc]; exact m.mc)
    (by simp [ha, hb, hc, m.nd.ac.symm, m.nd.bc.symm])
  have c2 := seedInsert c1 (i:=b) (u:=c) (by simp) j1
  have t3 := addOne cr.tree c2 (i:=c) (j:=d) (by simp) (by simp [l.ad.symm, l.bd.symm, l.cd.symm]) j2 t2
    (by rw [hc,hd]; exact e2) (by rw [hd]; exact m.md)
    (by simp [ha, hb, hc, hd, m.nd.ad.symm, m.nd.bd.symm, m.nd.cd.symm])
  have c3 := seedInsert c2 (i:=c) (u:=d) (by simp) j2
  have t4 := addOne cr.tree c3 (i:=d) (j:=e) (by simp) (by simp [l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) j3 t3
    (by rw [hd,he]; exact e3) (by rw [he]; exact m.me)
    (by simp [ha, hb, hc, hd, he, m.nd.ae.symm, m.nd.be.symm, m.nd.ce.symm, m.nd.de.symm])
  have c4 := seedInsert c3 (i:=d) (u:=e) (by simp) j3
  have t5 := addOne cr.tree c4 (i:=e) (j:=f) (by simp) (by simp [l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) j4 t4
    (by rw [he,hf]; exact e4) (by rw [hf]; exact m.mf)
    (by simp [ha, hb, hc, hd, he, hf, m.nd.af.symm, m.nd.bf.symm, m.nd.cf.symm, m.nd.df.symm, m.nd.ef.symm])
  have c5 := seedInsert c4 (i:=e) (u:=f) (by simp) j4
  have t6 := addOne cr.tree c5 (i:=f) (j:=g) (by simp) (by simp [l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm, l.fg.symm]) j5 t5
    (by rw [hf,hg]; exact e5) (by rw [hg]; exact m.mg)
    (by simp [ha, hb, hc, hd, he, hf, hg, m.nd.ag.symm, m.nd.bg.symm, m.nd.cg.symm, m.nd.dg.symm, m.nd.eg.symm, m.nd.fg.symm])
  rw [((show D7 g f e d c b a from ⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩).all)] at t6
  exact cr.fail ⟨F,t6⟩

theorem kill411 (cr : Critical A T S) (l : D7 a b c d e f g)
    {r s t u v w x : V} (m : In7 S r s t u v w x)
    (j0 : Edge T a b) (e0 : arcOk A T a b r s)
    (j1 : Edge T b c) (e1 : arcOk A T b c s t)
    (j2 : Edge T c d) (e2 : arcOk A T c d t u)
    (j3 : Edge T d e) (e3 : arcOk A T d e u v)
    (j4 : Edge T e f) (e4 : arcOk A T e f v w)
    (j5 : Edge T b g) (e5 : arcOk A T b g s x)
    : False := by
  obtain ⟨F,ha,hb,hc,hd,he,hf,hg⟩ := l.table (r:=r) (s:=s) (t:=t) (u:=u) (v:=v) (w:=w) (x:=x)
  have c0 := seedOne T a
  have t0 : Fits A T {a} S F := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,ha] using m.ma
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (cr.tree.1 _ _ r r).elim
  have t1 := addOne cr.tree c0 (i:=a) (j:=b) (by simp) (by simp [l.ab.symm]) j0 t0
    (by rw [ha,hb]; exact e0) (by rw [hb]; exact m.mb)
    (by simp [ha, hb, m.nd.ab.symm])
  have c1 := seedInsert c0 (i:=a) (u:=b) (by simp) j0
  have t2 := addOne cr.tree c1 (i:=b) (j:=c) (by simp) (by simp [l.ac.symm, l.bc.symm]) j1 t1
    (by rw [hb,hc]; exact e1) (by rw [hc]; exact m.mc)
    (by simp [ha, hb, hc, m.nd.ac.symm, m.nd.bc.symm])
  have c2 := seedInsert c1 (i:=b) (u:=c) (by simp) j1
  have t3 := addOne cr.tree c2 (i:=c) (j:=d) (by simp) (by simp [l.ad.symm, l.bd.symm, l.cd.symm]) j2 t2
    (by rw [hc,hd]; exact e2) (by rw [hd]; exact m.md)
    (by simp [ha, hb, hc, hd, m.nd.ad.symm, m.nd.bd.symm, m.nd.cd.symm])
  have c3 := seedInsert c2 (i:=c) (u:=d) (by simp) j2
  have t4 := addOne cr.tree c3 (i:=d) (j:=e) (by simp) (by simp [l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) j3 t3
    (by rw [hd,he]; exact e3) (by rw [he]; exact m.me)
    (by simp [ha, hb, hc, hd, he, m.nd.ae.symm, m.nd.be.symm, m.nd.ce.symm, m.nd.de.symm])
  have c4 := seedInsert c3 (i:=d) (u:=e) (by simp) j3
  have t5 := addOne cr.tree c4 (i:=e) (j:=f) (by simp) (by simp [l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) j4 t4
    (by rw [he,hf]; exact e4) (by rw [hf]; exact m.mf)
    (by simp [ha, hb, hc, hd, he, hf, m.nd.af.symm, m.nd.bf.symm, m.nd.cf.symm, m.nd.df.symm, m.nd.ef.symm])
  have c5 := seedInsert c4 (i:=e) (u:=f) (by simp) j4
  have t6 := addOne cr.tree c5 (i:=b) (j:=g) (by simp) (by simp [l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm, l.fg.symm]) j5 t5
    (by rw [hb,hg]; exact e5) (by rw [hg]; exact m.mg)
    (by simp [ha, hb, hc, hd, he, hf, hg, m.nd.ag.symm, m.nd.bg.symm, m.nd.cg.symm, m.nd.dg.symm, m.nd.eg.symm, m.nd.fg.symm])
  rw [((show D7 g f e d c b a from ⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩).all)] at t6
  exact cr.fail ⟨F,t6⟩

theorem kill321 (cr : Critical A T S) (l : D7 a b c d e f g)
    {r s t u v w x : V} (m : In7 S r s t u v w x)
    (j0 : Edge T a b) (e0 : arcOk A T a b r s)
    (j1 : Edge T b c) (e1 : arcOk A T b c s t)
    (j2 : Edge T c d) (e2 : arcOk A T c d t u)
    (j3 : Edge T d e) (e3 : arcOk A T d e u v)
    (j4 : Edge T e f) (e4 : arcOk A T e f v w)
    (j5 : Edge T c g) (e5 : arcOk A T c g t x)
    : False := by
  obtain ⟨F,ha,hb,hc,hd,he,hf,hg⟩ := l.table (r:=r) (s:=s) (t:=t) (u:=u) (v:=v) (w:=w) (x:=x)
  have c0 := seedOne T a
  have t0 : Fits A T {a} S F := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,ha] using m.ma
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (cr.tree.1 _ _ r r).elim
  have t1 := addOne cr.tree c0 (i:=a) (j:=b) (by simp) (by simp [l.ab.symm]) j0 t0
    (by rw [ha,hb]; exact e0) (by rw [hb]; exact m.mb)
    (by simp [ha, hb, m.nd.ab.symm])
  have c1 := seedInsert c0 (i:=a) (u:=b) (by simp) j0
  have t2 := addOne cr.tree c1 (i:=b) (j:=c) (by simp) (by simp [l.ac.symm, l.bc.symm]) j1 t1
    (by rw [hb,hc]; exact e1) (by rw [hc]; exact m.mc)
    (by simp [ha, hb, hc, m.nd.ac.symm, m.nd.bc.symm])
  have c2 := seedInsert c1 (i:=b) (u:=c) (by simp) j1
  have t3 := addOne cr.tree c2 (i:=c) (j:=d) (by simp) (by simp [l.ad.symm, l.bd.symm, l.cd.symm]) j2 t2
    (by rw [hc,hd]; exact e2) (by rw [hd]; exact m.md)
    (by simp [ha, hb, hc, hd, m.nd.ad.symm, m.nd.bd.symm, m.nd.cd.symm])
  have c3 := seedInsert c2 (i:=c) (u:=d) (by simp) j2
  have t4 := addOne cr.tree c3 (i:=d) (j:=e) (by simp) (by simp [l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) j3 t3
    (by rw [hd,he]; exact e3) (by rw [he]; exact m.me)
    (by simp [ha, hb, hc, hd, he, m.nd.ae.symm, m.nd.be.symm, m.nd.ce.symm, m.nd.de.symm])
  have c4 := seedInsert c3 (i:=d) (u:=e) (by simp) j3
  have t5 := addOne cr.tree c4 (i:=e) (j:=f) (by simp) (by simp [l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) j4 t4
    (by rw [he,hf]; exact e4) (by rw [hf]; exact m.mf)
    (by simp [ha, hb, hc, hd, he, hf, m.nd.af.symm, m.nd.bf.symm, m.nd.cf.symm, m.nd.df.symm, m.nd.ef.symm])
  have c5 := seedInsert c4 (i:=e) (u:=f) (by simp) j4
  have t6 := addOne cr.tree c5 (i:=c) (j:=g) (by simp) (by simp [l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm, l.fg.symm]) j5 t5
    (by rw [hc,hg]; exact e5) (by rw [hg]; exact m.mg)
    (by simp [ha, hb, hc, hd, he, hf, hg, m.nd.ag.symm, m.nd.bg.symm, m.nd.cg.symm, m.nd.dg.symm, m.nd.eg.symm, m.nd.fg.symm])
  rw [((show D7 g f e d c b a from ⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩).all)] at t6
  exact cr.fail ⟨F,t6⟩

theorem kill222 (cr : Critical A T S) (l : D7 a b c d e f g)
    {r s t u v w x : V} (m : In7 S r s t u v w x)
    (j0 : Edge T a b) (e0 : arcOk A T a b r s)
    (j1 : Edge T b c) (e1 : arcOk A T b c s t)
    (j2 : Edge T c d) (e2 : arcOk A T c d t u)
    (j3 : Edge T d e) (e3 : arcOk A T d e u v)
    (j4 : Edge T c f) (e4 : arcOk A T c f t w)
    (j5 : Edge T f g) (e5 : arcOk A T f g w x)
    : False := by
  obtain ⟨F,ha,hb,hc,hd,he,hf,hg⟩ := l.table (r:=r) (s:=s) (t:=t) (u:=u) (v:=v) (w:=w) (x:=x)
  have c0 := seedOne T a
  have t0 : Fits A T {a} S F := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,ha] using m.ma
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (cr.tree.1 _ _ r r).elim
  have t1 := addOne cr.tree c0 (i:=a) (j:=b) (by simp) (by simp [l.ab.symm]) j0 t0
    (by rw [ha,hb]; exact e0) (by rw [hb]; exact m.mb)
    (by simp [ha, hb, m.nd.ab.symm])
  have c1 := seedInsert c0 (i:=a) (u:=b) (by simp) j0
  have t2 := addOne cr.tree c1 (i:=b) (j:=c) (by simp) (by simp [l.ac.symm, l.bc.symm]) j1 t1
    (by rw [hb,hc]; exact e1) (by rw [hc]; exact m.mc)
    (by simp [ha, hb, hc, m.nd.ac.symm, m.nd.bc.symm])
  have c2 := seedInsert c1 (i:=b) (u:=c) (by simp) j1
  have t3 := addOne cr.tree c2 (i:=c) (j:=d) (by simp) (by simp [l.ad.symm, l.bd.symm, l.cd.symm]) j2 t2
    (by rw [hc,hd]; exact e2) (by rw [hd]; exact m.md)
    (by simp [ha, hb, hc, hd, m.nd.ad.symm, m.nd.bd.symm, m.nd.cd.symm])
  have c3 := seedInsert c2 (i:=c) (u:=d) (by simp) j2
  have t4 := addOne cr.tree c3 (i:=d) (j:=e) (by simp) (by simp [l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) j3 t3
    (by rw [hd,he]; exact e3) (by rw [he]; exact m.me)
    (by simp [ha, hb, hc, hd, he, m.nd.ae.symm, m.nd.be.symm, m.nd.ce.symm, m.nd.de.symm])
  have c4 := seedInsert c3 (i:=d) (u:=e) (by simp) j3
  have t5 := addOne cr.tree c4 (i:=c) (j:=f) (by simp) (by simp [l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) j4 t4
    (by rw [hc,hf]; exact e4) (by rw [hf]; exact m.mf)
    (by simp [ha, hb, hc, hd, he, hf, m.nd.af.symm, m.nd.bf.symm, m.nd.cf.symm, m.nd.df.symm, m.nd.ef.symm])
  have c5 := seedInsert c4 (i:=c) (u:=f) (by simp) j4
  have t6 := addOne cr.tree c5 (i:=f) (j:=g) (by simp) (by simp [l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm, l.fg.symm]) j5 t5
    (by rw [hf,hg]; exact e5) (by rw [hg]; exact m.mg)
    (by simp [ha, hb, hc, hd, he, hf, hg, m.nd.ag.symm, m.nd.bg.symm, m.nd.cg.symm, m.nd.dg.symm, m.nd.eg.symm, m.nd.fg.symm])
  rw [((show D7 g f e d c b a from ⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩).all)] at t6
  exact cr.fail ⟨F,t6⟩

end BurrSeven
end

section
namespace BurrSeven
open Finset BurrMixed
open scoped Classical

/-- Claude's lemma C. The regular case uses two predecessors of a single
vertex and asymmetry, so the argument does not require Brooks' theorem. -/
theorem forkFive {V : Type} (A : V → V → Prop) (S : Finset V)
    (o : Asym A) (high : ¬ Paint A S 5) :
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A t s ∧ A u r ∧ A v r := by
  by_contra no
  let B := fun x => S.filter (flip A x)
  have bound {r s t : V} (mr : r ∈ S) (ms : s ∈ S) (mt : t ∈ S)
      (rs : A r s) (ts : A t s) (rt : r ≠ t) : ((B r).erase t).card ≤ 1 := by
    by_contra! q
    obtain ⟨u,mu,v,mv,uv⟩ := one_lt_card.mp q
    obtain ⟨ut,ub⟩ := mem_erase.mp mu
    obtain ⟨vt,vb⟩ := mem_erase.mp mv
    obtain ⟨uS,ur⟩ := mem_filter.mp ub
    obtain ⟨vS,vr⟩ := mem_filter.mp vb
    change A u r at ur
    change A v r at vr
    exact no ⟨r,s,t,u,v,⟨⟨o.ne rs,rt,(o.ne ur).symm,(o.ne vr).symm,(o.ne ts).symm,
      fun h => o _ _ rs (h.symm ▸ ur),fun h => o _ _ rs (h.symm ▸ vr),
      ut.symm,vt.symm,uv⟩,mr,ms,mt,uS,vS⟩,rs,ts,ur,vr⟩
  let H := S.filter fun x => 3 ≤ (B x).card
  have one : Paint A H 1 := by
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro r mr s ms rs
    obtain ⟨rS,hr⟩ := mem_filter.mp mr
    obtain ⟨sS,hs⟩ := mem_filter.mp ms
    obtain ⟨t,mt,nt⟩ := exists_mem_notMem_of_card_lt_card
      (show ({r} : Finset V).card < (B s).card by rw [card_singleton]; omega)
    obtain ⟨tS,ts⟩ := mem_filter.mp mt
    have l := bound rS sS tS rs ts (fun e => nt (mem_singleton.mpr e.symm))
    by_cases m : t ∈ B r
    · rw [card_erase_of_mem m] at l
      omega
    rw [erase_eq_of_notMem m] at l
    omega
  have big : ¬ChainStar.Paint (flip A) (S \ H) 4 :=
    fun p => high (BurrMixed.splitColors one p.rev)
  obtain ⟨U,sub,large,deg⟩ := ChainStar.colorCore (fun i j => o j i) big
  have core : ChainStar.LeafCore (flip A) S U 2 2 := by
    refine ⟨sub.trans sdiff_subset,large,?_,deg⟩
    intro x m
    obtain ⟨a,b⟩ := mem_sdiff.mp (sub m)
    have z : ¬ 3 ≤ (B x).card := fun q => b (mem_filter.mpr ⟨a,q⟩)
    exact Nat.le_of_lt_succ (not_le.mp z)
  obtain ⟨s,ms⟩ := core.live
  have pick (i) (m : i ∈ U) : (B i).card = 2 := by
    have j := core.regular m
    exact (congrArg card j.2.2).trans j.1
  obtain ⟨r,mr,t,mt,rt⟩ := one_lt_card.mp
    (show 1 < (U.filter (flip A s)).card by rw [(core.regular ms).1]; decide)
  obtain ⟨rU,rs⟩ := mem_filter.mp mr
  obtain ⟨tU,ts⟩ := mem_filter.mp mt
  have force {i j} (mi : i ∈ U) (mj : j ∈ U) (is' : A i s) (js : A j s) (ne : i ≠ j) :
      A j i := by
    have l := bound (core.sub mi) (core.sub ms) (core.sub mj) is' js ne
    by_contra q
    rw [erase_eq_of_notMem (show j ∉ B i from fun m => q (mem_filter.mp m).2),
      pick i mi] at l
    omega
  exact o _ _ (force rU tU rs ts rt) (force tU rU ts rs rt.symm)
end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem uniqueTip (tr : IsOrientedTree T) {J : Finset (Fin 7)} (j : JoinedSeed T J)
    (m : b ∈ J) (n : a ∉ J) (e : Edge T a b) (all : insert a J = univ) :
    SingleParent T a b := by
  apply single tr j m n e
  intro v edge
  have s : v ∈ insert a J := all.symm ▸ mem_univ v
  exact (mem_insert.mp s).resolve_left edge.ne.symm

theorem smallBranch (cr : Critical A T S) (l : D7 a b c d e f g)
    (ab : Edge T a b) (bc : Edge T b c) (cd : Edge T c d) (de : Edge T d e)
    {p q : Fin 7} (mp : p ∈ ({b,c,d} : Finset _)) (mq : q ∈ ({b,c,d} : Finset _))
    (pf : Edge T p f) (qg : Edge T q g) : False := by
  have mid := seedInsert (seedInsert (seedOne T d) (mem_singleton_self _) cd.symm)
    (mem_insert_self ..) bc.symm
  have ad := seedInsert mid (mem_insert_self ..) ab.symm
  have endE := seedInsert mid (i:=d) (by simp) de
  have core := seedInsert ad (i:=d) (by simp) de
  have incl : innerSet T ⊆ {b,c,d} := by
    intro i mi
    have block := (mem_filter.mp mi).2
    have al : i ∈ ({a,b,c,d,e,f,g} : Finset _) := l.all.symm ▸ mem_univ i
    simp only [mem_insert,mem_singleton] at al
    rcases al with h|h|h|h|h|h|h <;> subst i
    · have cf := seedInsert endE (i:=p) (by simp only [mem_insert,mem_singleton] at mp ⊢; tauto) pf
      have cg := seedInsert cf (i:=q) (by simp only [mem_insert,mem_singleton] at mq ⊢; tauto) qg
      exact (block ⟨b,uniqueTip cr.tree cg (by simp) (by simp [l.ag, l.af, l.ae, l.ab, l.ac, l.ad]) ab
        (D7.all (show D7 a g f e b c d from ⟨l.ag,l.af,l.ae,l.ab,l.ac,l.ad,l.fg.symm,l.eg.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.ef.symm,l.bf.symm,l.cf.symm,l.df.symm,l.be.symm,l.ce.symm,l.de.symm,l.bc,l.bd,l.cd⟩))⟩).elim
    · simp
    · simp
    · simp
    · have cf := seedInsert ad (i:=p) (by simp only [mem_insert,mem_singleton] at mp ⊢; tauto) pf
      have cg := seedInsert cf (i:=q) (by simp only [mem_insert,mem_singleton] at mq ⊢; tauto) qg
      exact (block ⟨d,uniqueTip cr.tree cg (by simp) (by simp [l.eg, l.ef, l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) de.symm
        (D7.all (show D7 e g f a b c d from ⟨l.eg,l.ef,l.ae.symm,l.be.symm,l.ce.symm,l.de.symm,l.fg.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ab,l.ac,l.ad,l.bc,l.bd,l.cd⟩))⟩).elim
    · have cg := seedInsert core (i:=q) (by simp only [mem_insert,mem_singleton] at mq ⊢; tauto) qg
      exact (block ⟨p,uniqueTip cr.tree cg (by simp only [mem_insert,mem_singleton] at mp ⊢; tauto) (by simp [l.fg, l.ef.symm, l.af.symm, l.bf.symm, l.cf.symm, l.df.symm]) pf.symm
        (D7.all (show D7 f g e a b c d from ⟨l.fg,l.ef.symm,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.eg.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.ae.symm,l.be.symm,l.ce.symm,l.de.symm,l.ab,l.ac,l.ad,l.bc,l.bd,l.cd⟩))⟩).elim
    · have cf := seedInsert core (i:=p) (by simp only [mem_insert,mem_singleton] at mp ⊢; tauto) pf
      exact (block ⟨q,uniqueTip cr.tree cf (by simp only [mem_insert,mem_singleton] at mq ⊢; tauto) (by simp [l.fg.symm, l.eg.symm, l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm]) qg.symm
        (D7.all (show D7 g f e a b c d from ⟨l.fg.symm,l.eg.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.ef.symm,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ae.symm,l.be.symm,l.ce.symm,l.de.symm,l.ab,l.ac,l.ad,l.bc,l.bd,l.cd⟩))⟩).elim
  have le := (fourInternal cr).trans (card_le_card incl)
  simp [l.bc,l.bd,l.cd] at le

set_option maxHeartbeats 5500000 in
theorem classify (cr : Critical A T S)
    (spath : (∀ a b c d e f g, D7 a b c d e f g → Edge T a b → Edge T b c → Edge T c d → Edge T d e → Edge T e f → Edge T f g → False))
    (s411 : (∀ a b c d e f g, D7 a b c d e f g → Edge T a b → Edge T b c → Edge T c d → Edge T d e → Edge T e f → Edge T b g → False))
    (s321 : (∀ a b c d e f g, D7 a b c d e f g → Edge T a b → Edge T b c → Edge T c d → Edge T d e → Edge T e f → Edge T c g → False))
    (s222 : (∀ a b c d e f g, D7 a b c d e f g → Edge T a b → Edge T b c → Edge T c d → Edge T d e → Edge T c f → Edge T f g → False))
    : False := by
  obtain ⟨x,y,p,hp,len⟩ := cr.long
  have dif (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (ne : i ≠ j) :
      p.getVert i ≠ p.getVert j :=
    fun eq => ne (hp.getVert_injOn (show i ≤ p.length by omega)
      (show j ≤ p.length by omega) eq)
  have path : ∃ a b c d e, [a,b,c,d,e].Nodup ∧ (fromRel T.Adj).Adj a b ∧
      (fromRel T.Adj).Adj b c ∧ (fromRel T.Adj).Adj c d ∧ (fromRel T.Adj).Adj d e := by
    refine ⟨p.getVert 0,p.getVert 1,p.getVert 2,p.getVert 3,p.getVert 4,?_,
      p.adj_getVert_succ (i:=0) (by omega),p.adj_getVert_succ (i:=1) (by omega),
      p.adj_getVert_succ (i:=2) (by omega),p.adj_getVert_succ (i:=3) (by omega)⟩
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true]
    repeat' first | constructor | exact dif _ _ (by decide) (by decide) (by decide)
  obtain ⟨a,b,c,d,e,nd,ab,bc,cd,de⟩ := path
  let J : Finset (Fin 7) := {a,b,c,d,e}
  have cardJ : J.card = 5 := by simpa [J] using List.toFinset_card_of_nodup nd
  have con : JoinedSeed T J :=
    seedInsert (seedInsert (seedInsert (seedInsert (seedOne T e) (mem_singleton_self _) de.symm)
      (mem_insert_self ..) cd.symm) (mem_insert_self ..) bc.symm) (mem_insert_self ..) ab.symm
  obtain ⟨i,mi,f,nf,ef,_⟩ := seedBoundary cr.tree con ⟨a,mem_insert_self ..⟩
    (by intro h; rw [h,card_univ,Fintype.card_fin] at cardJ; omega)
  obtain ⟨j,mj,g,ng,eg,_⟩ := seedBoundary cr.tree (seedInsert con mi ef)
    ⟨f,mem_insert_self ..⟩ (by
      intro h
      have s := congrArg card h
      rw [card_insert_of_notMem nf,cardJ,card_univ,Fintype.card_fin] at s
      omega)
  have l : D7 a b c d e f g := by
    simp [J] at nf ng
    simp at nd
    exact ⟨by tauto,by tauto,by tauto,by tauto,by exact Ne.symm (by tauto),by exact Ne.symm (by tauto),by tauto,by tauto,by tauto,by exact Ne.symm (by tauto),by exact Ne.symm (by tauto),by tauto,by tauto,by exact Ne.symm (by tauto),by exact Ne.symm (by tauto),by tauto,by exact Ne.symm (by tauto),by exact Ne.symm (by tauto),by exact Ne.symm (by tauto),by exact Ne.symm (by tauto),by exact Ne.symm (by tauto)⟩
  simp only [J,mem_insert,mem_singleton] at mi mj
  rcases mi with h|h|h|h|h <;> subst i <;> rcases mj with u|u|u|u|u|u <;> subst j
  · exact spath g f a b c d e ⟨l.fg.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.ab,l.ac,l.ad,l.ae,l.bc,l.bd,l.be,l.cd,l.ce,l.de⟩
      eg.symm ef.symm ab bc cd de
  · exact s411 f a b c d e g ⟨l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.fg,l.ab,l.ac,l.ad,l.ae,l.ag,l.bc,l.bd,l.be,l.bg,l.cd,l.ce,l.cg,l.de,l.dg,l.eg⟩
      ef.symm ab bc cd de eg
  · exact s321 f a b c d e g ⟨l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.fg,l.ab,l.ac,l.ad,l.ae,l.ag,l.bc,l.bd,l.be,l.bg,l.cd,l.ce,l.cg,l.de,l.dg,l.eg⟩
      ef.symm ab bc cd de eg
  · exact s321 e d c b a f g ⟨l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.ef,l.eg,l.cd.symm,l.bd.symm,l.ad.symm,l.df,l.dg,l.bc.symm,l.ac.symm,l.cf,l.cg,l.ab.symm,l.bf,l.bg,l.af,l.ag,l.fg⟩
      de.symm cd.symm bc.symm ab.symm ef eg
  · exact s411 e d c b a f g ⟨l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.ef,l.eg,l.cd.symm,l.bd.symm,l.ad.symm,l.df,l.dg,l.bc.symm,l.ac.symm,l.cf,l.cg,l.ab.symm,l.bf,l.bg,l.af,l.ag,l.fg⟩
      de.symm cd.symm bc.symm ab.symm ef eg
  · exact spath f a b c d e g ⟨l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.fg,l.ab,l.ac,l.ad,l.ae,l.ag,l.bc,l.bd,l.be,l.bg,l.cd,l.ce,l.cg,l.de,l.dg,l.eg⟩
      ef.symm ab bc cd de eg
  · exact s321 g f b c d e a ⟨l.fg.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.ag.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.af.symm,l.bc,l.bd,l.be,l.ab.symm,l.cd,l.ce,l.ac.symm,l.de,l.ad.symm,l.ae.symm⟩
      eg.symm ef.symm bc cd de ab.symm
  · exact s321 g a b c d e f ⟨l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.fg.symm,l.ab,l.ac,l.ad,l.ae,l.af,l.bc,l.bd,l.be,l.bf,l.cd,l.ce,l.cf,l.de,l.df,l.ef⟩
      eg.symm ab bc cd de ef
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact s411 a b c d e g f ⟨l.ab,l.ac,l.ad,l.ae,l.ag,l.af,l.bc,l.bd,l.be,l.bg,l.bf,l.cd,l.ce,l.cg,l.cf,l.de,l.dg,l.df,l.eg,l.ef,l.fg.symm⟩
      ab bc cd de eg ef
  · exact s222 a b c d e f g ⟨l.ab,l.ac,l.ad,l.ae,l.af,l.ag,l.bc,l.bd,l.be,l.bf,l.bg,l.cd,l.ce,l.cf,l.cg,l.de,l.df,l.dg,l.ef,l.eg,l.fg⟩
      ab bc cd de ef eg
  · exact s321 e d c b a g f ⟨l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.eg,l.ef,l.cd.symm,l.bd.symm,l.ad.symm,l.dg,l.df,l.bc.symm,l.ac.symm,l.cg,l.cf,l.ab.symm,l.bg,l.bf,l.ag,l.af,l.fg.symm⟩
      de.symm cd.symm bc.symm ab.symm eg ef
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact s321 a b c d e g f ⟨l.ab,l.ac,l.ad,l.ae,l.ag,l.af,l.bc,l.bd,l.be,l.bg,l.bf,l.cd,l.ce,l.cg,l.cf,l.de,l.dg,l.df,l.eg,l.ef,l.fg.symm⟩
      ab bc cd de eg ef
  · exact s321 g f d c b a e ⟨l.fg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.eg.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.ef.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.de,l.bc.symm,l.ac.symm,l.ce,l.ab.symm,l.be,l.ae⟩
      eg.symm ef.symm cd.symm bc.symm ab.symm de
  · exact s411 e d c b a g f ⟨l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.eg,l.ef,l.cd.symm,l.bd.symm,l.ad.symm,l.dg,l.df,l.bc.symm,l.ac.symm,l.cg,l.cf,l.ab.symm,l.bg,l.bf,l.ag,l.af,l.fg.symm⟩
      de.symm cd.symm bc.symm ab.symm eg ef
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact smallBranch cr l ab bc cd de (by simp) (by simp) ef eg
  · exact s321 g e d c b a f ⟨l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.fg.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.ef,l.cd.symm,l.bd.symm,l.ad.symm,l.df,l.bc.symm,l.ac.symm,l.cf,l.ab.symm,l.bf,l.af⟩
      eg.symm de.symm cd.symm bc.symm ab.symm ef
  · exact spath a b c d e f g ⟨l.ab,l.ac,l.ad,l.ae,l.af,l.ag,l.bc,l.bd,l.be,l.bf,l.bg,l.cd,l.ce,l.cf,l.cg,l.de,l.df,l.dg,l.ef,l.eg,l.fg⟩
      ab bc cd de ef eg
  · exact spath g a b c d e f ⟨l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.fg.symm,l.ab,l.ac,l.ad,l.ae,l.af,l.bc,l.bd,l.be,l.bf,l.cd,l.ce,l.cf,l.de,l.df,l.ef⟩
      eg.symm ab bc cd de ef
  · exact s411 a b c d e f g ⟨l.ab,l.ac,l.ad,l.ae,l.af,l.ag,l.bc,l.bd,l.be,l.bf,l.bg,l.cd,l.ce,l.cf,l.cg,l.de,l.df,l.dg,l.ef,l.eg,l.fg⟩
      ab bc cd de ef eg
  · exact s321 a b c d e f g ⟨l.ab,l.ac,l.ad,l.ae,l.af,l.ag,l.bc,l.bd,l.be,l.bf,l.bg,l.cd,l.ce,l.cf,l.cg,l.de,l.df,l.dg,l.ef,l.eg,l.fg⟩
      ab bc cd de ef eg
  · exact s321 f e d c b a g ⟨l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.fg,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.eg,l.cd.symm,l.bd.symm,l.ad.symm,l.dg,l.bc.symm,l.ac.symm,l.cg,l.ab.symm,l.bg,l.ag⟩
      ef.symm de.symm cd.symm bc.symm ab.symm eg
  · exact s411 f e d c b a g ⟨l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.fg,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.eg,l.cd.symm,l.bd.symm,l.ad.symm,l.dg,l.bc.symm,l.ac.symm,l.cg,l.ab.symm,l.bg,l.ag⟩
      ef.symm de.symm cd.symm bc.symm ab.symm eg

end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem large (cr : Critical A T S) (m : MaxDAG A S Y) : ¬ Paint A (S \ Y) 5 := by
  intro h
  by_cases q : Paint A Y 6
  · exact cr.big (BurrMixed.splitColors q h)
  obtain ⟨f,u,v,w⟩ := dag cr.ori cr.tree (by decide) m.2.1 q
  exact cr.fail ⟨f,fun _ l => m.1 (u l),v,w⟩

theorem apart {u v : V} (a : u ∈ S \ Y) (b : v ∈ Y) : u ≠ v :=
  fun h => (mem_sdiff.mp a).2 (h.symm ▸ b)

theorem cycleEdges (o : Asym A) (mx : MaxDAG A S Y) {u : V} (h : u ∈ S \ Y) :
    (∃ r ∈ Y, ∃ s ∈ Y, A r s ∧ A s u) ∧
    (∃ s ∈ Y, ∃ t ∈ Y, A s u ∧ A u t ∧ s ≠ t) := by
  have d := mx.2.1
  obtain ⟨i,n⟩ := mem_sdiff.mp h
  have fail : ¬Dry A (insert u Y) := by
    intro m
    have z := mx.2.2 _ (insert_subset i mx.1) m
    rw [card_insert_of_notMem n] at z
    omega
  have fail' : ¬Dry (flip A) (insert u Y) := fun m => fail (dryFlip (A:=flip A) (fun i j => o j i) m)
  unfold Dry at fail'
  push Not at fail'
  obtain ⟨D,l,p,a⟩ := fail'
  have x : u ∈ D := by
    by_contra no
    obtain ⟨v,m,b⟩ := dryFlip o d D
      (fun _ h => (mem_insert.mp (l h)).resolve_left (fun e => no (e ▸ h))) p
    obtain ⟨w,j,t⟩ := a v m
    exact b _ j t
  obtain ⟨s,j,su⟩ := a u x
  obtain ⟨r,k,rs⟩ := a s j
  change A s u at su
  change A r s at rs
  have sj := (mem_insert.mp (l j)).resolve_left (o.ne su)
  have rk := (mem_insert.mp (l k)).resolve_left (fun e => o _ _ su (e ▸ rs))
  have ex : ∃ t ∈ Y, A u t := by by_contra! no; exact fail (d.add o (.inl no))
  obtain ⟨t,b,ut⟩ := ex
  exact ⟨⟨r,rk,s,sj,rs,su⟩,⟨s,sj,t,b,su,ut,fun e => o _ _ ut (e ▸ su)⟩⟩


theorem twoSteps (o : Asym A) (m : MaxDAG A S Y) {a : V} (ha : a ∈ S \ Y) :
    ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ A a u ∧ A u v := by
  obtain ⟨v,mv,u,mu,h,j⟩ := (cycleEdges (A:=flip A) (fun i j => o j i) (m.reverse o) ha).1
  exact ⟨u,mu,v,mv,o.ne h,j,h⟩

/-- Seven explicit path embedding assumptions. All relations are asymmetric. -/
structure Inputs : Prop where
  p4 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A t u ∧ A u v
  p31 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A t u ∧ A v u
  p22 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A u t ∧ A v u
  p211 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A u t ∧ A u v
  p121 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A t s ∧ A u t ∧ A u v
  ap5 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A t s ∧ A t u ∧ A v u
  p141 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 11 →
    ∃ r s t u v w x, In7 S r s t u v w x ∧ A r s ∧ A t s ∧ A u t ∧ A v u ∧ A w v ∧ A w x

end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem fringe411 (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)  :
    SingleParent T a b ∧ SingleParent T f e ∧ SingleParent T g b := by
  have m := seedInsert (seedInsert (seedInsert (seedOne T e) (mem_singleton_self _) h3.symm)
    (mem_insert_self ..) h2.symm) (mem_insert_self ..) h1.symm
  have u := seedInsert m (i:=b) (by simp) h0.symm
  have v := seedInsert m (i:=e) (by simp) h4
  have w := seedInsert v (i:=b) (by simp) h5
  have y := seedInsert u (i:=b) (by simp) h5
  have z := seedInsert u (i:=e) (by simp) h4
  exact ⟨uniqueTip cr.tree w (by simp) (by simp [l.ag, l.af, l.ab, l.ac, l.ad, l.ae]) h0
      (D7.all (show D7 a g f b c d e from ⟨l.ag,l.af,l.ab,l.ac,l.ad,l.ae,l.fg.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.bc,l.bd,l.be,l.cd,l.ce,l.de⟩)),
    uniqueTip cr.tree y (by simp) (by simp [l.fg, l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) h4.symm
      (D7.all (show D7 f g a b c d e from ⟨l.fg,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.ab,l.ac,l.ad,l.ae,l.bc,l.bd,l.be,l.cd,l.ce,l.de⟩)),
    uniqueTip cr.tree z (by simp) (by simp [l.fg.symm, l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm]) h5.symm
      (D7.all (show D7 g f a b c d e from ⟨l.fg.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.ab,l.ac,l.ad,l.ae,l.bc,l.bd,l.be,l.cd,l.ce,l.de⟩))⟩

theorem fringe321 (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)  :
    SingleParent T a b ∧ SingleParent T f e ∧ SingleParent T g c := by
  have m := seedInsert (seedInsert (seedInsert (seedOne T e) (mem_singleton_self _) h3.symm)
    (mem_insert_self ..) h2.symm) (mem_insert_self ..) h1.symm
  have u := seedInsert m (i:=b) (by simp) h0.symm
  have v := seedInsert m (i:=e) (by simp) h4
  have w := seedInsert v (i:=c) (by simp) h5
  have y := seedInsert u (i:=c) (by simp) h5
  have z := seedInsert u (i:=e) (by simp) h4
  exact ⟨uniqueTip cr.tree w (by simp) (by simp [l.ag, l.af, l.ab, l.ac, l.ad, l.ae]) h0
      (D7.all (show D7 a g f b c d e from ⟨l.ag,l.af,l.ab,l.ac,l.ad,l.ae,l.fg.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.bc,l.bd,l.be,l.cd,l.ce,l.de⟩)),
    uniqueTip cr.tree y (by simp) (by simp [l.fg, l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) h4.symm
      (D7.all (show D7 f g a b c d e from ⟨l.fg,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.ab,l.ac,l.ad,l.ae,l.bc,l.bd,l.be,l.cd,l.ce,l.de⟩)),
    uniqueTip cr.tree z (by simp) (by simp [l.fg.symm, l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm]) h5.symm
      (D7.all (show D7 g f a b c d e from ⟨l.fg.symm,l.ag.symm,l.bg.symm,l.cg.symm,l.dg.symm,l.eg.symm,l.af.symm,l.bf.symm,l.cf.symm,l.df.symm,l.ef.symm,l.ab,l.ac,l.ad,l.ae,l.bc,l.bd,l.be,l.cd,l.ce,l.de⟩))⟩

theorem alt411 (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)  : Alternates T b c d e := by
  obtain ⟨ha,hf,hg⟩ := fringe411 cr l h0 h1 h2 h3 h4 h5
  let par := fun i => if i = f then e else b
  let O : Finset (Fin 7) := {a,f,g}
  let P := O.filter fun i => T.Adj (par i) i
  let N := O \ P
  have eq : P ∪ N = O := union_sdiff_of_subset (filter_subset _ _)
  have le : LeafSet T (P ∪ N) par := by
    rw [eq]
    intro i m
    simp only [O,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · simpa [par,l.af] using ha
    · simpa [par] using hf
    · simpa [par,l.fg.symm] using hg
  have co : (P ∪ N)ᶜ = {b,c,d,e} := by
    rw [eq]
    ext i
    have z := mem_univ i
    rw [← l.all] at z
    simp only [O,mem_compl,mem_insert,mem_singleton] at z ⊢
    grind [D7]
  refine alternating cr le (fun _ m => (mem_filter.mp m).2) ?_ co h1 h2 h3
    l.bd l.ce l.be (fun i _ => by unfold par; split <;> simp)
  intro i m
  exact (le i (mem_union_right _ m)).1.resolve_right fun t =>
    (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,t⟩)

theorem bend321 (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj b a) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d)
    (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨ha,hf,hg⟩ := fringe321 cr l h0 h1 h2 h3 h4 h5
  let par := fun i => if i = a then b else if i = f then e else c
  let P : Finset (Fin 7) := {a,f}
  let N : Finset (Fin 7) := {g}
  have le : LeafSet T (P ∪ N) par := by
    intro i m
    simp only [P,N,mem_union,mem_insert,mem_singleton] at m
    rcases m with (rfl|rfl)|rfl
    · simpa [par] using ha
    · simpa [par,l.af.symm] using hf
    · simpa [par,l.ag.symm,l.fg.symm] using hg
  have out : ∀ i ∈ P, T.Adj (par i) i := by
    intro i m
    simp only [P,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · simpa [par] using t0
    · simpa [par,l.af.symm] using t4
  have inc : ∀ i ∈ N, T.Adj i (par i) := by
    intro i m
    rw [mem_singleton.mp m]
    simpa [par,l.ag.symm,l.fg.symm] using t5
  have co : (P ∪ N)ᶜ = {b,c,d,e} := by
    ext i
    have z := mem_univ i
    rw [← l.all] at z
    simp only [P,N,mem_union,mem_compl,mem_insert,mem_singleton] at z ⊢
    grind [D7]
  refine treeResidual cr ⟨P,N,par,e,d,c,b,le,out,inc,co,t3,t2,t1,l.bd.symm,l.be.symm,?_⟩
  have ze : qty N par e = 0 := by simp [qty,N,par,l.ag.symm,l.fg.symm,l.ce]
  have leq : qty N par c ≤ 1 := (card_filter_le ..).trans (by simp [N])
  unfold LeftOver
  omega

theorem direct321 (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d)
    (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  obtain ⟨ha,hf,hg⟩ := fringe321 cr l h0 h1 h2 h3 h4 h5
  let par := fun i => if i = a then b else if i = f then e else c
  let P : Finset (Fin 7) := {g}
  let N : Finset (Fin 7) := {a,f}
  have le : LeafSet T (P ∪ N) par := by
    intro i m
    simp only [P,N,mem_union,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · simpa [par,l.ag.symm,l.fg.symm] using hg
    · simpa [par] using ha
    · simpa [par,l.af.symm] using hf
  have inc : ∀ i ∈ N, T.Adj i (par i) := by
    intro i m
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · simpa [par] using t0
    · simpa [par,l.af.symm] using t4
  have out : ∀ i ∈ P, T.Adj (par i) i := by
    intro i m
    rw [mem_singleton.mp m]
    simpa [par,l.ag.symm,l.fg.symm] using t5
  have co : (P ∪ N)ᶜ = {e,d,c,b} := by
    ext i
    have z := mem_univ i
    rw [← l.all] at z
    simp only [P,N,mem_union,mem_compl,mem_insert,mem_singleton] at z ⊢
    grind [D7]
  exact cr.tree.1 _ _ t1 (consecutive cr le out inc co t3 t2 h1.symm l.bd.symm l.be.symm).1

theorem fitpath (tr : IsOrientedTree T) (l : D7 a b c d e f g)
    {r s t u v w x : V} (m : In7 S r s t u v w x)
    (j0 : Edge T a b) (e0 : arcOk A T a b r s)
    (j1 : Edge T b c) (e1 : arcOk A T b c s t)
    (j2 : Edge T c d) (e2 : arcOk A T c d t u)
    (j3 : Edge T d e) (e3 : arcOk A T d e u v)
    (j4 : Edge T e f) (e4 : arcOk A T e f v w)
    (j5 : Edge T f g) (e5 : arcOk A T f g w x)
    : ∃ F, Fits A T univ S F := by
  obtain ⟨F,ha,hb,hc,hd,he,hf,hg⟩ := l.table (r:=r) (s:=s) (t:=t) (u:=u) (v:=v) (w:=w) (x:=x)
  have c0 := seedOne T a
  have t0 : Fits A T {a} S F := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,ha] using m.ma
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (tr.1 _ _ r r).elim
  have t1 := addOne tr c0 (i:=a) (j:=b) (by simp) (by simp [l.ab.symm]) j0 t0
    (by rw [ha,hb]; exact e0) (by rw [hb]; exact m.mb)
    (by simp [ha, hb, m.nd.ab.symm])
  have c1 := seedInsert c0 (i:=a) (u:=b) (by simp) j0
  have t2 := addOne tr c1 (i:=b) (j:=c) (by simp) (by simp [l.ac.symm, l.bc.symm]) j1 t1
    (by rw [hb,hc]; exact e1) (by rw [hc]; exact m.mc)
    (by simp [ha, hb, hc, m.nd.ac.symm, m.nd.bc.symm])
  have c2 := seedInsert c1 (i:=b) (u:=c) (by simp) j1
  have t3 := addOne tr c2 (i:=c) (j:=d) (by simp) (by simp [l.ad.symm, l.bd.symm, l.cd.symm]) j2 t2
    (by rw [hc,hd]; exact e2) (by rw [hd]; exact m.md)
    (by simp [ha, hb, hc, hd, m.nd.ad.symm, m.nd.bd.symm, m.nd.cd.symm])
  have c3 := seedInsert c2 (i:=c) (u:=d) (by simp) j2
  have t4 := addOne tr c3 (i:=d) (j:=e) (by simp) (by simp [l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) j3 t3
    (by rw [hd,he]; exact e3) (by rw [he]; exact m.me)
    (by simp [ha, hb, hc, hd, he, m.nd.ae.symm, m.nd.be.symm, m.nd.ce.symm, m.nd.de.symm])
  have c4 := seedInsert c3 (i:=d) (u:=e) (by simp) j3
  have t5 := addOne tr c4 (i:=e) (j:=f) (by simp) (by simp [l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) j4 t4
    (by rw [he,hf]; exact e4) (by rw [hf]; exact m.mf)
    (by simp [ha, hb, hc, hd, he, hf, m.nd.af.symm, m.nd.bf.symm, m.nd.cf.symm, m.nd.df.symm, m.nd.ef.symm])
  have c5 := seedInsert c4 (i:=e) (u:=f) (by simp) j4
  have t6 := addOne tr c5 (i:=f) (j:=g) (by simp) (by simp [l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm, l.fg.symm]) j5 t5
    (by rw [hf,hg]; exact e5) (by rw [hg]; exact m.mg)
    (by simp [ha, hb, hc, hd, he, hf, hg, m.nd.ag.symm, m.nd.bg.symm, m.nd.cg.symm, m.nd.dg.symm, m.nd.eg.symm, m.nd.fg.symm])
  rw [((show D7 g f e d c b a from ⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩).all)] at t6
  exact ⟨F,t6⟩

theorem antipath (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  let B : Finset (Fin 7) := {a,c,e,g}
  let R := fun i j => i ∈ B ∧ j ∉ B
  have ma : a ∈ B := by simp [B]
  have mb : b ∉ B := by simp [B,l.ab.symm,l.bc,l.be,l.bg]
  have mc : c ∈ B := by simp [B]
  have md : d ∉ B := by simp [B,l.ad.symm,l.cd.symm,l.de,l.dg]
  have me : e ∈ B := by simp [B]
  have mf : f ∉ B := by simp [B,l.af.symm,l.cf.symm,l.ef.symm,l.fg]
  have mg : g ∈ B := by simp [B]
  obtain ⟨F,_,_,h⟩ := fitpath (A:=R) cr.tree l (show In7 univ a b c d e f g from ⟨l,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _⟩)
    h0 (okay cr.tree t0 ⟨ma,mb⟩)
    h1 (okay' cr.tree t1 ⟨mc,mb⟩)
    h2 (okay cr.tree t2 ⟨mc,md⟩)
    h3 (okay' cr.tree t3 ⟨me,md⟩)
    h4 (okay cr.tree t4 ⟨me,mf⟩)
    h5 (okay' cr.tree t5 ⟨mg,mf⟩)
  obtain ⟨x,y,z,xy,yz⟩ := cr.mixed
  exact (h x (mem_univ _) y (mem_univ _) xy).2 (h y (mem_univ _) z (mem_univ _) yz).1

theorem fit411 (tr : IsOrientedTree T) (l : D7 a b c d e f g)
    {r s t u v w x : V} (m : In7 S r s t u v w x)
    (j0 : Edge T a b) (e0 : arcOk A T a b r s)
    (j1 : Edge T b c) (e1 : arcOk A T b c s t)
    (j2 : Edge T c d) (e2 : arcOk A T c d t u)
    (j3 : Edge T d e) (e3 : arcOk A T d e u v)
    (j4 : Edge T e f) (e4 : arcOk A T e f v w)
    (j5 : Edge T b g) (e5 : arcOk A T b g s x)
    : ∃ F, Fits A T univ S F := by
  obtain ⟨F,ha,hb,hc,hd,he,hf,hg⟩ := l.table (r:=r) (s:=s) (t:=t) (u:=u) (v:=v) (w:=w) (x:=x)
  have c0 := seedOne T a
  have t0 : Fits A T {a} S F := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,ha] using m.ma
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (tr.1 _ _ r r).elim
  have t1 := addOne tr c0 (i:=a) (j:=b) (by simp) (by simp [l.ab.symm]) j0 t0
    (by rw [ha,hb]; exact e0) (by rw [hb]; exact m.mb)
    (by simp [ha, hb, m.nd.ab.symm])
  have c1 := seedInsert c0 (i:=a) (u:=b) (by simp) j0
  have t2 := addOne tr c1 (i:=b) (j:=c) (by simp) (by simp [l.ac.symm, l.bc.symm]) j1 t1
    (by rw [hb,hc]; exact e1) (by rw [hc]; exact m.mc)
    (by simp [ha, hb, hc, m.nd.ac.symm, m.nd.bc.symm])
  have c2 := seedInsert c1 (i:=b) (u:=c) (by simp) j1
  have t3 := addOne tr c2 (i:=c) (j:=d) (by simp) (by simp [l.ad.symm, l.bd.symm, l.cd.symm]) j2 t2
    (by rw [hc,hd]; exact e2) (by rw [hd]; exact m.md)
    (by simp [ha, hb, hc, hd, m.nd.ad.symm, m.nd.bd.symm, m.nd.cd.symm])
  have c3 := seedInsert c2 (i:=c) (u:=d) (by simp) j2
  have t4 := addOne tr c3 (i:=d) (j:=e) (by simp) (by simp [l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) j3 t3
    (by rw [hd,he]; exact e3) (by rw [he]; exact m.me)
    (by simp [ha, hb, hc, hd, he, m.nd.ae.symm, m.nd.be.symm, m.nd.ce.symm, m.nd.de.symm])
  have c4 := seedInsert c3 (i:=d) (u:=e) (by simp) j3
  have t5 := addOne tr c4 (i:=e) (j:=f) (by simp) (by simp [l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) j4 t4
    (by rw [he,hf]; exact e4) (by rw [hf]; exact m.mf)
    (by simp [ha, hb, hc, hd, he, hf, m.nd.af.symm, m.nd.bf.symm, m.nd.cf.symm, m.nd.df.symm, m.nd.ef.symm])
  have c5 := seedInsert c4 (i:=e) (u:=f) (by simp) j4
  have t6 := addOne tr c5 (i:=b) (j:=g) (by simp) (by simp [l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm, l.fg.symm]) j5 t5
    (by rw [hb,hg]; exact e5) (by rw [hg]; exact m.mg)
    (by simp [ha, hb, hc, hd, he, hf, hg, m.nd.ag.symm, m.nd.bg.symm, m.nd.cg.symm, m.nd.dg.symm, m.nd.eg.symm, m.nd.fg.symm])
  rw [((show D7 g f e d c b a from ⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩).all)] at t6
  exact ⟨F,t6⟩

theorem anti411 (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g b) : False := by
  let B : Finset (Fin 7) := {a,c,e,g}
  let R := fun i j => i ∈ B ∧ j ∉ B
  have ma : a ∈ B := by simp [B]
  have mb : b ∉ B := by simp [B,l.ab.symm,l.bc,l.be,l.bg]
  have mc : c ∈ B := by simp [B]
  have md : d ∉ B := by simp [B,l.ad.symm,l.cd.symm,l.de,l.dg]
  have me : e ∈ B := by simp [B]
  have mf : f ∉ B := by simp [B,l.af.symm,l.cf.symm,l.ef.symm,l.fg]
  have mg : g ∈ B := by simp [B]
  obtain ⟨F,_,_,h⟩ := fit411 (A:=R) cr.tree l (show In7 univ a b c d e f g from ⟨l,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _⟩)
    h0 (okay cr.tree t0 ⟨ma,mb⟩)
    h1 (okay' cr.tree t1 ⟨mc,mb⟩)
    h2 (okay cr.tree t2 ⟨mc,md⟩)
    h3 (okay' cr.tree t3 ⟨me,md⟩)
    h4 (okay cr.tree t4 ⟨me,mf⟩)
    h5 (okay' cr.tree t5 ⟨mg,mb⟩)
  obtain ⟨x,y,z,xy,yz⟩ := cr.mixed
  exact (h x (mem_univ _) y (mem_univ _) xy).2 (h y (mem_univ _) z (mem_univ _) yz).1

theorem fit222 (tr : IsOrientedTree T) (l : D7 a b c d e f g)
    {r s t u v w x : V} (m : In7 S r s t u v w x)
    (j0 : Edge T a b) (e0 : arcOk A T a b r s)
    (j1 : Edge T b c) (e1 : arcOk A T b c s t)
    (j2 : Edge T c d) (e2 : arcOk A T c d t u)
    (j3 : Edge T d e) (e3 : arcOk A T d e u v)
    (j4 : Edge T c f) (e4 : arcOk A T c f t w)
    (j5 : Edge T f g) (e5 : arcOk A T f g w x)
    : ∃ F, Fits A T univ S F := by
  obtain ⟨F,ha,hb,hc,hd,he,hf,hg⟩ := l.table (r:=r) (s:=s) (t:=t) (u:=u) (v:=v) (w:=w) (x:=x)
  have c0 := seedOne T a
  have t0 : Fits A T {a} S F := by
    refine ⟨?_,?_,?_⟩
    · simpa [Set.MapsTo,ha] using m.ma
    · simp
    simp only [mem_singleton,forall_eq]
    exact fun r => (tr.1 _ _ r r).elim
  have t1 := addOne tr c0 (i:=a) (j:=b) (by simp) (by simp [l.ab.symm]) j0 t0
    (by rw [ha,hb]; exact e0) (by rw [hb]; exact m.mb)
    (by simp [ha, hb, m.nd.ab.symm])
  have c1 := seedInsert c0 (i:=a) (u:=b) (by simp) j0
  have t2 := addOne tr c1 (i:=b) (j:=c) (by simp) (by simp [l.ac.symm, l.bc.symm]) j1 t1
    (by rw [hb,hc]; exact e1) (by rw [hc]; exact m.mc)
    (by simp [ha, hb, hc, m.nd.ac.symm, m.nd.bc.symm])
  have c2 := seedInsert c1 (i:=b) (u:=c) (by simp) j1
  have t3 := addOne tr c2 (i:=c) (j:=d) (by simp) (by simp [l.ad.symm, l.bd.symm, l.cd.symm]) j2 t2
    (by rw [hc,hd]; exact e2) (by rw [hd]; exact m.md)
    (by simp [ha, hb, hc, hd, m.nd.ad.symm, m.nd.bd.symm, m.nd.cd.symm])
  have c3 := seedInsert c2 (i:=c) (u:=d) (by simp) j2
  have t4 := addOne tr c3 (i:=d) (j:=e) (by simp) (by simp [l.ae.symm, l.be.symm, l.ce.symm, l.de.symm]) j3 t3
    (by rw [hd,he]; exact e3) (by rw [he]; exact m.me)
    (by simp [ha, hb, hc, hd, he, m.nd.ae.symm, m.nd.be.symm, m.nd.ce.symm, m.nd.de.symm])
  have c4 := seedInsert c3 (i:=d) (u:=e) (by simp) j3
  have t5 := addOne tr c4 (i:=c) (j:=f) (by simp) (by simp [l.af.symm, l.bf.symm, l.cf.symm, l.df.symm, l.ef.symm]) j4 t4
    (by rw [hc,hf]; exact e4) (by rw [hf]; exact m.mf)
    (by simp [ha, hb, hc, hd, he, hf, m.nd.af.symm, m.nd.bf.symm, m.nd.cf.symm, m.nd.df.symm, m.nd.ef.symm])
  have c5 := seedInsert c4 (i:=c) (u:=f) (by simp) j4
  have t6 := addOne tr c5 (i:=f) (j:=g) (by simp) (by simp [l.ag.symm, l.bg.symm, l.cg.symm, l.dg.symm, l.eg.symm, l.fg.symm]) j5 t5
    (by rw [hf,hg]; exact e5) (by rw [hg]; exact m.mg)
    (by simp [ha, hb, hc, hd, he, hf, hg, m.nd.ag.symm, m.nd.bg.symm, m.nd.cg.symm, m.nd.dg.symm, m.nd.eg.symm, m.nd.fg.symm])
  rw [((show D7 g f e d c b a from ⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩).all)] at t6
  exact ⟨F,t6⟩

theorem anti222 (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  let B : Finset (Fin 7) := {a,c,e,g}
  let R := fun i j => i ∈ B ∧ j ∉ B
  have ma : a ∈ B := by simp [B]
  have mb : b ∉ B := by simp [B,l.ab.symm,l.bc,l.be,l.bg]
  have mc : c ∈ B := by simp [B]
  have md : d ∉ B := by simp [B,l.ad.symm,l.cd.symm,l.de,l.dg]
  have me : e ∈ B := by simp [B]
  have mf : f ∉ B := by simp [B,l.af.symm,l.cf.symm,l.ef.symm,l.fg]
  have mg : g ∈ B := by simp [B]
  obtain ⟨F,_,_,h⟩ := fit222 (A:=R) cr.tree l (show In7 univ a b c d e f g from ⟨l,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _,mem_univ _⟩)
    h0 (okay cr.tree t0 ⟨ma,mb⟩)
    h1 (okay' cr.tree t1 ⟨mc,mb⟩)
    h2 (okay cr.tree t2 ⟨mc,md⟩)
    h3 (okay' cr.tree t3 ⟨me,md⟩)
    h4 (okay cr.tree t4 ⟨mc,mf⟩)
    h5 (okay' cr.tree t5 ⟨mg,mf⟩)
  obtain ⟨x,y,z,xy,yz⟩ := cr.mixed
  exact (h x (mem_univ _) y (mem_univ _) xy).2 (h y (mem_univ _) z (mem_univ _) yz).1

end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem orientpath_pppppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S x w r s t u v from
      ⟨⟨(wx).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,u5.nd.bc,u5.nd.bd,u5.nd.be,u5.nd.cd,u5.nd.ce,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q0)
      h3 (okay cr.tree t3 q1)
      h4 (okay cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orientpath_pppppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  exact killpath cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_ppppmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S x w r s t u v from
      ⟨⟨(wx).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,u5.nd.bc,u5.nd.bd,u5.nd.be,u5.nd.cd,u5.nd.ce,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q0)
      h3 (okay cr.tree t3 q1)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orientpath_ppppmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  exact killpath cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pppmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me
  exact killpath cr l (show In7 S x w v u t s r from
      ⟨⟨(wx).symm,((apart u5.me mx)).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q3)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q1)
      h5 (okay cr.tree t5 q0)

theorem orientpath_pppmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  exact killpath cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pppmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S x w r s t u v from
      ⟨⟨(wx).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,u5.nd.bc,u5.nd.bd,u5.nd.be,u5.nd.cd,u5.nd.ce,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q0)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orientpath_pppmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  exact killpath cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_ppmppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me
  exact killpath cr l (show In7 S x w v u t s r from
      ⟨⟨(wx).symm,((apart u5.me mx)).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q3)
      h3 (okay cr.tree t3 q2)
      h4 (okay cr.tree t4 q1)
      h5 (okay cr.tree t5 q0)

theorem orientpath_ppmppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.ma (u5.nd.ae).symm
  exact killpath cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q3)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q1)
      h4 (okay cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_ppmpmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S x w r s t u v from
      ⟨⟨(wx).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,u5.nd.bc,u5.nd.bd,u5.nd.be,u5.nd.cd,u5.nd.ce,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q0)
      h3 (okay cr.tree t3 q1)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orientpath_ppmpmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me
  exact killpath cr l (show In7 S x w v u t s r from
      ⟨⟨(wx).symm,((apart u5.me mx)).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q3)
      h3 (okay cr.tree t3 q2)
      h4 (okay' cr.tree t4 q1)
      h5 (okay' cr.tree t5 q0)

theorem orientpath_ppmmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S x w r s t u v from
      ⟨⟨(wx).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,u5.nd.bc,u5.nd.bd,u5.nd.be,u5.nd.cd,u5.nd.ce,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q0)
      h3 (okay' cr.tree t3 q1)
      h4 (okay cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orientpath_ppmmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S x w r s t u v from
      ⟨⟨(wx).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,u5.nd.bc,u5.nd.bd,u5.nd.be,u5.nd.cd,u5.nd.ce,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q0)
      h3 (okay' cr.tree t3 q1)
      h4 (okay cr.tree t4 q2)
      h5 (okay' cr.tree t5 q3)

theorem orientpath_ppmmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S x w r s t u v from
      ⟨⟨(wx).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,u5.nd.bc,u5.nd.bd,u5.nd.be,u5.nd.cd,u5.nd.ce,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q0)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orientpath_ppmmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.ma (u5.nd.ae).symm
  exact killpath cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q3)
      h2 (okay' cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pmpppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.ma
  exact killpath cr l (show In7 S v u t s r w x from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mw),(apart u5.mb mx),(apart u5.ma mw),(apart u5.ma mx),wx⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orientpath_pmpppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.ma (u5.nd.ae).symm
  exact killpath cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q3)
      h2 (okay cr.tree t2 q2)
      h3 (okay cr.tree t3 q1)
      h4 (okay cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pmppmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.md u5.ma (u5.nd.ad).symm
  obtain ⟨z,mz,_,_,z2,_,_⟩ := (cycleEdges cr.ori m u5.me).2
  by_cases zx : z = x
  · subst z
    exact killpath cr l (show In7 S t s r x v u w from
        ⟨⟨(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),u5.nd.ce,u5.nd.cd,(apart u5.mc mw),(u5.nd.ab).symm,(apart u5.mb mx),u5.nd.be,u5.nd.bd,(apart u5.mb mw),(apart u5.ma mx),u5.nd.ae,u5.nd.ad,(apart u5.ma mw),((apart u5.me mx)).symm,((apart u5.md mx)).symm,(wx).symm,(u5.nd.de).symm,(apart u5.me mw),(apart u5.md mw)⟩,
          (mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,m.1 mw⟩)
        h0 (okay cr.tree t0 q1)
        h1 (okay' cr.tree t1 q0)
        h2 (okay cr.tree t2 z1)
        h3 (okay cr.tree t3 z2)
        h4 (okay' cr.tree t4 q3)
        h5 (okay cr.tree t5 z0)
  · exact killpath cr l (show In7 S z v u t s r x from
      ⟨⟨((apart u5.me mz)).symm,((apart u5.md mz)).symm,((apart u5.mc mz)).symm,((apart u5.mb mz)).symm,((apart u5.ma mz)).symm,((Ne.symm zx)).symm,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mz,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z2)
      h1 (okay' cr.tree t1 q3)
      h2 (okay cr.tree t2 q2)
      h3 (okay cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay cr.tree t5 z1)

theorem orientpath_pmppmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma
  exact killpath cr l (show In7 S v u t s r w x from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mw),(apart u5.mb mx),(apart u5.ma mw),(apart u5.ma mx),wx⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay' cr.tree t4 z0)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pmpmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.me
  exact killpath cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orientpath_pmpmpm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  exact antipath cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem orientpath_pmpmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc u5.me u5.nd.ce
  obtain ⟨z,mz,_,_,z2,_,_⟩ := (cycleEdges (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma).2
  by_cases zx : z = x
  · subst z
    exact killpath cr l (show In7 S w t u v x r s from
        ⟨⟨((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,u5.nd.cd,u5.nd.ce,(apart u5.mc mx),(u5.nd.ac).symm,(u5.nd.bc).symm,u5.nd.de,(apart u5.md mx),(u5.nd.ad).symm,(u5.nd.bd).symm,(apart u5.me mx),(u5.nd.ae).symm,(u5.nd.be).symm,((apart u5.ma mx)).symm,((apart u5.mb mx)).symm,u5.nd.ab⟩,
          m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1⟩)
        h0 (okay cr.tree t0 z0)
        h1 (okay' cr.tree t1 q2)
        h2 (okay cr.tree t2 q3)
        h3 (okay' cr.tree t3 z1)
        h4 (okay' cr.tree t4 z2)
        h5 (okay cr.tree t5 q0)
  · exact killpath cr l (show In7 S x v u t s r z from
      ⟨⟨((apart u5.me mx)).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,(Ne.symm zx),(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mz),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mz),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mz),(u5.nd.ab).symm,(apart u5.mb mz),(apart u5.ma mz)⟩,
        m.1 mx,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mz⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay' cr.tree t1 q3)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay cr.tree t5 z2)

theorem orientpath_pmpmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.ma (u5.nd.ae).symm
  exact killpath cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q3)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pmmppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.me
  exact killpath cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orientpath_pmmppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  exact killpath cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pmmpmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.mc u5.me u5.nd.ce
  obtain ⟨z,mz,_,_,z2,_,_⟩ := (cycleEdges cr.ori m u5.ma).2
  by_cases zx : z = x
  · subst z
    exact killpath cr l (show In7 S s r x v u t w from
        ⟨⟨(u5.nd.ab).symm,(apart u5.mb mx),u5.nd.be,u5.nd.bd,u5.nd.bc,(apart u5.mb mw),(apart u5.ma mx),u5.nd.ae,u5.nd.ad,u5.nd.ac,(apart u5.ma mw),((apart u5.me mx)).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,(wx).symm,(u5.nd.de).symm,(u5.nd.ce).symm,(apart u5.me mw),(u5.nd.cd).symm,(apart u5.md mw),(apart u5.mc mw)⟩,
          (mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,m.1 mw⟩)
        h0 (okay cr.tree t0 q0)
        h1 (okay' cr.tree t1 z2)
        h2 (okay' cr.tree t2 z1)
        h3 (okay cr.tree t3 q3)
        h4 (okay' cr.tree t4 q2)
        h5 (okay cr.tree t5 z0)
  · exact killpath cr l (show In7 S z r s t u v x from
      ⟨⟨((apart u5.ma mz)).symm,((apart u5.mb mz)).symm,((apart u5.mc mz)).symm,((apart u5.md mz)).symm,((apart u5.me mz)).symm,((Ne.symm zx)).symm,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mz,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z2)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay cr.tree t5 z1)

theorem orientpath_pmmpmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  exact killpath cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pmmmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.ma
  exact killpath cr l (show In7 S v u t s r w x from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mw),(apart u5.mb mx),(apart u5.ma mw),(apart u5.ma mx),wx⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orientpath_pmmmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  exact killpath cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orientpath_pmmmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj f g) : False := by
  obtain ⟨r,s,t,u,v,w,x,u7,q0,q1,q2,q3,q4,q5⟩ := inp.p141 A S cr.ori cr.big
  exact killpath cr l u7
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay' cr.tree t4 q4)
      h5 (okay cr.tree t5 q5)

theorem orientpath_pmmmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.ma (u5.nd.ae).symm
  exact killpath cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q3)
      h2 (okay' cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

set_option maxHeartbeats 1000000 in
theorem forwardpath (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)  (t0 : T.Adj a b) : False := by
  rcases h1.turn with t1|t1 <;>
    rcases h2.turn with t2|t2 <;>
    rcases h3.turn with t3|t3 <;>
    rcases h4.turn with t4|t4 <;>
    rcases h5.turn with t5|t5
  · exact orientpath_pppppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pppppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pppmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pppmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pppmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pppmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_ppmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmpppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmpppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmpmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmpmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmpmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmpmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orientpath_pmmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem donepath (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T f g)  : False := by
  rcases h0.turn with t0|t0
  · exact forwardpath inp cr l h0 h1 h2 h3 h4 h5 t0
  exact forwardpath inp (reverseCritical cr) l h0.dual h1.dual h2.dual h3.dual h4.dual h5.dual t0

end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem orient411_pppppp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj d e) (_t4 : T.Adj e f) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_pppppm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj d e) (_t4 : T.Adj e f) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_ppppmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj d e) (_t4 : T.Adj f e) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_ppppmm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj d e) (_t4 : T.Adj f e) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_pppmpp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj e d) (_t4 : T.Adj e f) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_pppmpm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj e d) (_t4 : T.Adj e f) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_pppmmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj e d) (_t4 : T.Adj f e) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_pppmmm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (_t3 : T.Adj e d) (_t4 : T.Adj f e) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t2 u2
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_ppmppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj b g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,z0,z1,wx⟩ := (cycleEdges cr.ori m u5.me).2
  exact kill411 cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q3)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q1)
      h4 (okay cr.tree t4 q0)
      h5 (okay cr.tree t5 z1)

theorem orient411_ppmppm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g b) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := forkFive A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.mc
  exact kill411 cr l (show In7 S u r s t w x v from
      ⟨⟨(u5.nd.ad).symm,(u5.nd.bd).symm,(u5.nd.cd).symm,(apart u5.md mw),(apart u5.md mx),u5.nd.de,u5.nd.ab,u5.nd.ac,(apart u5.ma mw),(apart u5.ma mx),u5.nd.ae,u5.nd.bc,(apart u5.mb mw),(apart u5.mb mx),u5.nd.be,(apart u5.mc mw),(apart u5.mc mx),u5.nd.ce,wx,((apart u5.me mw)).symm,((apart u5.me mx)).symm⟩,
        (mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 q2)
      h1 (okay cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 z0)
      h4 (okay cr.tree t4 z1)
      h5 (okay' cr.tree t5 q3)

theorem orient411_ppmpmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj b g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md u5.ma (u5.nd.ad).symm
  exact kill411 cr l (show In7 S w u t s r x v from
      ⟨⟨((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,((apart u5.me mw)).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),u5.nd.de,(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),u5.nd.ce,(u5.nd.ab).symm,(apart u5.mb mx),u5.nd.be,(apart u5.ma mx),u5.nd.ae,((apart u5.me mx)).symm⟩,
        m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q2)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay' cr.tree t4 z1)
      h5 (okay cr.tree t5 q3)

theorem orient411_ppmpmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g b) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mb u5.me u5.nd.be
  exact kill411 cr l (show In7 S w s t u v x r from
      ⟨⟨((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,((apart u5.ma mw)).symm,u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),(u5.nd.ab).symm,u5.nd.cd,u5.nd.ce,(apart u5.mc mx),(u5.nd.ac).symm,u5.nd.de,(apart u5.md mx),(u5.nd.ad).symm,(apart u5.me mx),(u5.nd.ae).symm,((apart u5.ma mx)).symm⟩,
        m.1 mw,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay' cr.tree t4 z1)
      h5 (okay' cr.tree t5 q0)

theorem orient411_ppmmpp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (_t2 : T.Adj d c) (t3 : T.Adj e d) (_t4 : T.Adj e f) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t3 u3
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_ppmmpm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (_t2 : T.Adj d c) (t3 : T.Adj e d) (_t4 : T.Adj e f) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t3 u3
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_ppmmmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (_t2 : T.Adj d c) (t3 : T.Adj e d) (_t4 : T.Adj f e) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t3 u3
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_ppmmmm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj b c) (_t2 : T.Adj d c) (t3 : T.Adj e d) (_t4 : T.Adj f e) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t3 u3
  · exact cr.tree.1 _ _ t1 u1

theorem orient411_pmpppp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (_t2 : T.Adj c d) (t3 : T.Adj d e) (_t4 : T.Adj e f) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t3 u3

theorem orient411_pmpppm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (_t2 : T.Adj c d) (t3 : T.Adj d e) (_t4 : T.Adj e f) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t3 u3

theorem orient411_pmppmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (_t2 : T.Adj c d) (t3 : T.Adj d e) (_t4 : T.Adj f e) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t3 u3

theorem orient411_pmppmm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (_t2 : T.Adj c d) (t3 : T.Adj d e) (_t4 : T.Adj f e) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t3 u3

theorem orient411_pmpmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj b g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,z0,z1,wx⟩ := (cycleEdges cr.ori m u5.ma).2
  exact kill411 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay cr.tree t5 z1)

theorem orient411_pmpmpm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g b) : False := by
  exact anti411 cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem orient411_pmpmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj b g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mb u5.me u5.nd.be
  exact kill411 cr l (show In7 S w s t u v x r from
      ⟨⟨((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,((apart u5.ma mw)).symm,u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),(u5.nd.ab).symm,u5.nd.cd,u5.nd.ce,(apart u5.mc mx),(u5.nd.ac).symm,u5.nd.de,(apart u5.md mx),(u5.nd.ad).symm,(apart u5.me mx),(u5.nd.ae).symm,((apart u5.ma mx)).symm⟩,
        m.1 mw,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay' cr.tree t4 z1)
      h5 (okay cr.tree t5 q0)

theorem orient411_pmpmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g b) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md u5.ma (u5.nd.ad).symm
  exact kill411 cr l (show In7 S w u t s r x v from
      ⟨⟨((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,((apart u5.me mw)).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),u5.nd.de,(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),u5.nd.ce,(u5.nd.ab).symm,(apart u5.mb mx),u5.nd.be,(apart u5.ma mx),u5.nd.ae,((apart u5.me mx)).symm⟩,
        m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay' cr.tree t4 z1)
      h5 (okay' cr.tree t5 q3)

theorem orient411_pmmppp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj d e) (_t4 : T.Adj e f) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

theorem orient411_pmmppm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj d e) (_t4 : T.Adj e f) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

theorem orient411_pmmpmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj d e) (_t4 : T.Adj f e) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

theorem orient411_pmmpmm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj d e) (_t4 : T.Adj f e) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

theorem orient411_pmmmpp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj e d) (_t4 : T.Adj e f) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

theorem orient411_pmmmpm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj e d) (_t4 : T.Adj e f) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

theorem orient411_pmmmmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj e d) (_t4 : T.Adj f e) (_t5 : T.Adj b g) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

theorem orient411_pmmmmm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)
    (_t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (_t3 : T.Adj e d) (_t4 : T.Adj f e) (_t5 : T.Adj g b) : False := by
  rcases alt411 cr l h0 h1 h2 h3 h4 h5 with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩
  · exact cr.tree.1 _ _ t1 u1
  · exact cr.tree.1 _ _ t2 u2

set_option maxHeartbeats 1000000 in
theorem forward411 (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)  (t0 : T.Adj a b) : False := by
  rcases h1.turn with t1|t1 <;>
    rcases h2.turn with t2|t2 <;>
    rcases h3.turn with t3|t3 <;>
    rcases h4.turn with t4|t4 <;>
    rcases h5.turn with t5|t5
  · exact orient411_pppppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pppppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pppmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pppmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pppmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pppmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_ppmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmpppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmpppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmpmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmpmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmpmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmpmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient411_pmmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem done411 (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T b g)  : False := by
  rcases h0.turn with t0|t0
  · exact forward411 inp cr l h0 h1 h2 h3 h4 h5 t0
  exact forward411 inp (reverseCritical cr) l h0.dual h1.dual h2.dual h3.dual h4.dual h5.dual t0

end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem orient321_pppppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.me u5.mc (u5.nd.ce).symm
  exact kill321 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_pppppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_ppppmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md
  exact kill321 cr l (show In7 S x w u t s r v from
      ⟨⟨(wx).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.me mx)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.me mw)).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,u5.nd.de,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.ce,(u5.nd.ab).symm,u5.nd.be,u5.nd.ae⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q2)
      h3 (okay cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay cr.tree t5 q3)

theorem orient321_ppppmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pppmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.me u5.mc (u5.nd.ce).symm
  exact kill321 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_pppmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pppmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md
  exact kill321 cr l (show In7 S x w u t s r v from
      ⟨⟨(wx).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.me mx)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.me mw)).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,u5.nd.de,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.ce,(u5.nd.ab).symm,u5.nd.be,u5.nd.ae⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay cr.tree t5 q3)

theorem orient321_pppmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_ppmppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.me u5.mc (u5.nd.ce).symm
  exact kill321 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_ppmppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.md (u5.nd.de).symm
  exact kill321 cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q3)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q1)
      h4 (okay cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orient321_ppmpmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mb
  exact kill321 cr l (show In7 S x w s t u v r from
      ⟨⟨(wx).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.ma mx)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.ma mw)).symm,u5.nd.bc,u5.nd.bd,u5.nd.be,(u5.nd.ab).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ac).symm,u5.nd.de,(u5.nd.ad).symm,(u5.nd.ae).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay cr.tree t5 q0)

theorem orient321_ppmpmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.mc (u5.nd.ce).symm
  exact kill321 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay' cr.tree t4 z0)
      h5 (okay' cr.tree t5 z1)

theorem orient321_ppmmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.me u5.mc (u5.nd.ce).symm
  exact kill321 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_ppmmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_ppmmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md
  exact kill321 cr l (show In7 S x w u t s r v from
      ⟨⟨(wx).symm,((apart u5.md mx)).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.me mx)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.me mw)).symm,(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,u5.nd.de,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.ce,(u5.nd.ab).symm,u5.nd.be,u5.nd.ae⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay cr.tree t5 q3)

theorem orient321_ppmmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.md (u5.nd.de).symm
  exact kill321 cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay cr.tree t1 q3)
      h2 (okay' cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmpppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.ma u5.mc u5.nd.ac
  exact kill321 cr l (show In7 S v u t s r w x from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mw),(apart u5.mb mx),(apart u5.ma mw),(apart u5.ma mx),wx⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_pmpppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.md (u5.nd.de).symm
  exact kill321 cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q3)
      h2 (okay cr.tree t2 q2)
      h3 (okay cr.tree t3 q1)
      h4 (okay cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmppmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  exact bend321 (reverseCritical cr) l h0.dual h1.dual h2.dual h3.dual h4.dual h5.dual t0 t1 t2 t3 t4 t5

theorem orient321_pmppmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mc u5.nd.ac
  exact kill321 cr l (show In7 S v u t s r w x from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mw),(apart u5.mb mx),(apart u5.ma mw),(apart u5.ma mx),wx⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay' cr.tree t4 z0)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmpmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.me u5.mc (u5.nd.ce).symm
  exact kill321 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_pmpmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmpmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.me u5.nd.ae
  obtain ⟨_,_,z,mz,_,z2,_⟩ := (cycleEdges cr.ori m u5.mc).2
  by_cases zx : z = x
  · subst z
    exact kill321 cr l (show In7 S v u t s r w x from
        ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mw),(apart u5.mb mx),(apart u5.ma mw),(apart u5.ma mx),wx⟩,
          (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mw,m.1 mx⟩)
        h0 (okay cr.tree t0 q3)
        h1 (okay' cr.tree t1 q2)
        h2 (okay cr.tree t2 q1)
        h3 (okay' cr.tree t3 q0)
        h4 (okay' cr.tree t4 z0)
        h5 (okay cr.tree t5 z2)
  · exact kill321 cr l (show In7 S r s t u v x z from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),(apart u5.ma mz),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),(apart u5.mb mz),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),(apart u5.mc mz),u5.nd.de,(apart u5.md mx),(apart u5.md mz),(apart u5.me mx),(apart u5.me mz),(Ne.symm zx)⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx,m.1 mz⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay' cr.tree t4 z1)
      h5 (okay cr.tree t5 z2)

theorem orient321_pmpmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.md (u5.nd.de).symm
  exact kill321 cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q3)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmmppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.me u5.mc (u5.nd.ce).symm
  exact kill321 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_pmmppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmmpmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := forkFive (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md u5.mc (u5.nd.cd).symm
  exact kill321 cr l (show In7 S w u r s t x v from
      ⟨⟨((apart u5.md mw)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,wx,((apart u5.me mw)).symm,(u5.nd.ad).symm,(u5.nd.bd).symm,(u5.nd.cd).symm,(apart u5.md mx),u5.nd.de,u5.nd.ab,u5.nd.ac,(apart u5.ma mx),u5.nd.ae,u5.nd.bc,(apart u5.mb mx),u5.nd.be,(apart u5.mc mx),u5.nd.ce,((apart u5.me mx)).symm⟩,
        m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,m.1 mx,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q2)
      h2 (okay' cr.tree t2 q0)
      h3 (okay cr.tree t3 q1)
      h4 (okay' cr.tree t4 z1)
      h5 (okay cr.tree t5 q3)

theorem orient321_pmmpmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q2)
      h4 (okay' cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmmmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj c g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.ma u5.mc u5.nd.ac
  exact kill321 cr l (show In7 S v u t s r w x from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mw),(apart u5.mb mx),(apart u5.ma mw),(apart u5.ma mx),wx⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient321_pmmmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj e f) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.ma u5.mb u5.nd.ab
  exact kill321 cr l (show In7 S w r s t u v x from
      ⟨⟨((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,wx,u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mx),u5.nd.de,(apart u5.md mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q2)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient321_pmmmmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj c g) : False := by
  exact direct321 cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem orient321_pmmmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f e) (t5 : T.Adj g c) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.me u5.md (u5.nd.de).symm
  exact kill321 cr l (show In7 S w v u t s r x from
      ⟨⟨((apart u5.me mw)).symm,((apart u5.md mw)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,wx,(u5.nd.de).symm,(u5.nd.ce).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(apart u5.me mx),(u5.nd.cd).symm,(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.md mx),(u5.nd.bc).symm,(u5.nd.ac).symm,(apart u5.mc mx),(u5.nd.ab).symm,(apart u5.mb mx),(apart u5.ma mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q3)
      h2 (okay' cr.tree t2 q2)
      h3 (okay' cr.tree t3 q1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay' cr.tree t5 z1)

set_option maxHeartbeats 1000000 in
theorem forward321 (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)  (t0 : T.Adj a b) : False := by
  rcases h1.turn with t1|t1 <;>
    rcases h2.turn with t2|t2 <;>
    rcases h3.turn with t3|t3 <;>
    rcases h4.turn with t4|t4 <;>
    rcases h5.turn with t5|t5
  · exact orient321_pppppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pppppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pppmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pppmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pppmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pppmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_ppmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmpppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmpppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmpmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmpmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmpmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmpmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient321_pmmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem done321 (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T e f) (h5 : Edge T c g)  : False := by
  rcases h0.turn with t0|t0
  · exact forward321 inp cr l h0 h1 h2 h3 h4 h5 t0
  exact forward321 inp (reverseCritical cr) l h0.dual h1.dual h2.dual h3.dual h4.dual h5.dual t0

end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem orient222_pppppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_pppppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay cr.tree t4 q2)
      h5 (okay' cr.tree t5 q3)

theorem orient222_ppppmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_ppppmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t u v s r from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,u5.nd.cd,u5.nd.ce,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.de,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay' cr.tree t4 q1)
      h5 (okay' cr.tree t5 q0)

theorem orient222_pppmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t u v s r from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,u5.nd.cd,u5.nd.ce,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.de,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay cr.tree t4 q1)
      h5 (okay cr.tree t5 q0)

theorem orient222_pppmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay cr.tree t4 q2)
      h5 (okay' cr.tree t5 q3)

theorem orient222_pppmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_pppmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t u v s r from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,u5.nd.cd,u5.nd.ce,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.de,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay' cr.tree t4 q1)
      h5 (okay' cr.tree t5 q0)

theorem orient222_ppmppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t u v s r from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,u5.nd.cd,u5.nd.ce,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.de,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay cr.tree t4 q1)
      h5 (okay cr.tree t5 q0)

theorem orient222_ppmppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t u v s r from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,u5.nd.cd,u5.nd.ce,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.de,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay cr.tree t4 q1)
      h5 (okay' cr.tree t5 q0)

theorem orient222_ppmpmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay cr.tree t3 q0)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_ppmpmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t u v s r from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.mc mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,u5.nd.cd,u5.nd.ce,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.de,(u5.nd.bd).symm,(u5.nd.ad).symm,(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.ab).symm⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay' cr.tree t4 q1)
      h5 (okay' cr.tree t5 q0)

theorem orient222_ppmmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p4 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_ppmmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay cr.tree t4 q2)
      h5 (okay' cr.tree t5 q3)

theorem orient222_ppmmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_ppmmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj b c) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p22 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S x w t s r u v from
      ⟨⟨(wx).symm,((apart u5.mc mx)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,((apart u5.mc mw)).symm,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.md mw)).symm,((apart u5.me mw)).symm,(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,u5.nd.ce,(u5.nd.ab).symm,u5.nd.bd,u5.nd.be,u5.nd.ad,u5.nd.ae,u5.nd.de⟩,
        m.1 mx,m.1 mw,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 z1)
      h1 (okay cr.tree t1 z0)
      h2 (okay' cr.tree t2 q1)
      h3 (okay' cr.tree t3 q0)
      h4 (okay' cr.tree t4 q2)
      h5 (okay' cr.tree t5 q3)

theorem orient222_pmpppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.mc
  exact kill222 cr l (show In7 S v u t w x s r from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.cd).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.bc).symm,(u5.nd.ac).symm,wx,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,(u5.nd.ab).symm⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 z0)
      h3 (okay cr.tree t3 z1)
      h4 (okay cr.tree t4 q1)
      h5 (okay cr.tree t5 q0)

theorem orient222_pmpppm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.mc
  exact kill222 cr l (show In7 S r s t w x u v from
      ⟨⟨u5.nd.ab,u5.nd.ac,(apart u5.ma mw),(apart u5.ma mx),u5.nd.ad,u5.nd.ae,u5.nd.bc,(apart u5.mb mw),(apart u5.mb mx),u5.nd.bd,u5.nd.be,(apart u5.mc mw),(apart u5.mc mx),u5.nd.cd,u5.nd.ce,wx,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,u5.nd.de⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 z0)
      h3 (okay cr.tree t3 z1)
      h4 (okay cr.tree t4 q2)
      h5 (okay' cr.tree t5 q3)

theorem orient222_pmppmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.mc
  exact kill222 cr l (show In7 S r s t w x u v from
      ⟨⟨u5.nd.ab,u5.nd.ac,(apart u5.ma mw),(apart u5.ma mx),u5.nd.ad,u5.nd.ae,u5.nd.bc,(apart u5.mb mw),(apart u5.mb mx),u5.nd.bd,u5.nd.be,(apart u5.mc mw),(apart u5.mc mx),u5.nd.cd,u5.nd.ce,wx,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,u5.nd.de⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 z0)
      h3 (okay cr.tree t3 z1)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_pmppmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.mc
  exact kill222 cr l (show In7 S v u t w x s r from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.cd).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.bc).symm,(u5.nd.ac).symm,wx,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,(u5.nd.ab).symm⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 z0)
      h3 (okay cr.tree t3 z1)
      h4 (okay' cr.tree t4 q1)
      h5 (okay' cr.tree t5 q0)

theorem orient222_pmpmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.mc
  exact kill222 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient222_pmpmpm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  exact anti222 cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem orient222_pmpmmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := forkFive (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md u5.me u5.nd.de
  exact kill222 cr l (show In7 S w u r v x s t from
      ⟨⟨((apart u5.md mw)).symm,((apart u5.ma mw)).symm,((apart u5.me mw)).symm,wx,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,(u5.nd.ad).symm,u5.nd.de,(apart u5.md mx),(u5.nd.bd).symm,(u5.nd.cd).symm,u5.nd.ae,(apart u5.ma mx),u5.nd.ab,u5.nd.ac,(apart u5.me mx),(u5.nd.be).symm,(u5.nd.ce).symm,((apart u5.mb mx)).symm,((apart u5.mc mx)).symm,u5.nd.bc⟩,
        m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.me).1,m.1 mx,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q2)
      h2 (okay cr.tree t2 q3)
      h3 (okay' cr.tree t3 z1)
      h4 (okay' cr.tree t4 q0)
      h5 (okay cr.tree t5 q1)

theorem orient222_pmpmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj c d) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay cr.tree t2 q2)
      h3 (okay' cr.tree t3 q3)
      h4 (okay' cr.tree t4 z0)
      h5 (okay' cr.tree t5 z1)

theorem orient222_pmmppp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps cr.ori m u5.mc
  exact kill222 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay cr.tree t4 z0)
      h5 (okay cr.tree t5 z1)

theorem orient222_pmmppm (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := forkFive (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.md u5.me u5.nd.de
  exact kill222 cr l (show In7 S w u r s t v x from
      ⟨⟨((apart u5.md mw)).symm,((apart u5.ma mw)).symm,((apart u5.mb mw)).symm,((apart u5.mc mw)).symm,((apart u5.me mw)).symm,wx,(u5.nd.ad).symm,(u5.nd.bd).symm,(u5.nd.cd).symm,u5.nd.de,(apart u5.md mx),u5.nd.ab,u5.nd.ac,u5.nd.ae,(apart u5.ma mx),u5.nd.bc,u5.nd.be,(apart u5.mb mx),u5.nd.ce,(apart u5.mc mx),(apart u5.me mx)⟩,
        m.1 mw,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 z0)
      h1 (okay' cr.tree t1 q2)
      h2 (okay' cr.tree t2 q0)
      h3 (okay cr.tree t3 q1)
      h4 (okay cr.tree t4 q3)
      h5 (okay' cr.tree t5 z1)

theorem orient222_pmmpmp (_inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := forkFive A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := pairOut cr.ori m u5.md u5.me u5.nd.de
  exact kill222 cr l (show In7 S t s r u w v x from
      ⟨⟨(u5.nd.bc).symm,(u5.nd.ac).symm,u5.nd.cd,(apart u5.mc mw),u5.nd.ce,(apart u5.mc mx),(u5.nd.ab).symm,u5.nd.bd,(apart u5.mb mw),u5.nd.be,(apart u5.mb mx),u5.nd.ad,(apart u5.ma mw),u5.nd.ae,(apart u5.ma mx),(apart u5.md mw),u5.nd.de,(apart u5.md mx),((apart u5.me mw)).symm,wx,(apart u5.me mx)⟩,
        (mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.md).1,m.1 mw,(mem_sdiff.mp u5.me).1,m.1 mx⟩)
      h0 (okay cr.tree t0 q1)
      h1 (okay' cr.tree t1 q0)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 z0)
      h4 (okay' cr.tree t4 q3)
      h5 (okay cr.tree t5 z1)

theorem orient222_pmmpmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj d e) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S r s t u v w x from
      ⟨⟨u5.nd.ab,u5.nd.ac,u5.nd.ad,u5.nd.ae,(apart u5.ma mw),(apart u5.ma mx),u5.nd.bc,u5.nd.bd,u5.nd.be,(apart u5.mb mw),(apart u5.mb mx),u5.nd.cd,u5.nd.ce,(apart u5.mc mw),(apart u5.mc mx),u5.nd.de,(apart u5.md mw),(apart u5.md mx),(apart u5.me mw),(apart u5.me mx),wx⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1,m.1 mw,m.1 mx⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay' cr.tree t2 q2)
      h3 (okay cr.tree t3 q3)
      h4 (okay' cr.tree t4 z0)
      h5 (okay' cr.tree t5 z1)

theorem orient222_pmmmpp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p211 (flip A) (S \ Y) (fun i j => cr.ori j i) (fun p => h p.rev)
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S v u t w x s r from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.cd).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.bc).symm,(u5.nd.ac).symm,wx,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,(u5.nd.ab).symm⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay' cr.tree t2 z0)
      h3 (okay' cr.tree t3 z1)
      h4 (okay cr.tree t4 q1)
      h5 (okay cr.tree t5 q0)

theorem orient222_pmmmpm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj c f) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.ap5 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S r s t w x u v from
      ⟨⟨u5.nd.ab,u5.nd.ac,(apart u5.ma mw),(apart u5.ma mx),u5.nd.ad,u5.nd.ae,u5.nd.bc,(apart u5.mb mw),(apart u5.mb mx),u5.nd.bd,u5.nd.be,(apart u5.mc mw),(apart u5.mc mx),u5.nd.cd,u5.nd.ce,wx,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,u5.nd.de⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay' cr.tree t2 z0)
      h3 (okay' cr.tree t3 z1)
      h4 (okay cr.tree t4 q2)
      h5 (okay' cr.tree t5 q3)

theorem orient222_pmmmmp (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj f g) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p121 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S r s t w x u v from
      ⟨⟨u5.nd.ab,u5.nd.ac,(apart u5.ma mw),(apart u5.ma mx),u5.nd.ad,u5.nd.ae,u5.nd.bc,(apart u5.mb mw),(apart u5.mb mx),u5.nd.bd,u5.nd.be,(apart u5.mc mw),(apart u5.mc mx),u5.nd.cd,u5.nd.ce,wx,((apart u5.md mw)).symm,((apart u5.me mw)).symm,((apart u5.md mx)).symm,((apart u5.me mx)).symm,u5.nd.de⟩,
        (mem_sdiff.mp u5.ma).1,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.me).1⟩)
      h0 (okay cr.tree t0 q0)
      h1 (okay' cr.tree t1 q1)
      h2 (okay' cr.tree t2 z0)
      h3 (okay' cr.tree t3 z1)
      h4 (okay' cr.tree t4 q2)
      h5 (okay cr.tree t5 q3)

theorem orient222_pmmmmm (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)
    (t0 : T.Adj a b) (t1 : T.Adj c b) (t2 : T.Adj d c) (t3 : T.Adj e d) (t4 : T.Adj f c) (t5 : T.Adj g f) : False := by
  obtain ⟨Y,m⟩ := maximum A S
  have h := large cr m
  obtain ⟨r,s,t,u,v,u5,q0,q1,q2,q3⟩ := inp.p31 A (S \ Y) cr.ori h
  obtain ⟨w,mw,x,mx,wx,z0,z1⟩ := twoSteps (A:=flip A) (fun i j => cr.ori j i) (m.reverse cr.ori) u5.mc
  exact kill222 cr l (show In7 S v u t w x s r from
      ⟨⟨(u5.nd.de).symm,(u5.nd.ce).symm,(apart u5.me mw),(apart u5.me mx),(u5.nd.be).symm,(u5.nd.ae).symm,(u5.nd.cd).symm,(apart u5.md mw),(apart u5.md mx),(u5.nd.bd).symm,(u5.nd.ad).symm,(apart u5.mc mw),(apart u5.mc mx),(u5.nd.bc).symm,(u5.nd.ac).symm,wx,((apart u5.mb mw)).symm,((apart u5.ma mw)).symm,((apart u5.mb mx)).symm,((apart u5.ma mx)).symm,(u5.nd.ab).symm⟩,
        (mem_sdiff.mp u5.me).1,(mem_sdiff.mp u5.md).1,(mem_sdiff.mp u5.mc).1,m.1 mw,m.1 mx,(mem_sdiff.mp u5.mb).1,(mem_sdiff.mp u5.ma).1⟩)
      h0 (okay cr.tree t0 q3)
      h1 (okay' cr.tree t1 q2)
      h2 (okay' cr.tree t2 z0)
      h3 (okay' cr.tree t3 z1)
      h4 (okay' cr.tree t4 q1)
      h5 (okay' cr.tree t5 q0)

set_option maxHeartbeats 1000000 in
theorem forward222 (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)  (t0 : T.Adj a b) : False := by
  rcases h1.turn with t1|t1 <;>
    rcases h2.turn with t2|t2 <;>
    rcases h3.turn with t3|t3 <;>
    rcases h4.turn with t4|t4 <;>
    rcases h5.turn with t5|t5
  · exact orient222_pppppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pppppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pppmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pppmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pppmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pppmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_ppmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmpppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmpppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmppmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmppmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmpmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmpmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmpmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmpmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmppp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmppm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmpmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmpmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmmpp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmmpm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmmmp inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5
  · exact orient222_pmmmmm inp cr l h0 h1 h2 h3 h4 h5 t0 t1 t2 t3 t4 t5

theorem done222 (inp : Inputs) (cr : Critical A T S) (l : D7 a b c d e f g)
    (h0 : Edge T a b) (h1 : Edge T b c) (h2 : Edge T c d) (h3 : Edge T d e) (h4 : Edge T c f) (h5 : Edge T f g)  : False := by
  rcases h0.turn with t0|t0
  · exact forward222 inp cr l h0 h1 h2 h3 h4 h5 t0
  exact forward222 inp (reverseCritical cr) l h0.dual h1.dual h2.dual h3.dual h4.dual h5.dual t0

end BurrSeven
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S X Y : Finset V}
  {T : Digraph (Fin 7)} {a b c d e f g : Fin 7}


theorem close7 (inp : Inputs) (cr : Critical A T S) : False :=
  classify cr
    (fun _ _ _ _ _ _ _ => donepath inp cr)
    (fun _ _ _ _ _ _ _ => done411 inp cr)
    (fun _ _ _ _ _ _ _ => done321 inp cr)
    (fun _ _ _ _ _ _ _ => done222 inp cr)

theorem upToSeven (inp : Inputs) {j : ℕ} {U : Digraph (Fin j)}
    (cr : Critical A U S) (le : j ≤ 7) : False := by
  by_cases h : j ≤ 6
  · exact noSmall cr h
  have : j = 7 := by omega
  subst j
  exact close7 inp cr

/-- Conditional on the seven path statements in Inputs, the original
Burr bound holds for all orders from two through seven. -/
theorem burrThroughSeven (inp : Inputs) (k : ℕ) (hk : 2 ≤ k) (small : k ≤ 7)
    (V : Type) [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T) : ContainsSubdigraph D T := by
  by_contra miss
  have fk := failed (n:=0) hk hc tree miss (.inl rfl) (fun _ _ _ _ _ _ => Nat.zero_le _)
  have bad : ∃ j, Fails 0 j := ⟨k,fk⟩
  have bound := (Nat.find_min' bad fk).trans small
  let j := Nat.find bad
  obtain ⟨two,W,inst,R,U,o,tree,span,sep,big,no⟩ := Nat.find_spec bad
  let D₁ : Digraph W := ⟨R⟩
  have notin : ¬ ContainsSubdigraph D₁ U := by
    rintro ⟨f,inj,a⟩
    exact no ⟨f,fun _ _ => mem_univ _,inj.injOn,fun x _ y _ => a x y⟩
  obtain ⟨size,mix,long⟩ := residual two D₁ (high o two big) tree notin
  let F := univ.powerset.filter fun B => ¬Paint R B (2*j-3)
  have mem : univ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),big⟩
  obtain ⟨B,ok,minim⟩ := exists_min_image F Finset.card ⟨_,mem⟩
  refine upToSeven inp (A:=R) (U:=U) (S:=B) ⟨o,tree,size,mix,long,(mem_filter.mp ok).2,?_,
    lower_of_min o tree span sep (fun _ => Nat.find_min bad) B,?_⟩ bound
  · intro x hx
    by_contra h
    exact (card_lt_card (erase_ssubset hx)).not_ge (minim _
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩))
  rintro ⟨f,_,a⟩
  exact no ⟨f,fun _ _ => mem_univ _,a⟩

end BurrSeven
end

section
/-!
# CL-BURR-R14: the antidirected path on five vertices in every 6-chromatic oriented graph

`ap5_of_degree`: a nonempty finite oriented graph of minimum degree at least five contains
`r → s ← t → u ← v`. `ap5` is the chromatic consequence, with the exact shape of the field
`BurrSeven.Inputs.ap5`. No Brooks, no Gallai, no external preprint.
-/

namespace CLBurr
open Finset
open scoped Classical

variable {V : Type} {A : V → V → Prop} {B S : Finset V}

structure AP (A : V → V → Prop) (S : Finset V) (r s t u v : V) : Prop where
  nodup : [r, s, t, u, v].Nodup
  mr : r ∈ S
  ms : s ∈ S
  mt : t ∈ S
  mu : u ∈ S
  mv : v ∈ S
  rs : A r s
  ts : A t s
  tu : A t u
  vu : A v u

theorem ap5_of_degree (o : ∀ x y, A x y → ¬ A y x) (ne : B.Nonempty)
    (deg : ∀ x ∈ B, 5 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card) :
    ∃ r s t u v, AP A B r s t u v := by
  by_contra no
  have irr : ∀ x y, A x y → x ≠ y := by
    rintro x y h rfl
    exact o _ _ h h
  have mk : ∀ a b c d e, a ∈ B → b ∈ B → c ∈ B → d ∈ B → e ∈ B →
      a ≠ c → a ≠ d → a ≠ e → b ≠ d → b ≠ e → c ≠ e →
      A a b → A c b → A c d → A e d → False := by
    intro a b c d e ha hb hc hd he ac ad ae bd be ce h1 h2 h3 h4
    refine no ⟨a, b, c, d, e, ⟨?_, ha, hb, hc, hd, he, h1, h2, h3, h4⟩⟩
    simp [irr _ _ h1, (irr _ _ h2).symm, irr _ _ h3, (irr _ _ h4).symm, ac, ad, ae, bd, be, ce]
  set H := B.filter (fun v => 3 ≤ (B.filter (fun y => A y v)).card) with hH
  set L := B.filter (fun v => ¬ 3 ≤ (B.filter (fun y => A y v)).card) with hL
  have few : ∀ c ∈ B, (H.filter (A c)).card ≤ 1 := by
    intro c hc
    by_contra two
    obtain ⟨b, hb, d, hd, bd⟩ := one_lt_card.mp (Nat.lt_of_not_le two)
    have key : ∀ b d, b ∈ H → d ∈ H → A c b → A c d → b ≠ d → ¬ A b d → False := by
      intro b d hb hd cb cd bd nbd
      obtain ⟨bB, b3⟩ := mem_filter.mp hb
      obtain ⟨dB, d3⟩ := mem_filter.mp hd
      have E : (((B.filter (fun y => A y b)).erase c).erase d).Nonempty := by
        rw [← card_pos]
        have h1 := pred_card_le_card_erase (s := B.filter (fun y => A y b)) (a := c)
        have h2 := pred_card_le_card_erase (s := (B.filter (fun y => A y b)).erase c) (a := d)
        omega
      obtain ⟨a, ha⟩ := E
      obtain ⟨ad, ha⟩ := mem_erase.mp ha
      obtain ⟨ac, ha⟩ := mem_erase.mp ha
      obtain ⟨aB, ab⟩ := mem_filter.mp ha
      have nb : b ∉ (B.filter (fun y => A y d)).erase c := by
        intro h
        exact nbd (mem_filter.mp (mem_erase.mp h).2).2
      have F : (((B.filter (fun y => A y d)).erase c).erase a).Nonempty := by
        rw [← card_pos]
        have h1 := pred_card_le_card_erase (s := B.filter (fun y => A y d)) (a := c)
        have h2 := pred_card_le_card_erase (s := (B.filter (fun y => A y d)).erase c) (a := a)
        omega
      obtain ⟨e, he⟩ := F
      obtain ⟨ea, he⟩ := mem_erase.mp he
      have eb : e ≠ b := fun h => nb (h ▸ he)
      obtain ⟨ec, he⟩ := mem_erase.mp he
      obtain ⟨eB, ed⟩ := mem_filter.mp he
      exact mk a b c d e aB bB (hc) dB eB ac ad ea.symm bd eb.symm ec.symm ab cb cd ed
    obtain ⟨bH, cb⟩ := mem_filter.mp hb
    obtain ⟨dH, cd⟩ := mem_filter.mp hd
    by_cases h : A b d
    · exact key d b dH bH cd cb bd.symm (o _ _ h)
    · exact key b d bH dH cb cd bd h
  have split : ∀ x, (B.filter (A x)).card = (H.filter (A x)).card + (L.filter (A x)).card := by
    intro x
    have := card_filter_add_card_filter_not (s := B.filter (A x))
      (fun v => 3 ≤ (B.filter (fun y => A y v)).card)
    rw [hH, hL, filter_comm, filter_comm (s := B) (p := fun v => ¬ 3 ≤ (B.filter (fun y => A y v)).card)]
    omega
  have lowin : ∀ v ∈ L, (B.filter (fun y => A y v)).card ≤ 2 := by
    intro v hv
    have := (mem_filter.mp hv).2
    omega
  have subin : ∀ v, L.filter (fun y => A y v) ⊆ B.filter (fun y => A y v) := by
    intro v
    exact filter_subset_filter _ (filter_subset _ _)
  have lowout : ∀ v ∈ L, 2 ≤ (L.filter (A v)).card := by
    intro v hv
    have vB := (mem_filter.mp hv).1
    have := deg v vB
    have := lowin v hv
    have := few v vB
    have := split v
    omega
  have count : ∑ v ∈ L, (L.filter (A v)).card = ∑ v ∈ L, (L.filter (fun y => A y v)).card := by
    simp only [card_filter]
    exact sum_comm
  have Lne : L.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro empty
    have HB : H = B := by
      apply filter_true_of_mem
      intro v vB
      by_contra h
      have : v ∈ L := mem_filter.mpr ⟨vB, h⟩
      rw [empty] at this
      exact notMem_empty _ this
    have c2 : ∑ v ∈ B, (B.filter (A v)).card = ∑ v ∈ B, (B.filter (fun y => A y v)).card := by
      simp only [card_filter]
      exact sum_comm
    have up : ∑ v ∈ B, (B.filter (A v)).card ≤ ∑ _v ∈ B, 1 := by
      apply sum_le_sum
      intro v vB
      have := few v vB
      rwa [HB] at this
    have lo : ∑ _v ∈ B, 3 ≤ ∑ v ∈ B, (B.filter (fun y => A y v)).card := by
      apply sum_le_sum
      intro v vB
      have : v ∈ H := by rwa [HB]
      exact (mem_filter.mp this).2
    simp only [sum_const, smul_eq_mul] at up lo
    have := card_pos.mpr ne
    omega
  have inle : ∀ v ∈ L, (L.filter (fun y => A y v)).card ≤ 2 :=
    fun v hv => (card_le_card (subin v)).trans (lowin v hv)
  have sin : ∑ v ∈ L, (L.filter (fun y => A y v)).card ≤ ∑ _v ∈ L, 2 := sum_le_sum inle
  have sout : ∑ _v ∈ L, 2 ≤ ∑ v ∈ L, (L.filter (A v)).card := sum_le_sum lowout
  have ineq : ∀ v ∈ L, (L.filter (fun y => A y v)).card = 2 :=
    (sum_eq_sum_iff_of_le inle).mp (le_antisymm sin (count ▸ sout))
  have outeq : ∀ v ∈ L, 2 = (L.filter (A v)).card :=
    (sum_eq_sum_iff_of_le lowout).mp (le_antisymm sout (count ▸ sin))
  obtain ⟨q, hq⟩ := Lne
  have qB := (mem_filter.mp hq).1
  have hne : (H.filter (A q)).Nonempty := by
    rw [← card_pos]
    have := deg q qB
    have := lowin q hq
    have := outeq q hq
    have := split q
    omega
  obtain ⟨h, hh⟩ := hne
  obtain ⟨hH', qh⟩ := mem_filter.mp hh
  obtain ⟨hB, h3⟩ := mem_filter.mp hH'
  have two : 1 < (L.filter (A q)).card := by
    have := outeq q hq
    omega
  obtain ⟨d1, hd1, d2, hd2, d12⟩ := one_lt_card.mp two
  have other : ∀ d ∈ L, ∃ e ∈ L, e ≠ q ∧ A e d := by
    intro d hd
    have : ((L.filter (fun y => A y d)).erase q).Nonempty := by
      rw [← card_pos]
      have := pred_card_le_card_erase (s := L.filter (fun y => A y d)) (a := q)
      have := ineq d hd
      omega
    obtain ⟨e, he⟩ := this
    obtain ⟨eq', he⟩ := mem_erase.mp he
    obtain ⟨eL, ed⟩ := mem_filter.mp he
    exact ⟨e, eL, eq', ed⟩
  have HnL : ∀ x ∈ L, h ≠ x := by
    rintro x hx rfl
    exact (mem_filter.mp hx).2 h3
  have finish : ∀ d ∈ L, A q d → ∀ e ∈ L, e ≠ q → A e d →
      B.filter (fun y => A y h) ⊆ {q, d, e} := by
    intro d dL qd e eL eq' ed a ha
    obtain ⟨aB, ah⟩ := mem_filter.mp ha
    by_contra out
    simp only [mem_insert, mem_singleton, not_or] at out
    obtain ⟨aq, ad, ae⟩ := out
    exact mk a h q d e aB hB qB (mem_filter.mp dL).1 (mem_filter.mp eL).1 aq ad ae
      (HnL d dL) (HnL e eL) eq'.symm ah qh qd ed
  obtain ⟨d1L, q1⟩ := mem_filter.mp hd1
  obtain ⟨d2L, q2⟩ := mem_filter.mp hd2
  obtain ⟨e1, e1L, e1q, a1⟩ := other d1 d1L
  obtain ⟨e2, e2L, e2q, a2⟩ := other d2 d2L
  have s1 := finish d1 d1L q1 e1 e1L e1q a1
  have s2 := finish d2 d2L q2 e2 e2L e2q a2
  have full : ∀ d e : V, B.filter (fun y => A y h) ⊆ {q, d, e} →
      B.filter (fun y => A y h) = {q, d, e} := by
    intro d e sub
    exact eq_of_subset_of_card_le sub (card_le_three.trans h3)
  have same : ({q, d1, e1} : Finset V) = {q, d2, e2} := (full _ _ s1).symm.trans (full _ _ s2)
  have m1 : d1 ∈ ({q, d2, e2} : Finset V) := same ▸ by simp
  have m2 : d2 ∈ ({q, d1, e1} : Finset V) := same.symm ▸ by simp
  simp only [mem_insert, mem_singleton] at m1 m2
  have f1 : d1 = e2 := by
    rcases m1 with x | x | x
    · exact ((irr _ _ q1) x.symm).elim
    · exact (d12 x).elim
    · exact x
  have f2 : d2 = e1 := by
    rcases m2 with x | x | x
    · exact ((irr _ _ q2) x.symm).elim
    · exact (d12 x.symm).elim
    · exact x
  exact o _ _ (f1 ▸ a2) (f2 ▸ a1)

theorem ap5 (A : V → V → Prop) (S : Finset V) (o : ∀ x y, A x y → ¬ A y x)
    (high : ¬ ∃ f : V → ℕ, (∀ x ∈ S, f x < 5) ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y) :
    ∃ r s t u v, AP A S r s t u v := by
  set P : Finset V → Prop := fun C =>
    ∃ f : V → ℕ, (∀ x ∈ C, f x < 5) ∧ ∀ x ∈ C, ∀ y ∈ C, A x y → f x ≠ f y with hP
  obtain ⟨B, hB, mini⟩ := exists_min_image (S.powerset.filter (fun C => ¬ P C)) card
    ⟨S, mem_filter.mpr ⟨mem_powerset_self _, high⟩⟩
  obtain ⟨sub, bad⟩ := mem_filter.mp hB
  rw [mem_powerset] at sub
  have ne : B.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact bad ⟨fun _ => 0, by simp, by simp⟩
  have deg : ∀ x ∈ B, 5 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card := by
    intro x hx
    by_contra low
    have small : P (B.erase x) := by
      by_contra h
      have := mini (B.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩)
      have := card_erase_lt_of_mem hx
      omega
    obtain ⟨f, lt, pr⟩ := small
    set N := B.filter (A x) ∪ B.filter (fun y => A y x) with hN
    have Nc : (N.image f).card < (range 5).card := by
      have h1 := card_image_le (s := N) (f := f)
      have h2 := card_union_le (B.filter (A x)) (B.filter (fun y => A y x))
      rw [← hN] at h2
      rw [card_range]
      omega
    obtain ⟨c, c5, cn⟩ := exists_mem_notMem_of_card_lt_card Nc
    rw [mem_range] at c5
    refine bad ⟨Function.update f x c, ?_, ?_⟩
    · intro y hy
      by_cases h : y = x
      · subst h
        simpa using c5
      · rw [Function.update_of_ne h]
        exact lt y (mem_erase.mpr ⟨h, hy⟩)
    · intro y hy z hz a
      have yz : y ≠ z := by
        rintro rfl
        exact o _ _ a a
      by_cases h : y = x
      · subst h
        rw [Function.update_self, Function.update_of_ne yz.symm]
        intro eq'
        exact cn (mem_image.mpr ⟨z, mem_union_left _ (mem_filter.mpr ⟨hz, a⟩), eq'.symm⟩)
      · by_cases h' : z = x
        · subst h'
          rw [Function.update_self, Function.update_of_ne h]
          intro eq'
          exact cn (mem_image.mpr ⟨y, mem_union_right _ (mem_filter.mpr ⟨hy, a⟩), eq'⟩)
        · rw [Function.update_of_ne h, Function.update_of_ne h']
          exact pr y (mem_erase.mpr ⟨h, hy⟩) z (mem_erase.mpr ⟨h', hz⟩) a
  obtain ⟨r, s, t, u, v, p⟩ := ap5_of_degree o ne deg
  exact ⟨r, s, t, u, v, p.nodup, sub p.mr, sub p.ms, sub p.mt, sub p.mu, sub p.mv,
    p.rs, p.ts, p.tu, p.vu⟩

end CLBurr
end

section
/-! CL-BURR-R14: `BurrSeven.burrThroughSeven` without the AP5 input. -/

namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrRenew BurrEighteen BurrTri BurrSix
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

/-- The AP5 field of `Inputs`, now a theorem. -/
theorem ap5Field {V : Type} (A : V → V → Prop) (S : Finset V) (o : Asym A) (h : ¬ Paint A S 5) :
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A t s ∧ A t u ∧ A v u := by
  obtain ⟨r, s, t, u, v, p⟩ := CLBurr.ap5 A S o h
  have n := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at n
  obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := n
  exact ⟨r, s, t, u, v, ⟨⟨ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩, p.mr, p.ms, p.mt, p.mu, p.mv⟩,
    p.rs, p.ts, p.tu, p.vu⟩

/-- The six remaining path inputs. -/
structure Inputs6 : Prop where
  p4 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A t u ∧ A u v
  p31 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A t u ∧ A v u
  p22 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A u t ∧ A v u
  p211 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A u t ∧ A u v
  p121 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A t s ∧ A u t ∧ A u v
  p141 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 11 →
    ∃ r s t u v w x, In7 S r s t u v w x ∧ A r s ∧ A t s ∧ A u t ∧ A v u ∧ A w v ∧ A w x

theorem burrThroughSevenSix (inp : Inputs6) (k : ℕ) (hk : 2 ≤ k) (small : k ≤ 7)
    (V : Type) [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T) : ContainsSubdigraph D T :=
  burrThroughSeven
    { p4 := inp.p4, p31 := inp.p31, p22 := inp.p22, p211 := inp.p211, p121 := inp.p121
      ap5 := ap5Field, p141 := inp.p141 }
    k hk small V D hc T tree

end BurrSeven
end

section
/-! A level assignment sufficient for the El-Sahili–Kouider argument.
We maximize a sum of levels and propagate a one-level increase.
See Addario-Berry, Havet and Thomassé, Paths with two blocks in
n-chromatic digraphs, Section 1. -/
namespace BurrPaths
open Finset BurrMixed BurrSeven
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S : Finset V} {h : V → ℕ}

def Levels (A : V → V → Prop) (S : Finset V) (h : V → ℕ) :=
  ∀ v ∈ S, 0 < h v → ∃ u ∈ S, A u v ∧ h u + 1 = h v

theorem sumBound (p : Levels A S h) : ∑ x ∈ S, h x ≤ S.card * S.card := by
  have inc (n : ℕ) (x : V) (m : x ∈ S) (e : h x = n) : range (n+1) ⊆ S.image h := by
    induction n generalizing x with
    | zero => simpa using (mem_image.mpr ⟨x,m,e⟩ : 0 ∈ S.image h)
    | succ n ih =>
      obtain ⟨u,a,_,q⟩ := p x m (by omega)
      rw [range_add_one]
      exact insert_subset (mem_image.mpr ⟨x,m,e⟩) (ih u a (by omega))
  have cap (x) (m : x ∈ S) : h x ≤ S.card := by
    have t := (card_le_card (inc _ x m rfl)).trans card_image_le
    rw [card_range] at t
    omega
  simpa using sum_le_sum cap

inductive Lift (S : Finset V) (A : V → V → Prop) (h : V → ℕ) (y : V) : V → Prop
  | root : Lift S A h y y
  | step {a b} : Lift S A h y a → a ∈ S → A a b → h a + 1 = h b → Lift S A h y b

theorem levels (o : Asym A) (S : Finset V) :
    ∃ h, Levels A S h ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → h x ≠ h y := by
  let P := fun n => ∃ h, Levels A S h ∧ ∑ x ∈ S, h x = n
  have base : P 0 := ⟨fun _ => 0,fun _ _ q => (lt_irrefl _ q).elim,by simp⟩
  obtain ⟨h,p,z⟩ := Nat.findGreatest_spec (Nat.zero_le (S.card*S.card)) base
  refine ⟨h,p,?_⟩
  intro x mx y my xy eq
  have nx : ¬ Lift S A h y x := by
    have l {v} (g : Lift S A h y v) : v = y ∨ h y < h v := by
      induction g with
      | root => exact .inl rfl
      | step _ _ _ e ih =>
        right
        rcases ih with rfl|i <;> omega
    exact fun g => (l g).elim (o.ne xy) (by omega)
  let f := fun v => if Lift S A h y v then h v + 1 else h v
  have pf : Levels A S f := by
    intro v m r
    by_cases u : v = y
    · subst v
      exact ⟨x,mx,xy,by simp [f,nx,Lift.root,eq]⟩
    have hv : 0 < h v := by
      by_cases j : Lift S A h y v
      · cases j with
        | root => exact (u rfl).elim
        | step _ _ _ _ => omega
      simpa [f,j] using r
    by_cases j : Lift S A h y v
    · have ex : ∃ a ∈ S, Lift S A h y a ∧ A a v ∧ h a + 1 = h v := by
        cases j with
        | root => exact (u rfl).elim
        | @step a _ i ma e s => exact ⟨a,ma,i,e,s⟩
      obtain ⟨a,ma,i,e,s⟩ := ex
      exact ⟨a,ma,e,by simp [f,i,j,s]⟩
    obtain ⟨b,mb,bv,eb⟩ := p v m hv
    have nb : ¬ Lift S A h y b := fun l => j (.step l mb bv eb)
    exact ⟨b,mb,bv,by simp [f,nb,j,eb]⟩
  have lt : ∑ x ∈ S, h x < ∑ x ∈ S, f x :=
    sum_lt_sum (fun i _ => by unfold f; split <;> omega) ⟨y,my,by simp [f,Lift.root]⟩
  rw [z] at lt
  exact lt.not_ge (Nat.le_findGreatest (sumBound pf) (show P (∑ x ∈ S, f x) from ⟨f,pf,rfl⟩))
end BurrPaths
end

section
namespace BurrPaths
open Finset BurrMixed BurrSeven
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S : Finset V} {h : V → ℕ}

theorem topLevel (p : ∀ x ∈ S, ∀ y ∈ S, A x y → h x ≠ h y) {n : ℕ}
    (no : ¬Paint A S n) : ∃ x ∈ S, n ≤ h x := by
  by_contra! small
  exact no ⟨h,small,p⟩

theorem separated (p : ∀ x ∈ S, ∀ y ∈ S, A x y → h x ≠ h y)
    (no : ¬Paint A S 5) (k l : ℕ) (eq : k + (l+1) = 5) :
    ∃ x ∈ S, ∃ y ∈ S, A x y ∧ k ≤ h x ∧ k ≤ h y ∧
      (h x + l < h y ∨ h y + l < h x) := by
  let f := fun x => if h x < k then h x else k + h x % (l+1)
  have cap (x) (_ : x ∈ S) : f x < 5 := by
    have t : h x % (l+1) < l+1 := Nat.mod_lt _ (by omega)
    unfold f
    split <;> omega
  have ex : ∃ x ∈ S, ∃ y ∈ S, A x y ∧ f x = f y := by
    by_contra! a
    exact no ⟨f,cap,a⟩
  obtain ⟨x,m,y,n,e,w⟩ := ex
  have ne := p x m y n e
  have i : k ≤ h x ∧ k ≤ h y ∧ h x % (l+1) = h y % (l+1) := by
    unfold f at w
    split_ifs at w <;> omega
  have u := Nat.mod_add_div (h x) (l+1)
  have v := Nat.mod_add_div (h y) (l+1)
  refine ⟨x,m,y,n,e,i.1,i.2.1,?_⟩
  rcases lt_trichotomy (h x / (l+1)) (h y / (l+1)) with t|t|t
  · have b := Nat.mul_le_mul_left (l+1) t
    rw [Nat.mul_succ] at b
    omega
  · rw [t] at u
    omega
  have b := Nat.mul_le_mul_left (l+1) t
  rw [Nat.mul_succ] at b
  omega

theorem diff {x y : V} (h : V → ℕ) (q : h x ≠ h y) : x ≠ y :=
  fun e => q (congrArg h e)

theorem p4Field (A : V → V → Prop) (S : Finset V) (o : Asym A)
    (high : ¬ Paint A S 5) :
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A t u ∧ A u v := by
  obtain ⟨h,p,q⟩ := levels o S
  obtain ⟨y,my,t⟩ := topLevel q high
  obtain ⟨d,md,dy,ed⟩ := p y my (by omega)
  obtain ⟨c,mc,cd,ec⟩ := p d md (by omega)
  obtain ⟨b,mb,bc,eb⟩ := p c mc (by omega)
  obtain ⟨a,ma,ab,ea⟩ := p b mb (by omega)
  exact ⟨a,b,c,d,y,⟨⟨diff h (x:=a) (y:=b) (by omega),diff h (x:=a) (y:=c) (by omega),diff h (x:=a) (y:=d) (by omega),diff h (x:=a) (y:=y) (by omega),
      diff h (x:=b) (y:=c) (by omega),diff h (x:=b) (y:=d) (by omega),diff h (x:=b) (y:=y) (by omega),
      diff h (x:=c) (y:=d) (by omega),diff h (x:=c) (y:=y) (by omega),
      diff h (x:=d) (y:=y) (by omega)⟩,
    ma,mb,mc,md,my⟩,ab,bc,cd,dy⟩
theorem p31Field (A : V → V → Prop) (S : Finset V) (o : Asym A)
    (high : ¬ Paint A S 5) :
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A t u ∧ A v u := by
  obtain ⟨h,p,q⟩ := levels o S
  obtain ⟨x,mx,y,my,xy,i,j,g|g⟩ := separated q high 3 1 rfl
  · obtain ⟨b,mb,bx,eb⟩ := p x mx (by omega)
    obtain ⟨a,ma,ab,ea⟩ := p b mb (by omega)
    obtain ⟨c,mc,cy,ec⟩ := p y my (by omega)
    exact ⟨a,b,x,y,c,⟨⟨diff h (x:=a) (y:=b) (by omega),diff h (x:=a) (y:=x) (by omega),diff h (x:=a) (y:=y) (by omega),diff h (x:=a) (y:=c) (by omega),
        diff h (x:=b) (y:=x) (by omega),diff h (x:=b) (y:=y) (by omega),diff h (x:=b) (y:=c) (by omega),
        diff h (x:=x) (y:=y) (by omega),diff h (x:=x) (y:=c) (by omega),
        diff h (x:=y) (y:=c) (by omega)⟩,
      ma,mb,mx,my,mc⟩,ab,bx,xy,cy⟩
  · obtain ⟨c,mc,cy,ec⟩ := p y my (by omega)
    obtain ⟨b,mb,bc,eb⟩ := p c mc (by omega)
    obtain ⟨a,ma,ab,ea⟩ := p b mb (by omega)
    exact ⟨a,b,c,y,x,⟨⟨diff h (x:=a) (y:=b) (by omega),diff h (x:=a) (y:=c) (by omega),diff h (x:=a) (y:=y) (by omega),diff h (x:=a) (y:=x) (by omega),
        diff h (x:=b) (y:=c) (by omega),diff h (x:=b) (y:=y) (by omega),diff h (x:=b) (y:=x) (by omega),
        diff h (x:=c) (y:=y) (by omega),diff h (x:=c) (y:=x) (by omega),
        diff h (x:=y) (y:=x) (by omega)⟩,
      ma,mb,mc,my,mx⟩,ab,bc,cy,xy⟩
theorem p22Field (A : V → V → Prop) (S : Finset V) (o : Asym A)
    (high : ¬ Paint A S 5) :
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A u t ∧ A v u := by
  obtain ⟨h,p,q⟩ := levels o S
  obtain ⟨x,mx,y,my,xy,i,j,g|g⟩ := separated q high 2 2 rfl
  · obtain ⟨a,ma,ax,ea⟩ := p x mx (by omega)
    obtain ⟨c,mc,cy,ec⟩ := p y my (by omega)
    obtain ⟨b,mb,bc,eb⟩ := p c mc (by omega)
    exact ⟨a,x,y,c,b,⟨⟨diff h (x:=a) (y:=x) (by omega),diff h (x:=a) (y:=y) (by omega),diff h (x:=a) (y:=c) (by omega),diff h (x:=a) (y:=b) (by omega),
        diff h (x:=x) (y:=y) (by omega),diff h (x:=x) (y:=c) (by omega),diff h (x:=x) (y:=b) (by omega),
        diff h (x:=y) (y:=c) (by omega),diff h (x:=y) (y:=b) (by omega),
        diff h (x:=c) (y:=b) (by omega)⟩,
      ma,mx,my,mc,mb⟩,ax,xy,cy,bc⟩
  · obtain ⟨c,mc,cy,ec⟩ := p y my (by omega)
    obtain ⟨b,mb,bc,eb⟩ := p c mc (by omega)
    obtain ⟨a,ma,ax,ea⟩ := p x mx (by omega)
    exact ⟨b,c,y,x,a,⟨⟨diff h (x:=b) (y:=c) (by omega),diff h (x:=b) (y:=y) (by omega),diff h (x:=b) (y:=x) (by omega),diff h (x:=b) (y:=a) (by omega),
        diff h (x:=c) (y:=y) (by omega),diff h (x:=c) (y:=x) (by omega),diff h (x:=c) (y:=a) (by omega),
        diff h (x:=y) (y:=x) (by omega),diff h (x:=y) (y:=a) (by omega),
        diff h (x:=x) (y:=a) (by omega)⟩,
      mb,mc,my,mx,ma⟩,bc,cy,xy,ax⟩
end BurrPaths
end

section
/-! The (1,4,1) path via the terminal vertices of three-arc paths.
The published theorem of Mortada, El Sahili and Mohsen is stronger.
Here we need only minimum total degree eleven and the colour bound. -/
namespace BurrPaths
open Finset BurrMixed BurrSeven
open scoped Classical
variable {V : Type} {A : V → V → Prop} {S : Finset V}

def LongFork (A : V → V → Prop) (S : Finset V) :=
  ∃ r s t u v w x, In7 S r s t u v w x ∧ A r s ∧ A t s ∧ A u t ∧ A v u ∧ A w v ∧ A w x

theorem LongFork.mono (h : LongFork A S) {U : Finset V} (sub : S ⊆ U) : LongFork A U := by
  obtain ⟨a,b,c,d,e,f,g,i,l⟩ := h
  exact ⟨a,b,c,d,e,f,g,⟨i.nd,sub i.ma,sub i.mb,sub i.mc,sub i.md,sub i.me,sub i.mf,sub i.mg⟩,l⟩

theorem LongFork.reverse (h : LongFork (flip A) S) : LongFork A S := by
  obtain ⟨a,b,c,d,e,f,g,i,h1,h2,h3,h4,h5,h6⟩ := h
  have l := i.nd
  exact ⟨g,f,e,d,c,b,a,⟨⟨l.fg.symm,l.eg.symm,l.dg.symm,l.cg.symm,l.bg.symm,l.ag.symm,
    l.ef.symm,l.df.symm,l.cf.symm,l.bf.symm,l.af.symm,l.de.symm,l.ce.symm,l.be.symm,l.ae.symm,
    l.cd.symm,l.bd.symm,l.ad.symm,l.bc.symm,l.ac.symm,l.ab.symm⟩,
    i.mg,i.mf,i.me,i.md,i.mc,i.mb,i.ma⟩,h6,h5,h4,h3,h2,h1⟩

def Rich (A : V → V → Prop) (S : Finset V) (x : V) :=
  x ∈ S ∧ 6 ≤ (S.filter (A x)).card

def Tail (A : V → V → Prop) (S : Finset V) (d : V) :=
  ∃ a b c, Rich A S a ∧ Rich A S b ∧ Rich A S c ∧ Rich A S d ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A a b ∧ A b c ∧ A c d

theorem stepBound (o : Asym A) (miss : ¬ LongFork A S) {a b c d e : V}
    (ma : Rich A S a) (mb : b ∈ S) (mc : c ∈ S) (md : d ∈ S) (me : e ∈ S)
    (i : D5 a b c d e) (ab : A a b) (bc : A b c) (cd : A c d) (de : A d e) :
    (S.filter (flip A e)).card ≤ 4 := by
  have sub : S.filter (flip A e) ⊆ {a,b,c,d} := by
    intro r m
    obtain ⟨mr,re⟩ := mem_filter.mp m
    change A r e at re
    by_contra out
    simp only [mem_insert,mem_singleton,not_or] at out
    have le : ({b,c,d,e,r} : Finset V).card ≤ 5 := by
      simpa using (List.toFinset_card_le (l:=[b,c,d,e,r]))
    obtain ⟨x,mx,nx⟩ := exists_mem_notMem_of_card_lt_card (le.trans_lt ma.2)
    obtain ⟨xS,ax⟩ := mem_filter.mp mx
    simp only [mem_insert,mem_singleton,not_or] at nx
    obtain ⟨ra,rb,rc,rd⟩ := out
    obtain ⟨xb,xc,xd,xe,xr⟩ := nx
    exact miss ⟨r,e,d,c,b,a,x,⟨⟨o.ne re,rd,rc,rb,ra,Ne.symm xr,
      i.de.symm,i.ce.symm,i.be.symm,i.ae.symm,Ne.symm xe,i.cd.symm,i.bd.symm,i.ad.symm,Ne.symm xd,
      i.bc.symm,i.ac.symm,Ne.symm xc,i.ab.symm,Ne.symm xb,o.ne ax⟩,mr,me,md,mc,mb,ma.1,xS⟩,
      re,de,cd,bc,ab,ax⟩
  exact (card_le_card sub).trans (by simpa using (List.toFinset_card_le (l:=[a,b,c,d])))

noncomputable def Ends (A : V → V → Prop) (S : Finset V) :=
  S.filter fun y => Tail A S y ∧ (S.filter (flip A y)).card ≤ 4

theorem move (o : Asym A) (miss : ¬LongFork A S)
    (deg : ∀ i ∈ S, 11 ≤ ChainStar.bothDeg A S i) {x : V} (t : Tail A S x) :
    (S.filter (A x)).card ≤ ((Ends A S).filter (A x)).card + 2 := by
  obtain ⟨a,b,c,ma,mb,mc,md,na,ac,ad,nb,bd,nc,ab,bc,cd⟩ := t
  have sub : S.filter (A x) ⊆ insert a (insert b ((Ends A S).filter (A x))) := by
    intro e m
    obtain ⟨me,xe⟩ := mem_filter.mp m
    by_cases ae : a = e
    · exact mem_insert.mpr (.inl ae.symm)
    by_cases be : b = e
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl be.symm)))
    have ce : c ≠ e := fun h => o _ _ cd (h.symm ▸ xe)
    have low := stepBound o miss ma mb.1 mc.1 md.1 me
      ⟨na,ac,ad,ae,nb,bd,be,nc,ce,o.ne xe⟩ ab bc cd xe
    have k := deg _ me
    unfold ChainStar.bothDeg at k
    have te : Tail A S e := ⟨b,c,x,mb,mc,md,⟨me,by omega⟩,nb,bd,be,nc,ce,o.ne xe,bc,cd,xe⟩
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_filter.mpr ⟨mem_filter.mpr ⟨me,te,low⟩,xe⟩))))
  have u := card_le_card sub
  have v := card_insert_le a (insert b ((Ends A S).filter (A x)))
  have w := card_insert_le b ((Ends A S).filter (A x))
  omega

theorem noTail (o : Asym A) (miss : ¬LongFork A S)
    (deg : ∀ i ∈ S, 11 ≤ ChainStar.bothDeg A S i) {x : V} (t : Tail A S x) : False := by
  let W := Ends A S
  have live : W.Nonempty := by
    have l := move o miss deg t
    obtain ⟨_,_,_,_,_,_,m,_⟩ := t
    have := m.2
    exact (card_pos.mp (show 0 < (W.filter (A x)).card by unfold W; omega)).mono (filter_subset ..)
  have lt (y) (m : y ∈ W) : (W.filter (flip A y)).card < (W.filter (A y)).card := by
    obtain ⟨my,u,low⟩ := mem_filter.mp m
    have z := move o miss deg u
    have j := deg y my
    unfold ChainStar.bothDeg at j
    have l := card_le_card (filter_subset_filter (flip A y) (show W ⊆ S from filter_subset ..))
    change (S.filter (A y)).card ≤ (W.filter (A y)).card + 2 at z
    omega
  exact (sum_lt_sum_of_nonempty live lt).ne (ChainStar.reverseCount A W W).symm

theorem few (o : Asym A) (miss : ¬LongFork A S)
    (deg : ∀ i ∈ S, 11 ≤ ChainStar.bothDeg A S i)
    {U : Finset V} (rich : ∀ x ∈ U, Rich A S x) : Paint A U 3 := by
  by_contra bad
  obtain ⟨h,p,q⟩ := levels o U
  obtain ⟨d,md,l⟩ := topLevel q bad
  obtain ⟨c,mc,cd,ec⟩ := p d md (by omega)
  obtain ⟨b,mb,bc,eb⟩ := p c mc (by omega)
  obtain ⟨a,ma,ab,ea⟩ := p b mb (by omega)
  exact noTail o miss deg (x:=d) ⟨a,b,c,rich _ ma,rich _ mb,rich _ mc,rich _ md,
    o.ne ab,diff h (x:=a) (y:=c) (by omega),diff h (x:=a) (y:=d) (by omega),
    o.ne bc,diff h (x:=b) (y:=d) (by omega),o.ne cd,ab,bc,cd⟩

theorem p141Field (A : V → V → Prop) (S : Finset V) (o : Asym A) (high : ¬ Paint A S 11) :
    LongFork A S := by
  by_contra bad
  obtain ⟨U,us,big,deg⟩ := ChainStar.colorCore o high
  have miss : ¬LongFork A U := fun t => bad (t.mono us)
  let L := U.filter (Rich A U)
  have left : Paint A L 3 := few o miss deg (fun _ m => (mem_filter.mp m).2)
  have right : Paint (flip A) (U \ L) 3 := by
    refine few (A:=flip A) (fun i j => o j i) (fun t => miss t.reverse) ?_ ?_
    · intro i m
      have := deg i m
      change 11 ≤ (U.filter (flip A i)).card + (U.filter (A i)).card
      rw [add_comm]
      exact this
    intro i m
    obtain ⟨mi,ni⟩ := mem_sdiff.mp m
    have low : ¬6 ≤ (U.filter (A i)).card := fun a => ni (mem_filter.mpr ⟨mi,mi,a⟩)
    have d := deg i mi
    unfold ChainStar.bothDeg at d
    exact ⟨mi,by omega⟩
  exact big ((BurrMixed.splitColors left right.rev).mono Subset.rfl (by decide))

end BurrPaths
end

section
namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrPaths
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

/-- Two remaining hypotheses, each a five-vertex path at chromatic number six. -/
structure Inputs2 : Prop where
  p211 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A u t ∧ A u v
  p121 : ∀ {V : Type} (A : V → V → Prop) (S : Finset V), Asym A → ¬ Paint A S 5 →
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A t s ∧ A u t ∧ A u v

theorem burrThroughSevenTwo (inp : Inputs2) (k : ℕ) (hk : 2 ≤ k) (small : k ≤ 7)
    (V : Type) [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T) : ContainsSubdigraph D T :=
  burrThroughSevenSix
    { p4 := p4Field, p31 := p31Field, p22 := p22Field, p211 := inp.p211,
      p121 := inp.p121, p141 := p141Field }
    k hk small V D hc T tree
end BurrSeven
end

section
/-!
# CL-BURR-R17: `P(1,2,1)` and `P(2,1,1)` in every 6-chromatic oriented graph
-/

namespace CLBurrThree
open Finset
open scoped Classical

variable {V : Type}

def Col (A : V → V → Prop) (S : Finset V) (n : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

theorem crit {A : V → V → Prop} {S : Finset V} {n : ℕ} (o : ∀ x y, A x y → ¬ A y x)
    (high : ¬ Col A S n) : ∃ B ⊆ S, B.Nonempty ∧ ¬ Col A B n ∧
      ∀ x ∈ B, n ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card := by
  obtain ⟨B, hB, mini⟩ := exists_min_image (S.powerset.filter (fun C => ¬ Col A C n)) card
    ⟨S, mem_filter.mpr ⟨mem_powerset_self _, high⟩⟩
  obtain ⟨sub, bad⟩ := mem_filter.mp hB
  rw [mem_powerset] at sub
  refine ⟨B, sub, ?_, bad, ?_⟩
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    exact bad ⟨fun _ => 0, by simp, by simp⟩
  intro x hx
  by_contra low
  have small : Col A (B.erase x) n := by
    by_contra h
    have := mini (B.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩)
    have := card_erase_lt_of_mem hx
    omega
  obtain ⟨f, lt, pr⟩ := small
  set N := B.filter (A x) ∪ B.filter (fun y => A y x) with hN
  have Nc : (N.image f).card < (range n).card := by
    have h1 := card_image_le (s := N) (f := f)
    have h2 := card_union_le (B.filter (A x)) (B.filter (fun y => A y x))
    rw [← hN] at h2
    rw [card_range]
    omega
  obtain ⟨c, c5, cn⟩ := exists_mem_notMem_of_card_lt_card Nc
  rw [mem_range] at c5
  refine bad ⟨Function.update f x c, ?_, ?_⟩
  · intro y hy
    by_cases h : y = x
    · subst h
      simpa using c5
    · rw [Function.update_of_ne h]
      exact lt y (mem_erase.mpr ⟨h, hy⟩)
  · intro y hy z hz a
    have yz : y ≠ z := by
      rintro rfl
      exact o _ _ a a
    by_cases h : y = x
    · subst h
      rw [Function.update_self, Function.update_of_ne yz.symm]
      intro eq'
      exact cn (mem_image.mpr ⟨z, mem_union_left _ (mem_filter.mpr ⟨hz, a⟩), eq'.symm⟩)
    · by_cases h' : z = x
      · subst h'
        rw [Function.update_self, Function.update_of_ne h]
        intro eq'
        exact cn (mem_image.mpr ⟨y, mem_union_right _ (mem_filter.mpr ⟨hy, a⟩), eq'⟩)
      · rw [Function.update_of_ne h, Function.update_of_ne h']
        exact pr y (mem_erase.mpr ⟨h, hy⟩) z (mem_erase.mpr ⟨h', hz⟩) a

theorem dbl (A : V → V → Prop) (L : Finset V) :
    ∑ v ∈ L, (L.filter (A v)).card = ∑ v ∈ L, (L.filter (fun y => A y v)).card := by
  simp only [card_filter]
  exact sum_comm

/-- No `r → s ← t ← u → v` inside `B`. -/
def No121 (A : V → V → Prop) (B : Finset V) : Prop :=
  ∀ r ∈ B, ∀ s ∈ B, ∀ t ∈ B, ∀ u ∈ B, ∀ v ∈ B, r ≠ t → r ≠ u → r ≠ v → s ≠ v → t ≠ v →
    A r s → A t s → A u t → A u v → False

theorem rich121 {A : V → V → Prop} {B : Finset V} (o : ∀ x y, A x y → ¬ A y x)
    (deg : ∀ x ∈ B, 5 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (no : No121 A B) : ∀ u ∈ B, ∀ t ∈ B, 3 ≤ (B.filter (A u)).card → 3 ≤ (B.filter (A t)).card →
      ¬ A u t := by
  have irr : ∀ x y, A x y → x ≠ y := by
    rintro x y h rfl
    exact o _ _ h h
  have F : ∀ u ∈ B, ∀ t ∈ B, ∀ s ∈ B, 3 ≤ (B.filter (A u)).card → A u t → A t s →
      B.filter (fun y => A y s) ⊆ {t, u} ∨
        ∃ x, B.filter (A u) ⊆ {t, s, x} ∧ A u s ∧ A x s := by
    intro u hu t ht s hs u3 ut ts
    by_cases sub : B.filter (fun y => A y s) ⊆ {t, u}
    · exact .inl sub
    obtain ⟨r, hr, out⟩ := not_subset.mp sub
    obtain ⟨rB, rs⟩ := mem_filter.mp hr
    simp only [mem_insert, mem_singleton, not_or] at out
    have sub' : B.filter (A u) ⊆ {t, s, r} := by
      intro v hv
      obtain ⟨vB, uv⟩ := mem_filter.mp hv
      simp only [mem_insert, mem_singleton]
      by_contra h
      push Not at h
      exact no r rB s hs t ht u hu v vB out.1 out.2 h.2.2.symm h.2.1.symm h.1.symm rs ts ut uv
    have e := eq_of_subset_of_card_le sub' (card_le_three.trans u3)
    have : s ∈ B.filter (A u) := by rw [e]; simp
    exact .inr ⟨r, sub', (mem_filter.mp this).2, rs⟩
  set W := B.filter (fun s => ∃ t ∈ B, ∃ u ∈ B, 3 ≤ (B.filter (A u)).card ∧
    3 ≤ (B.filter (A t)).card ∧ A u t ∧ A t s ∧ B.filter (fun y => A y s) ⊆ {t, u}) with hW
  have inW : ∀ s ∈ W, (B.filter (fun y => A y s)).card ≤ 2 := by
    intro s hs
    obtain ⟨-, t, -, u, -, -, -, -, -, sub⟩ := mem_filter.mp hs
    exact (card_le_card sub).trans card_le_two
  have outW : ∀ s ∈ W, 3 ≤ (B.filter (A s)).card := by
    intro s hs
    have := inW s hs
    have := deg s (mem_filter.mp hs).1
    omega
  have WB : W ⊆ B := filter_subset _ _
  have split : ∀ s, (B.filter (A s)).card = (W.filter (A s)).card + ((B \ W).filter (A s)).card := by
    intro s
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
      union_sdiff_of_subset WB]
  have one : ∀ s ∈ W, ((B \ W).filter (A s)).card ≤ 1 := by
    intro s hs
    obtain ⟨sB, t, tB, u, uB, u3, t3, ut, ts, sub⟩ := mem_filter.mp hs
    have s3 := outW s hs
    have half : ∀ p ∈ (B \ W).filter (A s), ∀ q ∈ (B \ W).filter (A s), p ≠ q → A q p := by
      intro p hp q hq pq
      obtain ⟨hp, sp⟩ := mem_filter.mp hp
      obtain ⟨hq, sq⟩ := mem_filter.mp hq
      obtain ⟨pB, pW⟩ := mem_sdiff.mp hp
      obtain ⟨qB, qW⟩ := mem_sdiff.mp hq
      rcases F t tB s sB q qB t3 ts sq with h | ⟨y, -, tq, -⟩
      · exact (qW (mem_filter.mpr ⟨qB, s, sB, t, tB, t3, s3, ts, sq, h⟩)).elim
      rcases F t tB s sB p pB t3 ts sp with h | ⟨x, sx, -, xp⟩
      · exact (pW (mem_filter.mpr ⟨pB, s, sB, t, tB, t3, s3, ts, sp, h⟩)).elim
      have := sx (mem_filter.mpr ⟨qB, tq⟩)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact ((irr _ _ sq) h.symm).elim
      · exact (pq h.symm).elim
      · exact h ▸ xp
    by_contra two
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (Nat.lt_of_not_le two)
    exact o _ _ (half p hp q hq pq) (half q hq p hp pq.symm)
  have WE : W = ∅ := by
    by_contra ne
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr ne
    have lo : ∀ v ∈ W, 2 ≤ (W.filter (A v)).card := by
      intro v hv
      have := split v
      have := one v hv
      have := outW v hv
      omega
    have up : ∀ v ∈ W, (W.filter (fun y => A y v)).card ≤ 2 := fun v hv =>
      (card_le_card (filter_subset_filter _ WB)).trans (inW v hv)
    have s1 := sum_le_sum lo
    have s2 := sum_le_sum up
    have c := dbl A W
    have eo := (sum_eq_sum_iff_of_le lo).mp (le_antisymm s1 (c ▸ s2))
    have ei := (sum_eq_sum_iff_of_le up).mp (le_antisymm s2 (c ▸ s1))
    obtain ⟨sB, t, tB, u, uB, u3, t3, ut, ts, sub⟩ := mem_filter.mp hs
    have s3 := outW s hs
    have ex : ((B \ W).filter (A s)).Nonempty := by
      rw [← card_pos]
      have := split s
      have := eo s hs
      omega
    obtain ⟨p, hp⟩ := ex
    obtain ⟨hp, sp⟩ := mem_filter.mp hp
    obtain ⟨pB, pW⟩ := mem_sdiff.mp hp
    rcases F t tB s sB p pB t3 ts sp with h | ⟨x, sx, tp, xp⟩
    · exact pW (mem_filter.mpr ⟨pB, s, sB, t, tB, t3, s3, ts, sp, h⟩)
    have all : ∀ q ∈ W.filter (A s), A t q := by
      intro q hq
      obtain ⟨qW, sq⟩ := mem_filter.mp hq
      have qB := WB qW
      rcases F t tB s sB q qB t3 ts sq with h | ⟨y, -, tq, -⟩
      · have c2 : ({s, t} : Finset V).card ≤ (B.filter (fun y => A y q)).card := by
          have h1 := ei q qW
          have h2 := card_le_card (filter_subset_filter (fun y => A y q) WB)
          have h3 := card_le_two (a := s) (b := t)
          omega
        have e := eq_of_subset_of_card_le h c2
        have : t ∈ B.filter (fun y => A y q) := by rw [e]; simp
        exact (mem_filter.mp this).2
      · exact tq
    have big : insert s (insert p (W.filter (A s))) ⊆ B.filter (A t) := by
      intro z hz
      simp only [mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact mem_filter.mpr ⟨sB, ts⟩
      · exact mem_filter.mpr ⟨pB, tp⟩
      · exact mem_filter.mpr ⟨WB (mem_filter.mp hz).1, all z hz⟩
    have n1 : p ∉ W.filter (A s) := fun h => pW (mem_filter.mp h).1
    have n2 : s ∉ insert p (W.filter (A s)) := by
      simp only [mem_insert, mem_filter, not_or, not_and]
      exact ⟨irr _ _ sp, fun _ h => irr _ _ h rfl⟩
    have h1 := card_le_card (big.trans sx)
    rw [card_insert_of_notMem n2, card_insert_of_notMem n1, ← eo s hs] at h1
    have h2 := card_le_three (a := s) (b := p) (c := x)
    omega
  intro u hu t ht u3 t3 ut
  have ex : ∀ s ∈ B.filter (A t), ∃ x, B.filter (A u) ⊆ {t, s, x} ∧ A u s ∧ A x s := by
    intro s hs
    obtain ⟨sB, ts⟩ := mem_filter.mp hs
    rcases F u hu t ht s sB u3 ut ts with h | h
    · have : s ∈ W := mem_filter.mpr ⟨sB, t, ht, u, hu, u3, t3, ut, ts, h⟩
      rw [WE] at this
      exact (notMem_empty _ this).elim
    · exact h
  obtain ⟨s, hs⟩ : (B.filter (A t)).Nonempty := card_pos.mp (by omega)
  obtain ⟨x, sx, -, -⟩ := ex s hs
  have : B.filter (A t) ⊆ {s, x} := by
    intro z hz
    obtain ⟨zB, tz⟩ := mem_filter.mp hz
    obtain ⟨-, -, uz, -⟩ := ex z hz
    have := sx (mem_filter.mpr ⟨zB, uz⟩)
    simp only [mem_insert, mem_singleton] at this ⊢
    rcases this with h | h | h
    · exact ((irr _ _ tz) h.symm).elim
    · exact .inl h
    · exact .inr h
  have := (card_le_card this).trans card_le_two
  omega

/-- Minimum degree five and `P(1,2,1)`-free forces a bipartite graph. -/
theorem two121 {A : V → V → Prop} {B : Finset V} (o : ∀ x y, A x y → ¬ A y x)
    (deg : ∀ x ∈ B, 5 ≤ (B.filter (A x)).card + (B.filter (fun y => A y x)).card)
    (no : No121 A B) : Col A B 2 := by
  have h1 := rich121 o deg no
  have h2 := rich121 (A := fun x y => A y x) (B := B) (fun x y h => o y x h)
    (fun x hx => (deg x hx).trans (Nat.add_comm _ _).le)
    (fun r hr s hs t ht u hu v hv rt ru rv sv tv a b c d =>
      no v hv u hu t ht s hs r hr tv.symm sv.symm rv.symm ru.symm rt.symm d c b a)
  refine ⟨fun x => if 3 ≤ (B.filter (A x)).card then 0 else 1, ?_, ?_⟩
  · intro x _
    dsimp only
    split_ifs <;> omega
  · intro x hx y hy a
    dsimp only
    have dx := deg x hx
    have dy := deg y hy
    split_ifs with p q q
    · exact (h1 x hx y hy p q a).elim
    · omega
    · omega
    · exact (h2 y hy x hx (by omega) (by omega) a).elim

theorem p121 (A : V → V → Prop) (S : Finset V) (o : ∀ x y, A x y → ¬ A y x)
    (high : ¬ Col A S 5) : ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, ∃ u ∈ S, ∃ v ∈ S,
      [r, s, t, u, v].Nodup ∧ A r s ∧ A t s ∧ A u t ∧ A u v := by
  obtain ⟨B, sub, -, bad, deg⟩ := crit o high
  by_contra none
  refine bad ?_
  obtain ⟨f, lt, pr⟩ := two121 o deg (by
    intro r hr s hs t ht u hu v hv rt ru rv sv tv a b c d
    have irr : ∀ x y, A x y → x ≠ y := by
      rintro x y h rfl
      exact o _ _ h h
    have su : s ≠ u := by
      rintro rfl
      exact o _ _ b c
    refine none ⟨r, sub hr, s, sub hs, t, sub ht, u, sub hu, v, sub hv, ?_, a, b, c, d⟩
    simp [irr _ _ a, (irr _ _ b).symm, (irr _ _ c).symm, irr _ _ d, rt, ru, rv, su, sv, tv])
  exact ⟨f, fun x hx => (lt x hx).trans (by omega), pr⟩

theorem p211 (A : V → V → Prop) (S : Finset V) (o : ∀ x y, A x y → ¬ A y x)
    (high : ¬ Col A S 5) : ∃ r ∈ S, ∃ s ∈ S, ∃ t ∈ S, ∃ u ∈ S, ∃ v ∈ S,
      [r, s, t, u, v].Nodup ∧ A r s ∧ A s t ∧ A u t ∧ A u v := by
  obtain ⟨B, sub, -, bad, deg⟩ := crit o high
  by_contra none
  have irr : ∀ x y, A x y → x ≠ y := by
    rintro x y h rfl
    exact o _ _ h h
  have G : ∀ r ∈ B, ∀ s ∈ B, ∀ t ∈ B, ∀ u ∈ B, u ≠ r → u ≠ s → A r s → A s t → A u t →
      B.filter (A u) ⊆ {r, s, t} := by
    intro r hr s hs t ht u hu ur us a b c v hv
    obtain ⟨vB, d⟩ := mem_filter.mp hv
    by_contra out
    simp only [mem_insert, mem_singleton, not_or] at out
    obtain ⟨vr, vs, vt⟩ := out
    have rt : r ≠ t := by
      rintro rfl
      exact o _ _ a b
    refine none ⟨r, sub hr, s, sub hs, t, sub ht, u, sub hu, v, sub vB, ?_, a, b, c, d⟩
    simp [irr _ _ a, irr _ _ b, (irr _ _ c).symm, irr _ _ d, rt, ur.symm, us.symm, Ne.symm vr,
      Ne.symm vs, Ne.symm vt]
  set N := B.filter (fun x => (B.filter (fun y => A y x)).Nonempty) with hN
  have NB : N ⊆ B := filter_subset _ _
  have highN : ¬ Col A N 4 := by
    rintro ⟨f, lt, pr⟩
    refine bad ⟨fun x => if x ∈ N then f x else 4, ?_, ?_⟩
    · intro x _
      dsimp only
      split_ifs with h
      · exact (lt x h).trans (by omega)
      · omega
    · intro x hx y hy a
      have yN : y ∈ N := mem_filter.mpr ⟨hy, x, mem_filter.mpr ⟨hx, a⟩⟩
      dsimp only
      rw [if_pos yN]
      split_ifs with h
      · exact pr x h y yN a
      · have := lt y yN
        omega
  obtain ⟨C, CN, Cne, -, degC⟩ := crit o highN
  have CB : C ⊆ B := CN.trans NB
  -- two in-neighbours of `t` lying in `N`
  have four : ∀ t ∈ B, ∀ s ∈ N, ∀ s' ∈ N, s ≠ s' → A s t → A s' t → 4 ≤ (B.filter (A s)).card →
      A s s' ∧ 4 ≤ (B.filter (A s')).card := by
    intro t ht s hs s' hs' ne a a' big
    have only : B.filter (fun y => A y s') ⊆ {s} := by
      intro r hr
      obtain ⟨rB, rs⟩ := mem_filter.mp hr
      by_contra h
      rw [mem_singleton] at h
      have := card_le_card (G r rB s' (NB hs') t ht s (NB hs) (Ne.symm h) ne rs a' a)
      have := card_le_three (a := r) (b := s') (c := t)
      omega
    obtain ⟨r, hr⟩ := (mem_filter.mp hs').2
    have e := mem_singleton.mp (only hr)
    subst e
    refine ⟨(mem_filter.mp hr).2, ?_⟩
    have := card_le_card only
    rw [card_singleton] at this
    have := deg s' (NB hs')
    omega
  have le3 : ∀ t ∈ B, ∀ s ∈ N, ∀ s' ∈ N, s ≠ s' → A s t → A s' t → (B.filter (A s)).card ≤ 3 := by
    intro t ht s hs s' hs' ne a a'
    by_contra h
    obtain ⟨x, y⟩ := four t ht s hs s' hs' ne a a' (by omega)
    exact o _ _ x (four t ht s' hs' s hs ne.symm a' a y).1
  have two : ∀ t ∈ B, ∀ s ∈ N, ∀ s' ∈ N, s ≠ s' → A s t → A s' t →
      2 ≤ ((B.filter (fun y => A y s')).erase s).card → B.filter (A s) ⊆ {s', t} := by
    intro t ht s hs s' hs' ne a a' big v hv
    obtain ⟨r, hr, q, hq, rq⟩ := one_lt_card.mp (show 1 < _ from big)
    obtain ⟨rs, hr⟩ := mem_erase.mp hr
    obtain ⟨qs, hq⟩ := mem_erase.mp hq
    obtain ⟨rB, ra⟩ := mem_filter.mp hr
    obtain ⟨qB, qa⟩ := mem_filter.mp hq
    have h1 := G r rB s' (NB hs') t ht s (NB hs) rs.symm ne ra a' a hv
    have h2 := G q qB s' (NB hs') t ht s (NB hs) qs.symm ne qa a' a hv
    simp only [mem_insert, mem_singleton] at h1 h2 ⊢
    rcases h1 with h | h | h
    · rcases h2 with h' | h' | h'
      · exact (rq (h.symm.trans h')).elim
      · exact .inl h'
      · exact .inr h'
    · exact .inl h
    · exact .inr h
  have half : ∀ t ∈ B, ∀ s ∈ N, ∀ s' ∈ N, s ≠ s' → A s t → A s' t → ¬ A s s' →
      (B.filter (A s)).card ≤ 1 ∧ (B.filter (A s')).card ≤ 2 := by
    intro t ht s hs s' hs' ne a a' na
    have l' := le3 t ht s' hs' s hs ne.symm a' a
    have d' := deg s' (NB hs')
    have nm : s ∉ B.filter (fun y => A y s') := fun h => na (mem_filter.mp h).2
    have h1 := two t ht s hs s' hs' ne a a' (by rw [erase_eq_of_notMem nm]; omega)
    have h2 : B.filter (A s) ⊆ {t} := by
      intro v hv
      have := h1 hv
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with h | h
      · exact (na (h ▸ (mem_filter.mp hv).2)).elim
      · exact h
    have h3 := card_le_card h2
    rw [card_singleton] at h3
    have d := deg s (NB hs)
    have e := pred_card_le_card_erase (s := B.filter (fun y => A y s)) (a := s')
    have h4 := two t ht s' hs' s hs ne.symm a' a (by omega)
    exact ⟨h3, (card_le_card h4).trans card_le_two⟩
  have pair : ∀ t ∈ B, ∀ s ∈ N, ∀ s' ∈ N, s ≠ s' → A s t → A s' t →
      (B.filter (A s)).card ≤ 2 ∧ ((B.filter (A s)).card ≤ 1 ∨ (B.filter (A s')).card ≤ 1) := by
    intro t ht s hs s' hs' ne a a'
    by_cases h : A s s'
    · obtain ⟨x, y⟩ := half t ht s' hs' s hs ne.symm a' a (o _ _ h)
      exact ⟨y, .inr x⟩
    · obtain ⟨x, -⟩ := half t ht s hs s' hs' ne a a' h
      exact ⟨by omega, .inl x⟩
  have mono : ∀ x, (C.filter (A x)).card ≤ (B.filter (A x)).card := fun x =>
    card_le_card (filter_subset_filter _ CB)
  set O := C.filter (fun x => 3 ≤ (C.filter (A x)).card) with hO
  have OC : O ⊆ C := filter_subset _ _
  have single : ∀ c ∈ O, ∀ t ∈ C, A c t → (C.filter (fun y => A y t)).card ≤ 1 := by
    intro c hc t ht a
    by_contra h
    obtain ⟨hcC, c3⟩ := mem_filter.mp hc
    obtain ⟨s, hs, sc⟩ := exists_mem_ne (Nat.lt_of_not_le h) c
    obtain ⟨sC, st⟩ := mem_filter.mp hs
    have := (pair t (CB ht) c (CN hcC) s (CN sC) sc.symm a st).1
    have := mono c
    omega
  have OE : O = ∅ := by
    by_contra ne
    have up : ∀ v ∈ O, (O.filter (fun y => A y v)).card ≤ 1 := by
      intro v hv
      rcases (O.filter (fun y => A y v)).eq_empty_or_nonempty with e | ⟨c, hc⟩
      · rw [e]; simp
      · obtain ⟨cO, cv⟩ := mem_filter.mp hc
        exact (card_le_card (filter_subset_filter _ OC)).trans (single c cO v (OC hv) cv)
    have lo : ∀ v ∈ O, 3 ≤ (O.filter (A v)).card := by
      intro v hv
      refine (mem_filter.mp hv).2.trans (card_le_card ?_)
      intro t ht
      obtain ⟨tC, vt⟩ := mem_filter.mp ht
      have := single v hv t tC vt
      have := degC t tC
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨tC, by omega⟩, vt⟩
    have s1 := sum_le_sum lo
    have s2 := sum_le_sum up
    rw [dbl A O] at s1
    simp only [sum_const, smul_eq_mul] at s1 s2
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    omega
  have up : ∀ v ∈ C, (C.filter (A v)).card ≤ 2 := by
    intro v hv
    by_contra h
    have : v ∈ O := mem_filter.mpr ⟨hv, by omega⟩
    rw [OE] at this
    exact notMem_empty _ this
  have lo : ∀ v ∈ C, 2 ≤ (C.filter (fun y => A y v)).card := by
    intro v hv
    have := up v hv
    have := degC v hv
    omega
  have s1 := sum_le_sum lo
  have s2 := sum_le_sum up
  have eq2 := (sum_eq_sum_iff_of_le up).mp (le_antisymm s2 (dbl A C ▸ s1))
  obtain ⟨t, ht⟩ := Cne
  obtain ⟨s, hs, s', hs', ne⟩ := one_lt_card.mp (show 1 < _ from lo t ht)
  obtain ⟨sC, a⟩ := mem_filter.mp hs
  obtain ⟨sC', a'⟩ := mem_filter.mp hs'
  have e1 := eq2 s sC
  have e2 := eq2 s' sC'
  have m1 := mono s
  have m2 := mono s'
  rcases (pair t (CB ht) s (CN sC) s' (CN sC') ne a a').2 with h | h <;> omega

end CLBurrThree
end

section
/-! CL-BURR-R17: Burr's bound for every oriented tree of order at most seven, no hypotheses. -/

namespace BurrSeven
open Finset SimpleGraph BurrMixed BurrPaths
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

theorem in5_of {V : Type} {S : Finset V} {r s t u v : V} (n : [r, s, t, u, v].Nodup)
    (mr : r ∈ S) (ms : s ∈ S) (mt : t ∈ S) (mu : u ∈ S) (mv : v ∈ S) : In5 S r s t u v := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at n
  obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := n
  exact ⟨⟨ab, ac, ad, ae, bc, bd, be, cd, ce, de⟩, mr, ms, mt, mu, mv⟩

theorem p211Field {V : Type} (A : V → V → Prop) (S : Finset V) (o : Asym A) (h : ¬ Paint A S 5) :
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A s t ∧ A u t ∧ A u v := by
  obtain ⟨r, mr, s, ms, t, mt, u, mu, v, mv, n, a⟩ := CLBurrThree.p211 A S o h
  exact ⟨r, s, t, u, v, in5_of n mr ms mt mu mv, a⟩

theorem p121Field {V : Type} (A : V → V → Prop) (S : Finset V) (o : Asym A) (h : ¬ Paint A S 5) :
    ∃ r s t u v, In5 S r s t u v ∧ A r s ∧ A t s ∧ A u t ∧ A u v := by
  obtain ⟨r, mr, s, ms, t, mt, u, mu, v, mv, n, a⟩ := CLBurrThree.p121 A S o h
  exact ⟨r, s, t, u, v, in5_of n mr ms mt mu mv, a⟩

/-- Burr's conjecture for `2 ≤ k ≤ 7`. -/
theorem burrSeven (k : ℕ) (hk : 2 ≤ k) (small : k ≤ 7) (V : Type) [Fintype V] (D : Digraph V)
    (hc : ((2 * k - 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (tree : IsOrientedTree T) : ContainsSubdigraph D T :=
  burrThroughSevenTwo { p211 := p211Field, p121 := p121Field } k hk small V D hc T tree

end BurrSeven
end
