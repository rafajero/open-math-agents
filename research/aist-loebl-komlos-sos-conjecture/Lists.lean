import Erdos548
/-!
# Lists for the two colors in the permutation proof
LKS-16 by @rafajero with Codex. Adapted from Erdos548.lean,
github.com/tadamcz/erdos548, blob 393c2e60a872d00f4a9df6b40fbb2a518eff18dc.
Proof of the unrestricted case by GPT-6 Astra in the FrontierMath
Erdős benchmark. Apache 2.0. See ES-NOTICE.md and ES-LICENSE.
-/
open SimpleGraph Erdos548 Finset
namespace LKS.Lists
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {U V : Type} [DecidableEq V]

def mark (G : SimpleGraph V) (L : Bool → Finset V) (i : Bool) (x y : V) :=
  x ∈ L i ∧ y ∈ L (!i) ∧ G.Adj x y

def family (T : SimpleGraph U) (r : U) (c : U → Bool)
    (G : SimpleGraph V) (L : Bool → Finset V) (b : V) (X : Finset V) :=
  ∃ f : T.Copy G, f r = b ∧ (∀ x, f x ∈ L (c x)) ∧ ∀ x, f x ∈ insert b X

noncomputable def count (T : SimpleGraph U) (r : U) (c : U → Bool)
    (G : SimpleGraph V) (L : Bool → Finset V) (l : List V) :=
  fullWordCount l (mark G L (c r)) (family T r c G L)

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

lemma dropWeight [Fintype U] (f : U → ℕ) (r : U) [Fintype ({r}ᶜ : Set U)] :
    (∑ x : ({r}ᶜ : Set U), f x.val) + f r = ∑ x, f x := by
  classical
  rw [← sum_subtype (univ.erase r) (fun x => by simp) f, sum_erase_add _ _ (mem_univ r)]

/-- Rooted permutation inequality. The two extra terms on the left pay
for one vertex of each color in the initial edge. -/
lemma aux [Fintype V] (G : SimpleGraph V) (L : Bool → Finset V)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) (t : ℕ) :
    ∀ (U : Type) [Fintype U] (T : SimpleGraph U) (r : U) (_hT : T.IsTree)
      (_ht : Fintype.card U=t) (_ht2 : 2 ≤ t) (c : U → Bool)
      (_part : ∀ x y, T.Adj x y → c y = !c x),
      fullWordCount l (mark G L (c r)) (fun _ _ => True) +
        ((L false).card + (L true).card) * (l.length-1).factorial ≤
      count T r c G L l + ∑ x, (L (!c x)).card * (l.length-1).factorial := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro U _ T r hT ht ht2 c part
    classical
    have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨s,hrs⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    by_cases htbase : t=2
    · obtain ⟨ok,cost⟩ := two T r s hrs (ht.trans htbase) c (part r s hrs) G L l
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
      have move : count (T.induce A) a d G L l ≤
          count T r c G L l + (L (c s)).card * (l.length-1).factorial := by
        apply transfer _ _ _ _ _ _ hl hall
        · rintro b R ⟨f,fr,fc,_⟩
          exact fr ▸ fc a
        intro q hq k hk hs j hjk hj
        exact leafStep T r s hrs hleaf c flip G L q (hq.nodup_iff.mpr hl)
          k (by rwa [hq.length_eq]) hs j hjk hj
      have rev : fullWordCount l (mark G L (c r)) (fun _ _ => True) =
          fullWordCount l (mark G L (d a)) (fun _ _ => True) := by
        rw [flip]
        exact reverseBase L (c s) G l hl hall
      have cost : (∑ i : A, (L (!d i)).card * (l.length-1).factorial) +
          (L (c s)).card * (l.length-1).factorial =
          ∑ i, (L (!c i)).card * (l.length-1).factorial := by
        have h := dropWeight (fun i => (L (!c i)).card * (l.length-1).factorial) r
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
      have step : count (T.induce A) a d G L l + count (T.induce B) b e G L l ≤
          fullWordCount l (mark G L (c r)) (fun _ _ => True) +
          (L (c r)).card * (l.length-1).factorial + count T r c G L l := by
        unfold count
        change fullWordCount l (mark G L (c r)) _ + fullWordCount l (mark G L (c r)) _ ≤ _
        apply glueCount l hl
        · rintro x R ⟨g,gr,gc,_⟩
          exact gr ▸ gc b
        · rintro x R ⟨f,fr,fc,span⟩
          exact ⟨f.comp (Copy.induce T A),fr,fun i => fc i.val,fun i => span i.val⟩
        exact glue c L T G A r hr hsep
      have cost : (∑ i : A, (L (!d i)).card * (l.length-1).factorial) +
          (∑ i : B, (L (!e i)).card * (l.length-1).factorial) =
          (∑ i, (L (!c i)).card * (l.length-1).factorial) +
          (L (!c r)).card * (l.length-1).factorial := by
        apply splitWeight (fun i => (L (!c i)).card * (l.length-1).factorial) A B r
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

variable [Fintype U] [DecidableEq U] [Fintype V]

/-- Rooted inequality (6) of Next.md. The lists can overlap. -/
theorem rooted (T : SimpleGraph U) (hT : T.IsTree) (two : 2 ≤ Fintype.card U)
    (r : U) (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) * (l.length-1).factorial ≤
      count T r (fun i => decide (i ∈ A)) G (fun b => if b then X else Y) l +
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
  have h := aux G L l hl hall _ U T r hT rfl two c flip
  have rev : fullWordCount l (mark G L (c r)) (fun _ _ => True) =
      fullWordCount l (mark G L true) (fun _ _ => True) := by
    cases c r
    · exact reverseBase L true G l hl hall
    rfl
  have ini : fullWordCount l (mark G L true) (fun _ _ => True) =
      (l.length-1).factorial * (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) := by
    rw [initial L true G l hl hall]
    congr 1
    apply sum_congr (show L true = X from rfl)
    intro x _
    congr 1
    ext z
    simp [L,and_comm]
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
  change _ + (Y.card + X.card)*(l.length-1).factorial ≤ count T r c G L l + _ at h
  change _ ≤ count T r c G L l + _
  omega

/-- A missing copy with prescribed, possibly overlapping lists on the
two colors forces an upper bound on the number of ordered edges. -/
theorem bound (T : SimpleGraph U) (hT : T.IsTree) (two : 2 ≤ Fintype.card U)
    (A : Finset U) (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (fail : ¬ ∃ f : T.Copy G, (∀ i ∈ A, f i ∈ X) ∧ ∀ i ∈ Aᶜ, f i ∈ Y) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) ≤ (Aᶜ.card-1)*X.card + (A.card-1)*Y.card := by
  classical
  let l : List V := univ.toList
  have hl : l.Nodup := nodup_toList _
  have hall (x : V) : x ∈ l := by simp [l]
  obtain ⟨r⟩ := hT.connected.nonempty
  have hb := rooted T hT two r A part G X Y l hl hall
  have zero : count T r (fun i => decide (i ∈ A)) G (fun b => if b then X else Y) l = 0 := by
    unfold count fullWordCount
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨q,k⟩ hp
    obtain ⟨_,_,b,z,_,_,f,_,fc,_⟩ := (mem_fullGoodWordCuts _ _ _ _ _).mp hp
    apply fail
    exact ⟨f,fun i hi => by simpa [hi] using fc i,
      fun i hi => by simpa [mem_compl.mp hi] using fc i⟩
  rw [zero,zero_add] at hb
  exact Nat.le_of_mul_le_mul_right hb (Nat.factorial_pos _)

end LKS.Lists
