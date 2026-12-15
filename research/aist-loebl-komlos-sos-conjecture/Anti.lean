import Lists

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
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {U V : Type} [DecidableEq V]

/-- Read a host arc at its source or at its sink. -/
def arc (D : V → V → Prop) (i : Bool) (x y : V) : Prop :=
  if i then D x y else D y x

omit [DecidableEq V] in
lemma reverseArc (D : V → V → Prop) (i : Bool) (x y : V) :
    arc D (!i) x y = arc D i y x := by cases i <;> rfl

omit [DecidableEq V] in
lemma ne (D : V → V → Prop) (hD : ∀ x, ¬D x x) (i : Bool) {x y : V}
    (h : arc D i x y) : x ≠ y := by
  rintro rfl
  cases i <;> exact hD _ h

def mark (D : V → V → Prop) (L : Bool → Finset V) (i : Bool) (x y : V) :=
  x ∈ L i ∧ y ∈ L (!i) ∧ arc D i x y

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

omit [DecidableEq V] in
/-- Every loopless directed relation with strictly more than (w−2)n
arcs contains every antidirected tree of order w ≥ 2, with its specified
orientation. Both directions on one pair may occur. The density
hypothesis already excludes the empty host. -/
theorem embed (T : SimpleGraph U) (tree : T.IsTree) (two : 2 ≤ Fintype.card U)
    (c : U → Bool) (part : ∀ x y, T.Adj x y → c y = !c x)
    (D : V → V → Prop) [DecidableRel D] (hD : ∀ x, ¬D x x)
    (many : (Fintype.card U - 2) * Fintype.card V < ∑ x, (univ.filter (D x)).card) :
    ∃ f : U ↪ V, ∀ x y, T.Adj x y → c x = true → D (f x) (f y) := by
  classical
  let A := univ.filter fun i => c i = true
  have mem (i) : i ∈ A ↔ c i = true := by simp [A]
  have colors (x y) (e : T.Adj x y) : x ∈ A ↔ y ∉ A := by
    rw [mem,mem,part x y e]
    cases c x <;> simp
  have : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp two
  obtain ⟨r⟩ := tree.connected.nonempty
  obtain ⟨s,e⟩ := tree.connected.preconnected.exists_adj_of_nontrivial r
  have nonempty : A.Nonempty ∧ Aᶜ.Nonempty := by
    by_cases h : r ∈ A
    · exact ⟨⟨r,h⟩,⟨s,mem_compl.mpr ((colors _ _ e).mp h)⟩⟩
    exact ⟨⟨s,(colors _ _ e.symm).mpr h⟩,⟨r,mem_compl.mpr h⟩⟩
  have sum : Aᶜ.card - 1 + (A.card - 1) = Fintype.card U - 2 := by
    have a := card_pos.mpr nonempty.1
    have b := card_pos.mpr nonempty.2
    have := card_add_card_compl A
    omega
  by_contra fail
  apply many.not_ge
  have le := bound T tree two A colors D hD univ univ (by
    rintro ⟨f,_,_,fa⟩
    exact fail ⟨f,fun x y e hx => fa x y e ((mem x).mpr hx)⟩)
  rw [← Nat.add_mul,sum,card_univ] at le
  exact le

end LKS.Anti
