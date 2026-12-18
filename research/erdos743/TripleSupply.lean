import Mathlib

/-!
# Rainbow matching, path changes and grouped supply in tree packing
Erdős 743, BF04. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
The concentration lemmas apply to a fixed board. They do not assert
that every packed family admits three disjoint leaf edges. The numerical
conditions of EvenSupply.choose must be checked in an application.
The definitions in E743.Transport come from our BranchTransport.lean,
commit 0c5857ea6f6e41e841705c254c43b8a216c1e1ab.
-/

namespace E743.Triple
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]

structure Board (V I : Type) where
  edge : V → V → I → Prop
  symm : ∀ {x y i}, edge x y i → edge y x i
  ne : ∀ {x y i}, edge x y i → x ≠ y
  only : ∀ {x y i j}, edge x y i → edge x y j → i = j

variable (B : Board V I)

def Free (S : Finset V) (D : Finset I) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ a b i, B.edge a b i ∧ a ∉ S ∧ b ∉ S ∧ i ∉ D ∧
      Free (insert a (insert b S)) (insert i D) n

def Rich (z : V) (k : ℕ) : Prop :=
  ∃ J : Finset I, k ≤ J.card ∧ ∀ i ∈ J, ∃ v, B.edge z v i

theorem fresh {z : V} {k : ℕ} (h : Rich B z k) (S : Finset V) (D : Finset I)
    (bound : S.card + D.card < k) :
    ∃ v i, B.edge z v i ∧ v ∉ S ∧ i ∉ D := by
  classical
  obtain ⟨J, size, inc⟩ := h
  have hs : ∀ i ∈ J \ D, ∃ v, B.edge z v i := fun i hi => inc i (mem_sdiff.mp hi).1
  by_contra! bad
  have : Nonempty V := ⟨z⟩
  choose! f hf using hs
  have le : (J \ D).card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      by_contra hn
      exact (mem_sdiff.mp hi).2 (bad _ _ (hf i hi) hn)
    · intro i hi j hj eq
      exact B.only (eq ▸ hf i hi : B.edge z (f j) i) (hf j hj)
  have sub : J ⊆ J \ D ∪ D := by intro i hi; simp; tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

theorem liftOne {z : V} {k n : ℕ} (rich : Rich B z k)
    (S : Finset V) (D : Finset I) (hz : z ∉ S)
    (size : S.card + D.card + 3*n < k) (h : Free B (insert z S) D n) :
    Free B S D (n+1) := by
  induction n generalizing S D with
  | zero =>
    obtain ⟨v,i,e,hv,hi⟩ := fresh B rich S D (by omega)
    exact ⟨z,v,i,e,hz,hv,hi,trivial⟩
  | succ n ih =>
    obtain ⟨x,y,i,e,hx,hy,hi,rest⟩ := h
    simp only [mem_insert, not_or] at hx hy
    refine ⟨x,y,i,e,hx.2,hy.2,hi,ih _ _ ?_ ?_ ?_⟩
    · simp [hz,Ne.symm hx.1,Ne.symm hy.1]
    · have := card_insert_le x (insert y S)
      have := card_insert_le y S
      have := card_insert_le i D
      omega
    · rw [insert_comm z x, insert_comm z y]
      exact rest

theorem greedy {J : Finset I} {k : ℕ}
    (has : ∀ i ∈ J, ∃ x y, B.edge x y i)
    (low : ∀ z, ¬Rich B z (k+1)) (S : Finset V) (D : Finset I) (n : ℕ)
    (size : (S.card + 2*n)*k + (D.card + n) < J.card) :
    Free B S D (n+1) := by
  classical
  have step (U : Finset V) (A : Finset I) (room : U.card*k + A.card < J.card) :
      ∃ a b i, B.edge a b i ∧ a ∉ U ∧ b ∉ U ∧ i ∉ A := by
    let F := fun z => J.filter fun i => ∃ y, B.edge z y i
    have small (z : V) (_ : z ∈ U) : (F z).card ≤ k := by
      by_contra! large
      exact low z ⟨F z,large,fun i hi => (mem_filter.mp hi).2⟩
    have cnt := card_biUnion_le_card_mul U F k small
    have hl := card_union_le (U.biUnion F) A
    obtain ⟨i,hj,avoid⟩ := exists_mem_notMem_of_card_lt_card
      (show (U.biUnion F ∪ A).card < J.card by omega)
    obtain ⟨a,b,e⟩ := has i hj
    simp only [mem_union, not_or] at avoid
    exact ⟨a,b,i,e,fun ha => avoid.1 (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hj,b,e⟩⟩),
      fun hb => avoid.1 (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hj,a,B.symm e⟩⟩),avoid.2⟩
  induction n generalizing S D with
  | zero =>
    obtain ⟨a,b,i,e,ha,hb,hi⟩ := step S D (by simpa using size)
    exact ⟨a,b,i,e,ha,hb,hi,trivial⟩
  | succ n ih =>
    have le := Nat.mul_le_mul_right k (show S.card ≤ S.card + 2*(n+1) by omega)
    obtain ⟨a,b,i,e,ha,hb,hi⟩ := step S D (by omega)
    refine ⟨a,b,i,e,ha,hb,hi,ih _ _ ?_⟩
    have := card_insert_le a (insert b S)
    have := card_insert_le b S
    have := card_insert_le i D
    have := Nat.mul_le_mul_right k (show (insert a (insert b S)).card + 2*n ≤
      S.card + 2*(n+1) by omega)
    omega

theorem first {J : Finset I} (has : ∀ i ∈ J, ∃ x y, B.edge x y i)
    (size : 27 ≤ J.card) (fail : ¬Free B ∅ ∅ 3) :
    ∃ z, Rich B z 7 ∧ ¬Free B {z} ∅ 2 := by
  by_cases z : ∃ v, Rich B v 7
  · obtain ⟨v,hv⟩ := z
    exact ⟨v,hv,fun h => fail (liftOne B hv ∅ ∅ (by simp) (n := 2) (by simp) h)⟩
  · push Not at z
    exact (fail (greedy B (k := 6) has z ∅ ∅ 2 (by simp; omega))).elim


def Hit (z : V) (i : I) := ∃ x y, B.edge x y i ∧ x ≠ z ∧ y ≠ z

theorem cross {z : V} (fail : ¬Free B {z} ∅ 2)
    {a b c d : V} {i j : I} (e : B.edge a b i) (f : B.edge c d j)
    (ha : a ≠ z) (hb : b ≠ z) (hc : c ≠ z) (hd : d ≠ z) (h : j ≠ i) :
    c = a ∨ c = b ∨ d = a ∨ d = b := by
  by_contra! t
  exact fail ⟨a,b,i,e,by simpa using ha,by simpa using hb,by simp,c,d,j,f,
    by simp [t.1,t.2.1,hc],by simp [t.2.2.1,t.2.2.2,hd],by simpa using h,trivial⟩

theorem forked {z : V} (fail : ¬Free B {z} ∅ 2)
    {i j : I} (p : Hit B z i) (q : Hit B z j) (d : i ≠ j) :
    ∃ w a b, w ≠ z ∧ a ≠ z ∧ b ≠ z ∧ B.edge w a i ∧ B.edge w b j := by
  obtain ⟨a,b,e,ha,hb⟩ := p
  obtain ⟨c,r,f,hc,hr⟩ := q
  rcases cross B fail e f ha hb hc hr d.symm with h|h|h|h
  · subst c; exact ⟨a,b,r,ha,hb,hr,e,f⟩
  · subst c; exact ⟨b,a,r,hb,ha,hr,B.symm e,f⟩
  · subst r; exact ⟨a,b,c,ha,hb,hc,e,B.symm f⟩
  · subst r; exact ⟨b,a,c,hb,ha,hc,B.symm e,B.symm f⟩

theorem star {z : V} (fail : ¬Free B {z} ∅ 2) {J : Finset I}
    (many : 4 ≤ J.card) (inc : ∀ i ∈ J, Hit B z i) :
    ∃ w, w ≠ z ∧ ∀ x y i, B.edge x y i → x ≠ z → y ≠ z → x = w ∨ y = w := by
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (show 1 < J.card by omega)
  obtain ⟨w,a,b,hw,ha,hb,e,f⟩ := forked B fail (inc i hi) (inc j hj) d
  have nab : a ≠ b := by rintro rfl; exact d (B.only e f)
  have third {k : I} (hk : k ≠ i) (hl : k ≠ j)
      {x y : V} (g : B.edge x y k) (hx : x ≠ z) (hy : y ≠ z)
      (nx : x ≠ w) (ny : y ≠ w) : B.edge a b k := by
    have u := cross B fail e g hw ha hx hy hk
    have v := cross B fail f g hw hb hx hy hl
    grind [Board.symm]
  have outside (k : I) : ∃ l ∈ J, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    obtain ⟨l,h,m⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i,j,k} : Finset I).card < J.card from lt_of_le_of_lt card_le_three many)
    simp only [mem_insert,mem_singleton,not_or] at m
    exact ⟨l,h,m⟩
  have centered {k : I} (hk : k ≠ i) (hl : k ≠ j)
      {x y : V} (g : B.edge x y k) (hx : x ≠ z) (hy : y ≠ z) :
      x = w ∨ y = w := by
    by_contra! ng
    have ab := third hk hl g hx hy ng.1 ng.2
    obtain ⟨l,m,li,lj,lk⟩ := outside k
    obtain ⟨r,s,t,hr,hs⟩ := inc l m
    by_cases rw : r = w
    · subst r
      rcases cross B fail ab t ha hb hw hs lk with h|h|h|h
      · exact B.ne e h
      · exact B.ne f h
      · subst s; exact li (B.only t e)
      · subst s; exact lj (B.only t f)
    by_cases sw : s = w
    · subst s
      rcases cross B fail ab (B.symm t) ha hb hw hr lk with h|h|h|h
      · exact B.ne e h
      · exact B.ne f h
      · subst r; exact li (B.only (B.symm t) e)
      · subst r; exact lj (B.only (B.symm t) f)
    exact lk (B.only (third li lj t hr hs rw sw) ab)
  have spoke (k : I) (m : k ∈ J) : ∃ u, B.edge w u k ∧ u ≠ z := by
    by_cases ki : k = i
    · subst k; exact ⟨a,e,ha⟩
    by_cases kj : k = j
    · subst k; exact ⟨b,f,hb⟩
    obtain ⟨r,s,t,hr,hs⟩ := inc k m
    rcases centered ki kj t hr hs with rfl|rfl
    · exact ⟨s,t,hs⟩
    · exact ⟨r,B.symm t,hr⟩
  refine ⟨w,hw,?_⟩
  intro x y k edge hx hy
  by_contra! t
  have : Nonempty V := ⟨w⟩
  choose! u hu hv using spoke
  have hcard : (J.erase k).card ≤ ({x,y} : Finset V).card := by
    apply card_le_card_of_injOn u
    · intro l hl
      obtain ⟨lk,lj⟩ := mem_erase.mp hl
      have c := cross B fail edge (hu l lj) hx hy hw (hv l lj) lk
      simp only [SetLike.mem_coe,mem_insert,mem_singleton]
      grind
    · intro r hr s hs eq
      exact B.only (eq ▸ hu r (mem_erase.mp hr).2 : B.edge w (u s) r)
        (hu s (mem_erase.mp hs).2)
  have := @card_le_two V _ x y
  have := card_le_card (show J ⊆ insert k (J.erase k) by intro l h; simp; tauto)
  have := card_insert_le k (J.erase k)
  omega

end E743.Triple

namespace E743.Triple
open Finset
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable (B : Board V I)

theorem avoidRich {z w : V} (zw : z ≠ w) (hz : Rich B z 7) (hw : Rich B w 4)
    {i : I} {x y : V} (e : B.edge x y i) (hx : x ≠ z) (hy : y ≠ z)
    (ux : x ≠ w) (uy : y ≠ w) (hwo : ∀ u j, B.edge w u j → u ≠ z) :
    Free B ∅ ∅ 3 := by
  apply liftOne B hz ∅ ∅ (by simp) (n := 2) (by simp)
  obtain ⟨v,j,hv,m,t⟩ := fresh B hw {x,y} {i}
    (by rw [card_singleton]; have := @card_le_two V _ x y; omega)
  simp only [mem_insert,mem_singleton,not_or] at m t
  exact ⟨x,y,i,e,by simpa using hx,by simpa using hy,by simp,
    w,v,j,hv,by simp [zw.symm,ux.symm,uy.symm],by simp [m.1,m.2,hwo v j hv],by simpa using t,trivial⟩

/-- A palette test. At most three surviving colours, or a second covering site. -/
theorem classify {J : Finset I} (has : ∀ i ∈ J, ∃ x y, B.edge x y i)
    (size : 27 ≤ J.card) (fail : ¬Free B ∅ ∅ 3) :
    ∃ z, Rich B z 7 ∧ ((∃ W : Finset I, W.card ≤ 3 ∧
      ∀ i ∈ J, Hit B z i → i ∈ W) ∨
    ∃ w, w ≠ z ∧ ∀ x y i, B.edge x y i → x ≠ z → y ≠ z → x = w ∨ y = w) := by
  classical
  obtain ⟨z,hz,nop⟩ := first B has size fail
  refine ⟨z,hz,?_⟩
  let W := J.filter (Hit B z)
  rcases le_or_gt W.card 3 with few|many
  · exact Or.inl ⟨W,few,fun i j h => mem_filter.mpr ⟨j,h⟩⟩
  exact Or.inr (star B nop (J := W) many (fun i hi => (mem_filter.mp hi).2))

/-- Weight can count actual leaf edges of each row. load counts the
incidences at one site, including those lost when y is deleted. -/
theorem density {J : Finset I} (has : ∀ i ∈ J, ∃ x y, B.edge x y i)
    (size : 27 ≤ J.card) (mass : I → ℕ) (load : V → I → ℕ)
    (y : V) (m : ℕ) (cap : ∀ x, ∑ i ∈ J, load x i ≤ m)
    (many : 3*m < ∑ i ∈ J, mass i)
    (spread : ∀ z (W : Finset I), W.card ≤ 3 →
      (∀ i ∈ J, Hit B z i → i ∈ W) → False)
    (cover : ∀ z w, z ≠ w →
      (∀ x y i, B.edge x y i → x ≠ z → y ≠ z → x = w ∨ y = w) →
      ∀ i ∈ J, mass i ≤ load y i + load z i + load w i) :
    Free B ∅ ∅ 3 := by
  by_contra fail
  obtain ⟨z,_,⟨W,k,h⟩|⟨w,ne,c⟩⟩ := classify B has size fail
  · exact spread z W k h
  have le := sum_le_sum (cover z w ne.symm c)
  rw [sum_add_distrib,sum_add_distrib] at le
  have := cap y
  have := cap z
  have := cap w
  omega

theorem crowded (J : Finset I) (cost : I → ℕ) (F : Finset I) (bad : F ⊆ J)
    (price : ∀ i ∈ F, 4 ≤ cost i)
    (floor : ∀ i ∈ J, 2 ≤ cost i) :
    2*J.card + 2*F.card ≤ ∑ i ∈ J, cost i := by
  have hf : ∑ _i ∈ F, 4 ≤ ∑ i ∈ F, cost i := sum_le_sum price
  have hr : ∑ _i ∈ J \ F, 2 ≤ ∑ i ∈ J \ F, cost i :=
    sum_le_sum (fun i hi => floor i (mem_sdiff.mp hi).1)
  have := card_sdiff_add_card_eq_card bad
  have := sum_sdiff bad (f := cost)
  simp only [sum_const, smul_eq_mul] at hf hr
  omega

/-- A repeated pattern among opposite pairs of consecutive orders,
or many double ends among the early rows. -/
theorem deficit (dual mixed rest adjacent : ℕ)
    (weight : 2*dual + 3*mixed + 4*rest ≤ 3*(dual+mixed+rest)+12)
    (runs : dual + mixed ≤ rest + 1 + adjacent) :
    mixed ≤ 13 + adjacent ∧ rest ≤ dual + 12 := by omega

/-- Discarded partners of a short clean path can be charged injectively
to neighbours of a fixed edge or to vertices on the short companion. -/
theorem partner (J : Finset I) (A P R : Finset V) (f g : I → V)
    (collide : ∀ i ∈ J, f i ∈ P ∪ A ∨ g i ∈ R)
    (fi : ∀ i ∈ J, ∀ j ∈ J, f i ∈ P ∪ A → f i = f j → i = j)
    (gi : ∀ i ∈ J, ∀ j ∈ J, g i ∈ R → g i = g j → i = j) :
    J.card ≤ P.card + A.card + R.card := by
  let K := J.filter (fun i => f i ∈ P ∪ A)
  have sub : K ⊆ J := filter_subset _ _
  have hk (i : I) (h : i ∈ K) := (mem_filter.mp h).2
  have hr (i : I) (h : i ∈ J \ K) : g i ∈ R := by
    obtain ⟨hi,ho⟩ := mem_sdiff.mp h
    exact (collide i hi).resolve_left (fun u => ho (mem_filter.mpr ⟨hi,u⟩))
  have b1 : K.card ≤ (P ∪ A).card :=
    card_le_card_of_injOn f (fun i h => hk i h)
      (fun {i} h {j} l => fi i (sub h) j (sub l) (hk i h))
  have b2 : (J \ K).card ≤ R.card :=
    card_le_card_of_injOn g (fun i h => hr i h)
      (fun {i} h {j} l => gi i (mem_sdiff.mp h).1 j (mem_sdiff.mp l).1 (hr i h))
  have := card_union_le P A
  have := card_sdiff_add_card_eq_card sub
  omega

end E743.Triple

namespace E743.Exchange
variable {V : Type}

/-- The unordered edge between two vertices, as a symmetric relation. -/
def Link (a b x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Used : List V → V → V → Prop
 | [] => fun _ _ => False
 | [_] => fun _ _ => False
 | a::b::l => fun x y => Link a b x y ∨ Used (b::l) x y

theorem link_flip (a b x y : V) : Link a b x y ↔ Link b a x y := by
  simp only [Link, or_comm]

theorem glue (l r : List V) (a b x y : V) :
    Used (l ++ a :: b :: r) x y ↔
      Used (l ++ [a]) x y ∨ Link a b x y ∨ Used (b :: r) x y := by
  induction l with
  | nil => simp [Used]
  | cons c l ih =>
    cases l with
    | nil => simp [Used]
    | cons d t =>
      simp only [List.cons_append, Used] at ih ⊢
      rw [ih,or_assoc]

theorem snoc (l : List V) (a b x y : V) :
    Used (l ++ [a,b]) x y ↔ Used (l ++ [a]) x y ∨ Link a b x y := by
  simpa [Used] using glue l [] a b x y

theorem rev (l : List V) (x y : V) : Used l.reverse x y ↔ Used l x y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      simp only [List.cons_append, List.nil_append, snoc]
      rw [List.reverse_cons] at ih
      rw [ih,link_flip b a,or_comm]
      rfl

theorem tail_leaf {a b : V} {t : List V} (h : (a::b::t).Nodup) :
    ∀ x, Used (a::b::t) a x ↔ x = b := by
  have fact (l : List V) (x y : V) (e : Used l x y) : x ∈ l := by
    induction l with
    | nil => simp [Used] at e
    | cons c t ih =>
      cases t with
      | nil => simp [Used] at e
      | cons d t =>
        rcases e with (⟨rfl,_⟩|⟨rfl,_⟩)|f
        · simp
        · simp
        · exact List.mem_cons_of_mem _ (ih f)
  intro x
  rw [Used]
  simp only [List.nodup_cons] at h
  exact ⟨fun g => by
    rcases g with (⟨_,rfl⟩|⟨u,_⟩)|f
    · rfl
    · exact (h.1 (by simp [u])).elim
    · exact (h.1 (fact _ _ _ f)).elim,fun e => Or.inl (Or.inl ⟨rfl,e⟩)⟩

/-- Drop a and append d on the other side, simultaneously dropping c from
the second path and appending b. Paths are written from opposite ends. -/
theorem cross {a b c d : V} {P Q : List V}
    (hp : (a::b::P ++ [c]).Nodup) (hq : (c::d::Q ++ [a]).Nodup)
    (db : d ∉ b::P ++ [c]) (bd : b ∉ d::Q ++ [a]) :
    (b::P ++ [c,d]).Nodup ∧ (d::Q ++ [a,b]).Nodup ∧
    (b::P ++ [c,d]).length = (a::b::P ++ [c]).length ∧
    (d::Q ++ [a,b]).length = (c::d::Q ++ [a]).length ∧
    ∀ x y, (Used (b::P ++ [c,d]) x y ∨ Used (d::Q ++ [a,b]) x y) ↔
      (Used (a::b::P ++ [c]) x y ∨ Used (c::d::Q ++ [a]) x y) := by
  refine ⟨?_,?_,by simp,by simp,?_⟩
  · have hd := (List.nodup_cons.mp hp).2
    simpa using (List.nodup_append.mpr ⟨hd,by simp,by simp at db ⊢; grind⟩ :
      ((b::P ++ [c]) ++ [d]).Nodup)
  · have hd := (List.nodup_cons.mp hq).2
    simpa using (List.nodup_append.mpr ⟨hd,by simp,by simp at bd ⊢; grind⟩ :
      ((d::Q ++ [a]) ++ [b]).Nodup)
  · intro x y
    rw [snoc,snoc]
    simp only [List.cons_append, Used]
    tauto

/-- Pivot on the predecessor q of b in the second path. The edge from
q to b becomes a terminal edge of the first path. -/
theorem pivot {a b q : V} {P L R : List V}
    (hp : (a::b::P).Nodup) (hq : (a::L ++ q::b::R).Nodup)
    (ok : q ∉ b::P) :
    (q::b::P).Nodup ∧ ((a::L ++ [q]).reverse ++ b::R).Nodup ∧
    (q::b::P).length = (a::b::P).length ∧
    ((a::L ++ [q]).reverse ++ b::R).length = (a::L ++ q::b::R).length ∧
    (∀ x, Used (q::b::P) q x ↔ x = b) ∧
    ∀ x y, (Used (q::b::P) x y ∨ Used ((a::L ++ [q]).reverse ++ b::R) x y) ↔
      (Used (a::b::P) x y ∨ Used (a::L ++ q::b::R) x y) := by
  have nd := List.nodup_cons.mpr ⟨ok,(List.nodup_cons.mp hp).2⟩
  refine ⟨nd,?_,rfl,by simp [Nat.add_assoc],tail_leaf nd,?_⟩
  · have aux : ((a::L ++ [q]) ++ b::R).Nodup := by simpa using hq
    rw [List.nodup_append] at aux ⊢
    exact ⟨List.nodup_reverse.mpr aux.1,aux.2.1,fun x h => aux.2.2 x (List.mem_reverse.mp h)⟩
  · intro x y
    have fact := rev (a::L ++ [q]) x y
    rw [List.cons_append, List.reverse_cons] at fact
    rw [List.cons_append, List.reverse_cons, List.append_assoc]
    simp only [List.cons_append,List.nil_append]
    have g := glue (L ++ [q]).reverse R a b x y
    rw [fact] at g
    have h := glue (a::L) R q b x y
    simp only [List.cons_append] at h
    rw [g,h]
    exact ⟨by rintro ((g1|g2)|g3|g4|g5); exact .inr (.inr (.inl g1)); exact .inl (.inr g2); exact .inr (.inl g3); exact .inl (.inl g4); exact .inr (.inr (.inr g5)),
      by rintro ((g1|g2)|g3|g4|g5); exact .inr (.inr (.inl g1)); exact .inl (.inr g2); exact .inr (.inl g3); exact .inl (.inl g4); exact .inr (.inr (.inr g5))⟩

/-- Opposite transfers across two pairs of consecutive orders. -/
theorem tandem {a b c d : V} {P Q R S : List V}
    (p : (a::P).Nodup) (q : (c::d::Q).Nodup)
    (r : (a::b::R).Nodup) (s : (c::S).Nodup)
    (small : Q.length = P.length) (large : R.length = S.length)
    (bp : b ∉ a::P) (ds : d ∉ c::S) :
    (b::a::P).Nodup ∧ (d::Q).Nodup ∧ (b::R).Nodup ∧ (d::c::S).Nodup ∧
    (b::a::P).length = (c::d::Q).length ∧ (d::Q).length = (a::P).length ∧
    (b::R).length = (c::S).length ∧ (d::c::S).length = (a::b::R).length ∧
    ∀ x y, (Used (b::a::P) x y ∨ Used (d::Q) x y ∨ Used (b::R) x y ∨ Used (d::c::S) x y) ↔
      (Used (a::P) x y ∨ Used (c::d::Q) x y ∨ Used (a::b::R) x y ∨ Used (c::S) x y) := by
  refine ⟨List.nodup_cons.mpr ⟨bp,p⟩,(List.nodup_cons.mp q).2,(List.nodup_cons.mp r).2,
    List.nodup_cons.mpr ⟨ds,s⟩,by simp [small],by simp [small],by simp [large],by simp [large],?_⟩
  intro x y
  simp only [Used]
  rw [link_flip b a,link_flip d c]
  tauto

end E743.Exchange

namespace E743.EvenSupply
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]

-- Any even demand within the total can be paid using ones and twos.
omit [DecidableEq I] in
theorem pay (A B : Finset I) (k : ℕ) (ok : 2*k ≤ A.card + 2*B.card) :
    ∃ U ⊆ A, ∃ W ⊆ B, U.card + 2*W.card = 2*k := by
  by_cases h : k ≤ B.card
  · obtain ⟨W,sub,c⟩ := exists_subset_card_eq h
    exact ⟨∅,empty_subset _,W,sub,by simp [c]⟩
  obtain ⟨U,sub,c⟩ := exists_subset_card_eq (show 2*k-2*B.card ≤ A.card by omega)
  exact ⟨U,sub,B,Subset.rfl,by omega⟩

def credit (d : ℕ) := if d = 1 then 2 else if d = 2 then 1 else 0

theorem vertexCost {d n : ℕ} (_pos : 1 ≤ d) (sum : n ≤ 2*d)
    (leaf : d = 1 → n ≤ 1) : credit d + n ≤ 3*d := by
  simp only [credit]
  split_ifs <;> omega

omit [DecidableEq V] in
theorem sumCost (C : Finset V) (d : V → ℕ)
    (pos : ∀ v ∈ C, 1 ≤ d v)
    (tree : (∑ v ∈ C, d v) + 2 = 2*C.card) :
    C.card + 2 ≤ ∑ v ∈ C, credit (d v) := by
  have h (v : V) (hv : v ∈ C) : 3 ≤ credit (d v) + d v := by
    have := pos v hv
    unfold credit
    split_ifs <;> omega
  have t := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul] at t
  omega

/-- Aggregate the lost potential of removed sites and their neighbours.
For each blocked v, N v contains the neighbours in this row. -/
theorem rowBound (C S : Finset V) (d : V → ℕ) (N : V → Finset V)
    (pos : ∀ v ∈ C, 1 ≤ d v)
    (tree : (∑ v ∈ C, d v) + 2 = 2*C.card)
    (cnt : ∀ v ∈ C, (N v).card = d v)
    (adj : ∀ v ∈ C, ∀ w ∈ N v, w ∈ C ∧ v ∈ N w)
    (big : ∀ v ∈ C, d v = 1 → ∀ w ∈ N v, d w ≠ 1) :
    C.card + 2 ≤
      (∑ x ∈ C \ S, if Disjoint (N x) S then credit (d x) else 0) +
      3 * ∑ v ∈ C ∩ S, d v := by
  have lo := sumCost C d pos tree
  let D := C ∩ S
  let E := C \ S
  let w := fun x => credit (d x)
  have cap (v : V) (hv : v ∈ D) : w v +
      (∑ x ∈ E, if x ∈ N v then w x else 0) ≤ 3*d v := by
    have hvc := (mem_inter.mp hv).1
    have aux (k : ℕ) (h : ∀ x ∈ N v, w x ≤ k) :
        (∑ x ∈ E, if x ∈ N v then w x else 0) ≤ d v*k := by
      rw [← sum_filter]
      have f : E.filter (fun x => x ∈ N v) ⊆ N v := fun x hx => (mem_filter.mp hx).2
      refine (sum_le_sum (fun x hx => h x (f hx))).trans ?_
      rw [sum_const,smul_eq_mul,←cnt v hvc]
      exact Nat.mul_le_mul_right k (card_le_card f)
    apply vertexCost (pos v hvc)
    · rw [mul_comm]
      apply aux
      intro x _
      simp only [w,credit]
      split_ifs <;> omega
    · intro h
      have t := aux 1 (fun x hx => by simp [w,credit,big v hvc h x hx]; split <;> omega)
      simpa [h] using t
  have charge (x : V) (hx : x ∈ E) : w x ≤
      (if Disjoint (N x) S then credit (d x) else 0) +
      (∑ v ∈ D, if x ∈ N v then w x else 0) := by
    by_cases h : Disjoint (N x) S
    · simp [h,w]
    obtain ⟨v,hv,hs⟩ := not_disjoint_iff.mp h
    obtain ⟨vc,nx⟩ := adj x (mem_sdiff.mp hx).1 v hv
    have vd : v ∈ D := mem_inter.mpr ⟨vc,hs⟩
    have u := single_le_sum (f := fun v => if x ∈ N v then w x else 0)
      (fun _ _ => Nat.zero_le _) vd
    simpa [h,nx] using u
  have t := sum_le_sum cap
  rw [sum_add_distrib,←mul_sum,sum_comm (s := D) (t := E)] at t
  have a := sum_le_sum charge
  rw [sum_add_distrib] at a
  have part : (∑ x ∈ E, w x) + (∑ x ∈ D, w x) = ∑ x ∈ C, w x := by
    simpa [D,E] using sum_sdiff (inter_subset_left (s₁ := C) (s₂ := S)) (f := w)
  change C.card + 2 ≤ ∑ x ∈ C, w x at lo
  change C.card + 2 ≤ (∑ x ∈ E, if Disjoint (N x) S then credit (d x) else 0) +
    3 * ∑ v ∈ D, d v
  omega

-- Combine row estimates with the capacities at the forbidden sites.
omit [DecidableEq V] [DecidableEq I] in
theorem choose (rows : Finset I) (X : Finset V) (L P : V → Finset I)
    (m loss : I → ℕ) (score : I → V → ℕ) (blocked bound k : ℕ)
    (row : ∀ i ∈ rows, m i + 2 ≤ (∑ x ∈ X, score i x) + 3*loss i)
    (col : ∀ x ∈ X, (∑ i ∈ rows, score i x) ≤ 2*(L x).card + (P x).card)
    (cost : (∑ i ∈ rows, loss i) ≤ blocked*bound)
    (room : X.card*(4*k+2) + 3*(blocked*bound) < ∑ i ∈ rows, (m i+2)) :
    ∃ x ∈ X, ∃ A ⊆ L x, ∃ B ⊆ P x, A.card + 2*B.card = 2*(k+1) := by
  by_contra bad
  have small (x : V) (hx : x ∈ X) : (∑ i ∈ rows, score i x) ≤ 4*k+2 := by
    by_contra! big
    have := col x hx
    exact bad ⟨x,hx,pay (L x) (P x) (k+1) (by omega)⟩
  have s := sum_le_sum small
  rw [sum_const, smul_eq_mul] at s
  have r := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_comm] at r
  rw [sum_add_distrib] at room
  omega

theorem three (N : ℕ) (size : 20 ≤ N) :
    2*((N-3)*2+3*(3*(N-2))) < (N-2)*(N-1) + 4*N - 22 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le size
  rw [show 20+t-2=18+t by omega,show 20+t-1=19+t by omega,show 20+t-3=17+t by omega]
  apply Nat.lt_sub_of_add_lt
  nlinarith


/-- u edges and b internal centres were previously selected. The next
parent has an even positive demand d. L = N-u. -/
theorem uniform (N u b d L : ℕ) (sum : N = L+u) (pos : 2 ≤ d)
    (centres : b ≤ u) (room : 14*(u+d) ≤ N) :
    2*(N*(2*d-2)+3*((1+u+b)*(N-2))) < L*(L-1)+4*L-18 := by
  have n : 28 ≤ N := by omega
  have l : 2 ≤ L := by omega
  have big := Nat.mul_le_mul_right N room
  have c := Nat.mul_le_mul_right N centres
  have a : N*(2*d-2) + 2*N = N*(2*d) := by
    rw [mul_comm N _,←add_mul, Nat.sub_add_cancel (by omega), mul_comm]
  have k : L*(L-1)+L = L*L := by
    simpa [mul_add] using congrArg (fun x => L*x) (Nat.sub_add_cancel (show 1 ≤ L by omega))
  have ub := Nat.mul_le_mul_left (1+u+b) (show N-2 ≤ N by omega)
  have sq : N*N + u*u = L*L + 2*u*N := by rw [sum]; ring
  apply Nat.lt_sub_of_add_lt
  have dn := Nat.mul_le_mul_right N pos
  nlinarith

end E743.EvenSupply

namespace E743.EvenSupply
open Finset
variable {V I : Type}

theorem anyPay (A B : Finset I) (d : ℕ) (one : 1 ≤ A.card)
    (ok : d ≤ A.card + 2 * B.card) :
    ∃ U ⊆ A, ∃ W ⊆ B, U.card + 2*W.card = d := by
  by_cases h : d / 2 ≤ B.card
  · obtain ⟨W,sub,c⟩ := exists_subset_card_eq h
    obtain ⟨U,s,a⟩ := exists_subset_card_eq (show d%2 ≤ A.card by omega)
    exact ⟨U,s,W,sub,by omega⟩
  obtain ⟨U,sub,c⟩ := exists_subset_card_eq (show d-2*B.card ≤ A.card by omega)
  exact ⟨U,sub,B,Subset.rfl,by omega⟩

/-- X is the set of eligible leaf sites, e is the total excess above degree two.
The hypotheses are aggregate bounds on a packing. Both tips of row 2 count. -/
theorem firstArm (X : Finset V) (A B : V → Finset I) (N e d : ℕ)
    (enough : 7 ≤ N) (room : 4*d ≤ N+1)
    (one : ∀ x ∈ X, 1 ≤ (A x).card) (few : X.card < N)
    (tips : e + N ≤ (∑ x ∈ X, (A x).card) + 3)
    (cap : N*X.card + 2 ≤
      (∑ x ∈ X, ((A x).card + 2*(B x).card)) + 4*X.card + 3*e + N) :
    ∃ x ∈ X, ∃ U ⊆ A x, ∃ W ⊆ B x, U.card + 2*W.card = d := by
  by_contra bad
  have small (x : V) (hx : x ∈ X) : (A x).card + 2*(B x).card + 1 ≤ d := by
    by_contra! k
    exact bad ⟨x,hx,anyPay (A x) (B x) d (one _ hx) (by omega)⟩
  have h := sum_le_sum small
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  have l := sum_le_sum (s := X) (fun x _ => Nat.le_add_right (A x).card (2*(B x).card))
  have b := Nat.mul_le_mul_right X.card room
  nlinarith

end E743.EvenSupply

namespace E743.Transport
open SimpleGraph
variable {V I : Type}

def Arc (G : I → SimpleGraph V) (P : I → Option V) (x v : V) :=
  ∃ i, P i = some x ∧ (G i).Adj x v

structure Legal (G : I → SimpleGraph V) (P : I → Option V) (y : V) : Prop where
  skip : ∀ i x, P i = some x → x ≠ y ∧ ¬ (G i).Adj x y
  distinct : ∀ i j x z v, P i = some x → P j = some z →
    (G i).Adj x v → (G j).Adj z v → i = j

structure Old (G : I → SimpleGraph V) (H : SimpleGraph V) : Prop where
  only : ∀ i j x v, (G i).Adj x v → (G j).Adj x v → i = j
  avoid : ∀ i x v, (G i).Adj x v → ¬ H.Adj x v

end E743.Transport

namespace E743.Triple
open SimpleGraph Finset E743.Transport
variable {V I : Type} [DecidableEq V] [DecidableEq I]
variable {G : I → SimpleGraph V} {H : SimpleGraph V} {y : V}

def Tip (G : I → SimpleGraph V) (i : I) (x v : V) : Prop :=
  ∀ t, (G i).Adj x t ↔ t = v

def leaves (o : Old G H) (y : V) : Board V I where
  edge a b i := a ≠ y ∧ b ≠ y ∧ (G i).Adj a b ∧ (Tip G i a b ∨ Tip G i b a)
  symm e := ⟨e.2.1,e.1,e.2.2.1.symm,e.2.2.2.symm⟩
  ne e := e.2.2.1.ne
  only e f := o.only _ _ _ _ e.2.2.1 f.2.2.1

-- A grouped transport at one tail. Pairwise disjointness at that
-- tail is automatic because the old rows are edge-disjoint.
omit [DecidableEq V] in
theorem group (o : Old G H) (x : V) (A : Finset I) (xy : x ≠ y)
    (avoid : ∀ i ∈ A, ¬ (G i).Adj x y) :
    ∃ P, Legal G P y ∧ (∀ i, P i = some x ↔ i ∈ A) ∧
      ∀ u v, Arc G P u v ↔ u = x ∧ ∃ i ∈ A, (G i).Adj x v := by
  let P := fun i => if i ∈ A then some x else none
  have test (i : I) (v : V) : P i = some v ↔ i ∈ A ∧ x = v := by
    by_cases h : i ∈ A <;> simp [P,h]
  refine ⟨P,⟨?_,?_⟩,fun i => by simp [test],?_⟩
  · intro i u h
    obtain ⟨a,rfl⟩ := (test i u).mp h
    exact ⟨xy,avoid i a⟩
  · intro i j u v w hi hj a b
    obtain ⟨_,rfl⟩ := (test i u).mp hi
    obtain ⟨_,rfl⟩ := (test j v).mp hj
    exact o.only i j _ _ a b
  · intro u v
    constructor
    · rintro ⟨i,h,a⟩
      obtain ⟨m,rfl⟩ := (test i u).mp h
      exact ⟨rfl,i,m,a⟩
    · rintro ⟨rfl,i,m,a⟩
      exact ⟨i,(test _ _).mpr ⟨m,rfl⟩,a⟩

-- Number of different heads released at one site.
omit [DecidableEq I] in
theorem heads (o : Old G H) (x : V) (A : Finset I) (L : I → Finset V)
    (e : ∀ i ∈ A, ∀ v, v ∈ L i ↔ (G i).Adj x v) :
    (A.biUnion L).card = ∑ i ∈ A, (L i).card := by
  apply card_biUnion
  intro i hi j hj ne
  exact disjoint_left.mpr fun v a b => ne (o.only i j x v ((e i hi v).mp a) ((e j hj v).mp b))

/-- The disjoint leaf case gives actual legal arcs for every cardinality. -/
theorem realize (o : Old G H) {S : Finset V} {D : Finset I} {n : ℕ}
    (h : Free (leaves o y) S D n) :
    ∃ (P : I → Option V) (U : Finset V) (T : Finset I), Legal G P y ∧
      Disjoint S U ∧ Disjoint D T ∧ U.card = 2*n ∧ T.card = n ∧
      (∀ i x, P i = some x → i ∈ T ∧ x ∈ U ∧ ∃ v ∈ U, Tip G i x v) ∧
      (∀ i ∈ T, ∃ x, P i = some x) ∧
      (∀ i j x v, P i = some x → P j = some v → i ≠ j → x ≠ v ∧ ¬(G i).Adj x v) := by
  induction n generalizing S D with
  | zero =>
    exact ⟨fun _ => none, ∅, ∅, ⟨by simp, by simp⟩,by simp,by simp,by simp,by simp,
      by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a,b,i,e,na,nb,ni,sub⟩ := h
    obtain ⟨P,U,T,old,du,dt,cu,ct,typed,full,apart⟩ := ih sub
    have nu := disjoint_left.mp du
    have nt := disjoint_left.mp dt
    have fa : a ∉ U := nu (by simp : a ∈ insert a (insert b S))
    have fb : b ∉ U := nu (by simp : b ∈ insert a (insert b S))
    have fi : i ∉ T := nt (by simp : i ∈ insert i D)
    have ve : a ≠ y ∧ b ≠ y ∧ (G i).Adj a b ∧ (Tip G i a b ∨ Tip G i b a) := e
    obtain ⟨x,v,xy,vy,xu,vu,tip⟩ : ∃ x v, x ≠ y ∧ v ≠ y ∧ x ∉ U ∧ v ∉ U ∧
        Tip G i x v ∧ (x = a ∧ v = b ∨ x = b ∧ v = a) := by
      rcases ve.2.2.2 with l|r
      · exact ⟨a,b,ve.1,ve.2.1,fa,fb,l,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨b,a,ve.2.1,ve.1,fb,fa,r,Or.inr ⟨rfl,rfl⟩⟩
    let F := fun j => if j = i then some x else P j
    have test (j : I) (z : V) : F j = some z → (j = i ∧ z = x) ∨ P j = some z := by
      by_cases eq : j = i
      · subst j; intro h; exact Or.inl ⟨rfl, by simpa [F] using h.symm⟩
      · simp [F,eq]
    have outside (z : V) (hz : z ∉ U) (j : I) (u : V) (pj : P j = some u) :
        u ≠ z ∧ ¬(G j).Adj u z := by
      obtain ⟨_,m,t,mt,k⟩ := typed j u pj
      exact ⟨fun h => hz (h ▸ m),fun e => hz (((k z).mp e).symm ▸ mt)⟩
    refine ⟨F,insert a (insert b U),insert i T,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · intro j u pj
      rcases test j u pj with ⟨rfl,rfl⟩|p
      · exact ⟨xy,fun a => vy ((tip.1 y).mp a).symm⟩
      · exact old.skip j u p
    · intro j k u w z pj pk ej ek
      rcases test j u pj with ⟨rfl,rfl⟩|p <;> rcases test k w pk with ⟨t,rfl⟩|q
      · exact t.symm
      · exact ((outside v vu k w q).2 (((tip.1 z).mp ej) ▸ ek)).elim
      · subst k; exact ((outside v vu j u p).2 (((tip.1 z).mp ek) ▸ ej)).elim
      · exact old.distinct j k u w z p q ej ek
    · simp [disjoint_insert_right,na,nb,disjoint_left.mpr (show ∀ x ∈ S, x ∉ U from
        fun z hz => nu (by simp [hz] : z ∈ insert a (insert b S)))]
    · simp [disjoint_insert_right,ni,disjoint_left.mpr (show ∀ j ∈ D, j ∉ T from
        fun j hj => nt (by simp [hj] : j ∈ insert i D))]
    · rw [card_insert_of_notMem (by simp [fa,ve.2.2.1.ne]),card_insert_of_notMem fb,cu]; omega
    · rw [card_insert_of_notMem fi,ct]
    · intro j u pj
      rcases test j u pj with ⟨rfl,rfl⟩|p
      · refine ⟨by simp,?_,v,?_,tip.1⟩ <;> rcases tip.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      · obtain ⟨m,h,t,g,k⟩ := typed j u p
        exact ⟨by simp [m],by simp [h],t,by simp [g],k⟩
    · intro j m
      rcases mem_insert.mp m with rfl|l
      · exact ⟨x,by simp [F]⟩
      · obtain ⟨u,p⟩ := full j l
        exact ⟨u,by simp [F,show j ≠ i from fun e => fi (e ▸ l),p]⟩
    · intro j k u w pj pk ne
      rcases test j u pj with ⟨h,rfl⟩|p <;> rcases test k w pk with ⟨t,rfl⟩|q
      · exact (ne (h.trans t.symm)).elim
      · subst j; exact ⟨(outside u xu k w q).1.symm,
          fun g => (outside v vu k w q).1 ((tip.1 w).mp g)⟩
      · exact outside w xu j u p
      · exact apart j k u w p q ne

end E743.Triple
