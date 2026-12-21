import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Linarith

/-!
# Repairing overlapping oriented tree embeddings at a fixed bridge

Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Related problem https://lefttosolve.com/p/opg-oriented-trees-in-n-chromatic-digraphs.R2.H2.R3.H2
Local sufficient conditions only. No hypothesis that the entire host is a counterexample.

Two separately injective embeddings f and g cover C and its complement F.
The only edge between the sides is the bridge i,h and the host supports
its direction. Values of f are fixed. The exterior root g h is fixed.
The theorem repairByLines covers the original overlaps by branches at h
whose rows can be ordered as consecutive directed paths. For each such
branch we require chromatic number at least |F|-1 in the appropriate
in- or out-neighbourhood of g h after removing the values of f.

The general theorem recompose allows arbitrary branch shapes. For each
branch L with a bound n on the chromatic number of its non-centres,
the required local chromatic number is |F|-|L|+n.
The proof minimizes the number of collisions while fixing all positions
outside eligible branches that originally met f. An affected branch at a
minimum would leave at most |F|-|L|-1 already used neighbours at h.
All remaining eligible neighbours are non-centres, a contradiction.

The directed path bound uses the Gallai–Hasse–Roy–Vitaver argument.
Closure and chain lemmas from @Oceanswave, OMA R1.H1, blob
967792a6cc52d55b865b87091c48567b3fecbf60. The rank proof is adapted
to the sharp threshold. Tree convention from the statement by @LAPRAI.
-/
namespace FixedBridge
open SimpleGraph Finset
open scoped Classical

def IsOrientedTree {W : Type} (T : Digraph W) : Prop :=
  (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ (SimpleGraph.fromRel T.Adj).IsTree

section Colours
variable {V : Type} {A : V → V → Prop} {S C K : Finset V}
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

def Asym (A : V → V → Prop) := ∀ x y, A x y → ¬ A y x

theorem Asym.ne (o : Asym A) {x y : V} (e : A x y) : x ≠ y := by
  rintro rfl
  exact o _ _ e e

theorem Paint.mono {a b : ℕ} (h : Paint A S a) (sub : C ⊆ S) (le : a ≤ b) :
    Paint A C b := by
  obtain ⟨f,d,c⟩ := h
  exact ⟨f,fun x hx => (d x (sub hx)).trans_le le,fun x hx y hy => c x (sub hx) y (sub hy)⟩

theorem paintSize (o : Asym A) (K : Finset V) : Paint A K K.card := by
  let c := fun v => if h : v ∈ K then (Fintype.equivFin ↥K ⟨v,h⟩).val else 0
  refine ⟨c,fun v m => ?_,fun v h w l e eq => ?_⟩
  · simp only [c,dif_pos m]
    simpa using (Fintype.equivFin ↥K ⟨v,m⟩).isLt
  simp only [c,dif_pos h,dif_pos l] at eq
  exact o.ne e (congrArg Subtype.val ((Fintype.equivFin ↥K).injective (Fin.ext eq)))

end Colours

variable {V : Type} {k : ℕ} {A : V → V → Prop} {T : Digraph (Fin k)}
  {S K W U X Y Z : Finset V} {I J L C M : Finset (Fin k)}
  {p h q j : Fin k} {g w : Fin k → V} {x y : V}
variable {m n : ℕ} {P B D : Finset V} {f : Fin k → V}
variable {a b c d : ℕ}

variable {Q R F : Finset (Fin k)} {i r : Fin k} {z : V}

def Fits (A : V → V → Prop) (T : Digraph (Fin k)) (J : Finset (Fin k))
    (S : Finset V) (f : Fin k → V) : Prop :=
  Set.MapsTo f J S ∧ Set.InjOn f J ∧
    ∀ i ∈ J, ∀ j ∈ J, T.Adj i j → A (f i) (f j)

noncomputable def centers (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V)
    (I : Finset (Fin k)) (v : Fin k) :=
  S.filter fun y => ∃ f, Fits A T I S f ∧ f v = y

def arcOk (A : V → V → Prop) (T : Digraph (Fin k)) (u s : Fin k) (x y : V) :=
  (T.Adj u s → A x y) ∧ (T.Adj s u → A y x)

theorem adjOf (tr : IsOrientedTree T) (a : T.Adj i j) : (fromRel T.Adj).Adj i j :=
  (fromRel_adj _ _ _).mpr ⟨Asym.ne tr.1 a,.inl a⟩

theorem shrinkFit (t : Fits A T J S g) (l : I ⊆ J) : Fits A T I S g :=
  ⟨fun _ m => t.1 (l m),fun _ m _ n => t.2.1 (l m) (l n),
    fun i m j n => t.2.2 i (l m) j (l n)⟩

def bridgeOnly (T : Digraph (Fin k)) (J : Finset (Fin k)) (p q : Fin k) :=
  ∀ i ∈ J, ∀ j ∈ Jᶜ, (fromRel T.Adj).Adj i j → i=p ∧ j=q

noncomputable def spliceAt (f g : Fin k → V) (Q : Finset (Fin k)) :=
  fun i => if i ∈ Q then g i else f i

theorem stripStock (b : Fits A T I (S \ K) g) : Fits A T I S g :=
  ⟨fun _ m => (mem_sdiff.mp (b.1 m)).1,b.2⟩

theorem enlarge (s : X ⊆ Y) (a : Fits A T I X f) : Fits A T I Y f :=
  ⟨fun _ m => s (a.1 m),a.2⟩

def Port (T : Digraph (Fin k)) (F L : Finset (Fin k)) (r p : Fin k) :=
  L ⊆ F ∧ r ∈ L ∧ p ∈ F \ L ∧
    ∀ u ∈ L, ∀ v ∈ F \ L, (fromRel T.Adj).Adj u v → u = r ∧ v = p

theorem joinPort (tr : IsOrientedTree T) (br : Port T I C q p)
    (a : Fits A T (I \ C) U f) (b : Fits A T C (U \ (I \ C).image f) g)
    (link : arcOk A T q p (g q) (f p)) : Fits A T I U (spliceAt f g C) := by
  have old (i) (m : i ∉ C) : spliceAt f g C i = f i := if_neg m
  have new (i) (m : i ∈ C) : spliceAt f g C i = g i := if_pos m
  have d (i) (m : i ∈ C) (j) (n : j ∈ I) (u : j ∉ C) : g i ≠ f j :=
    fun e => (mem_sdiff.mp (b.1 m)).2 (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨n,u⟩,e.symm⟩)
  refine ⟨?_,?_,?_⟩
  · intro i l
    by_cases m : i ∈ C
    · rw [new _ m];exact (mem_sdiff.mp (b.1 m)).1
    rw [old _ m];exact a.1 (mem_sdiff.mpr ⟨l,m⟩)
  · intro i l j r eq
    by_cases m : i ∈ C <;> by_cases n : j ∈ C
    · rw [new _ m,new _ n] at eq;exact b.2.1 m n eq
    · rw [new _ m,old _ n] at eq;exact (d _ m _ r n eq).elim
    · rw [old _ m,new _ n] at eq;exact (d _ n _ l m eq.symm).elim
    rw [old _ m,old _ n] at eq;exact a.2.1 (mem_sdiff.mpr ⟨l,m⟩) (mem_sdiff.mpr ⟨r,n⟩) eq
  intro i l j r e
  by_cases m : i ∈ C <;> by_cases n : j ∈ C
  · rw [new _ m,new _ n];exact b.2.2 _ m _ n e
  · obtain ⟨rfl,rfl⟩ := br.2.2.2 _ m _ (mem_sdiff.mpr ⟨r,n⟩) (adjOf tr e)
    rw [new _ m,old _ n]
    exact link.1 e
  · obtain ⟨rfl,rfl⟩ := br.2.2.2 _ n _ (mem_sdiff.mpr ⟨l,m⟩) (adjOf tr e).symm
    rw [old _ m,new _ n]
    exact link.2 e
  rw [old _ m,old _ n];exact a.2.2 _ (mem_sdiff.mpr ⟨l,m⟩) _ (mem_sdiff.mpr ⟨r,n⟩) e

theorem tie (tr : IsOrientedTree T) (ic : i ∈ C) (hc : h ∈ Cᶜ)
    (cut : bridgeOnly T C i h) (a : Fits A T C S f) (b : Fits A T Cᶜ S g)
    (e : arcOk A T i h (f i) (g h)) (apart : Disjoint (C.image f) (Cᶜ.image g)) :
    ∃ w, Fits A T univ S w ∧ (∀ j ∈ C, w j = f j) ∧ (∀ j ∈ Cᶜ, w j = g j) := by
  have eq : (univ : Finset (Fin k)) \ C = Cᶜ := by ext; simp
  have br : Port T univ C i h := by
    unfold Port
    rw [eq]
    exact ⟨subset_univ _,ic,hc,cut⟩
  have t : Fits A T C (S \ Cᶜ.image g) f :=
    ⟨fun _ m => mem_sdiff.mpr ⟨a.1 m,disjoint_left.mp apart (mem_image_of_mem _ m)⟩,a.2⟩
  exact ⟨_,joinPort tr br (f:=g) (g:=f) (by rw [eq]; exact b) (by rw [eq]; exact t) e,
    fun _ m => if_pos m,fun _ m => if_neg (mem_compl.mp m)⟩

noncomputable def hits (K : Finset V) (F : Finset (Fin k)) (g : Fin k → V) :=
  (F.image g ∩ K).card

theorem hitsSplit (b : Fits A T F U g) (s : L ⊆ F) :
    hits K F g = hits K (F \ L) g + hits K L g := by
  have eq : (F \ L).image g ∩ K ∪ L.image g ∩ K = F.image g ∩ K := by
    rw [← union_inter_distrib_right,← image_union,sdiff_union_of_subset s]
  unfold hits
  rw [← eq,card_union_of_disjoint]
  refine disjoint_left.mpr ?_
  intro z m n
  obtain ⟨j,l,rfl⟩ := mem_image.mp (mem_inter.mp m).1
  obtain ⟨v,u,e⟩ := mem_image.mp (mem_inter.mp n).1
  have a := b.2.1 (s u) (mem_sdiff.mp l).1 e
  exact (mem_sdiff.mp l).2 (a ▸ u)

noncomputable def spare (U K B : Finset V) (F L : Finset (Fin k)) (g : Fin k → V) :=
  (U \ (F \ L).image g) \ (K \ B)

theorem improve (tr : IsOrientedTree T) (br : Port T F L r p)
    (a : Fits A T F U g) (lt : B.card < hits K L g)
    (ok : ∃ x ∈ centers A T (spare U K B F L g) L r, arcOk A T r p x (g p)) :
    ∃ w, Fits A T F U w ∧ (∀ j ∈ F \ L, w j = g j) ∧ hits K F w < hits K F g := by
  obtain ⟨z,m,e⟩ := ok
  obtain ⟨_,v,t,rfl⟩ := mem_filter.mp m
  have b := joinPort tr br (shrinkFit a sdiff_subset) (enlarge sdiff_subset t) e
  have keep (j) (n : j ∈ F \ L) : spliceAt g v L j = g j := if_neg (mem_sdiff.mp n).2
  refine ⟨_,b,keep,?_⟩
  rw [hitsSplit a br.1,hitsSplit b br.1]
  have eq : (F \ L).image (spliceAt g v L) = (F \ L).image g := image_congr keep
  unfold hits
  rw [eq]
  apply Nat.add_lt_add_left
  refine lt_of_le_of_lt (card_le_card ?_) lt
  intro z n
  obtain ⟨l,q⟩ := mem_inter.mp n
  obtain ⟨i,u,rfl⟩ := mem_image.mp l
  have eq' : spliceAt g v L i = v i := if_pos u
  rw [eq'] at q ⊢
  exact of_not_not fun no => (mem_sdiff.mp (t.1 u)).2 (mem_sdiff.mpr ⟨q,no⟩)

def Fewest (A : V → V → Prop) (T : Digraph (Fin k)) (F M : Finset (Fin k))
    (U K : Finset V) (g : Fin k → V) :=
  Fits A T F U g ∧ ∀ w, Fits A T F U w → (∀ j ∈ M, w j = g j) → hits K F g ≤ hits K F w

theorem bestCopy (a : Fits A T F U g) (K : Finset V) (M : Finset (Fin k)) :
    ∃ w, Fewest A T F M U K w ∧ ∀ j ∈ M, w j = g j := by
  let H (n : ℕ) := ∃ w, Fits A T F U w ∧ (∀ j ∈ M, w j = g j) ∧ hits K F w = n
  have ex : ∃ n, H n := ⟨_,g,a,fun _ _ => rfl,rfl⟩
  obtain ⟨w,b,t,e⟩ := Nat.find_spec ex
  refine ⟨w,⟨b,?_⟩,t⟩
  intro v c r
  rw [e]
  exact Nat.find_min' ex ⟨v,c,fun j m => (r j m).trans (t j m),rfl⟩

theorem locked (tr : IsOrientedTree T) (br : Port T F L r p)
    (opt : Fewest A T F M U K g) (keep : M ⊆ F \ L)
    (lt : B.card < hits K L g) :
    ∀ x ∈ centers A T (spare U K B F L g) L r, ¬arcOk A T r p x (g p) := by
  intro z m e
  obtain ⟨w,b,t,drop⟩ := improve tr br opt.1 lt ⟨z,m,e⟩
  exact (opt.2 w b (fun j n => t j (keep n))).not_gt drop

noncomputable def choices (A : V → V → Prop) (T : Digraph (Fin k))
    (W : Finset V) (q p : Fin k) (z : V) :=
  W.filter fun x => arcOk A T q p x z

def Extension (A : V → V → Prop) (T : Digraph (Fin k)) (S : Finset V)
    (C M : Finset (Fin k)) (f g : Fin k → V) :=
  ∃ w, Fits A T univ S w ∧ (∀ j ∈ C, w j = f j) ∧ (∀ j ∈ M, w j = g j)

theorem zeroTie (tr : IsOrientedTree T) (ic : i ∈ C) (hc : h ∈ Cᶜ)
    (cut : bridgeOnly T C i h) (a : Fits A T C S f) (b : Fits A T Cᶜ S w)
    (hm : h ∈ M) (sub : M ⊆ Cᶜ) (keep : ∀ j ∈ M, w j = g j)
    (e : arcOk A T i h (f i) (g h)) (zero : hits (C.image f) Cᶜ w = 0) :
    Extension A T S C M f g := by
  have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)
  obtain ⟨v,t,l,r⟩ := tie tr ic hc cut a b (by rw [keep _ hm]; exact e) d.symm
  exact ⟨v,t,l,fun j m => (r _ (sub m)).trans (keep _ m)⟩

theorem budgetPos (m : r ∈ L) (n : w r ∈ K) : 0 < hits K L w :=
  card_pos.mpr ⟨w r,mem_inter.mpr ⟨mem_image_of_mem _ m,n⟩⟩

theorem transGen_insert {V : Type*} {A : Finset (V × V)} {u v a b : V}
    (h : Relation.TransGen (fun x y ↦ (x, y) ∈ insert (u, v) A) a b) :
    Relation.TransGen (fun x y ↦ (x, y) ∈ A) a b ∨
      (a = u ∨ Relation.TransGen (fun x y ↦ (x, y) ∈ A) a u) ∧
        (v = b ∨ Relation.TransGen (fun x y ↦ (x, y) ∈ A) v b) := by
  induction h with
  | single hstep =>
    rcases Finset.mem_insert.mp hstep with hpair | hr
    · cases hpair
      exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl (.single hr)
  | tail _ hstep ih =>
    rcases Finset.mem_insert.mp hstep with hpair | hr
    · cases hpair
      rcases ih with hR | ⟨ha, _⟩
      · exact Or.inr ⟨Or.inr hR, Or.inl rfl⟩
      · exact Or.inr ⟨ha, Or.inl rfl⟩
    · rcases ih with hR | ⟨ha, hv⟩
      · exact Or.inl (hR.tail hr)
      · refine Or.inr ⟨ha, Or.inr ?_⟩
        rcases hv with rfl | hvc
        · exact .single hr
        · exact hvc.tail hr

theorem isChain_mem_transGen {V : Type*} {R : V → V → Prop} :
    ∀ {a : V} {t : List V}, (a :: t).IsChain R → ∀ b ∈ t, Relation.TransGen R a b
  | _, [], _, _, hb => absurd hb (by simp)
  | _, c :: t', hc, b, hb => by
    obtain ⟨hac, hct⟩ := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hb with rfl | hbt'
    · exact .single hac
    · exact .head hac (isChain_mem_transGen hct b hbt')

theorem isChain_nodup {V : Type*} {R : V → V → Prop}
    (hacyc : ∀ v, ¬ Relation.TransGen R v v) :
    ∀ {L : List V}, L.IsChain R → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, hc =>
    List.nodup_cons.mpr ⟨fun ha ↦ hacyc a (isChain_mem_transGen hc a ha),
      isChain_nodup hacyc (by
        cases t with
        | nil => exact .nil
        | cons _ _ => exact (List.isChain_cons_cons.mp hc).2)⟩

theorem fullChain {V : Type} [Fintype V] (D : V → V → Prop) (o : Asym D)
    {k : ℕ} (hk : 2 ≤ k)
    (hχ : ¬ Paint D univ (k-1)) :
    ∃ L : List V, L.length = k ∧ L.Nodup ∧ L.IsChain D := by
  by_contra hno
  have hlt : ∀ L : List V, L.Nodup → L.IsChain D → L.length < k := fun L hnd hc ↦ by
    by_contra hge
    have hle : k ≤ L.length := Nat.le_of_not_lt hge
    exact hno ⟨L.take k, by rw [List.length_take, Nat.min_eq_left hle],
      List.Nodup.sublist (List.take_sublist k L) hnd, hc.take k⟩
  let E : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ D p.1 p.2
  let isAcyc (A : Finset (V × V)) : Prop :=
    ∀ v : V, ¬ Relation.TransGen (fun x y ↦ (x, y) ∈ A) v v
  let P : Finset (Finset (V × V)) := E.powerset.filter isAcyc
  have hPne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset E), fun _ hv ↦ by
      cases hv with
      | single h => exact Finset.notMem_empty _ h
      | tail _ h => exact Finset.notMem_empty _ h⟩⟩
  obtain ⟨A, hAP, hAmax⟩ := Finset.exists_max_image P Finset.card hPne
  obtain ⟨hAE, hAacyc⟩ := Finset.mem_filter.mp hAP
  rw [Finset.mem_powerset] at hAE
  let R : V → V → Prop := fun x y ↦ (x, y) ∈ A
  have hcomp : ∀ u v : V, (u, v) ∈ E → Relation.TransGen R u v ∨ Relation.TransGen R v u := by
    intro u v huv
    by_cases hmem : (u, v) ∈ A
    · exact Or.inl (.single hmem)
    · right
      have hBnot : ¬ isAcyc (insert (u, v) A) := fun hBa ↦ by
        have hle := hAmax (insert (u, v) A)
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset huv hAE), hBa⟩)
        rw [Finset.card_insert_of_notMem hmem] at hle
        omega
      dsimp only [isAcyc] at hBnot
      push Not at hBnot
      obtain ⟨w, hw⟩ := hBnot
      rcases transGen_insert hw with hR | ⟨hwu, hvw⟩
      · exact absurd hR (hAacyc w)
      · have huv_ne : u ≠ v := (Finset.mem_filter.mp huv).2.1
        rcases hvw with rfl | hvw' <;> rcases hwu with rfl | hwu'
        · exact absurd rfl huv_ne
        · exact hwu'
        · exact hvw'
        · exact hvw'.trans hwu'
  have hA_lt : ∀ L : List V, L.IsChain R → L.length < k := fun L hc ↦
    hlt L (isChain_nodup hAacyc hc)
      (List.isChain_iff_getElem.mpr fun i hi ↦
        (Finset.mem_filter.mp (hAE (List.isChain_iff_getElem.mp hc i hi))).2.2)
  let S : V → Finset ℕ := fun v ↦
    (Finset.range k).filter fun m ↦ ∃ L : List V, L.length = m + 1 ∧ L.head? = some v ∧ L.IsChain R
  have hS0 : ∀ v : V, 0 ∈ S v := fun v ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨[v], rfl, rfl, by simp⟩⟩
  let rk : V → ℕ := fun v ↦ (S v).max' ⟨0, hS0 v⟩
  have hrk_lt : ∀ v : V, rk v < k - 1 := fun v ↦ by
    obtain ⟨_, ⟨L, hlen, _, hc⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem (S v) ⟨0, hS0 v⟩)
    have := hA_lt L hc
    dsimp only [rk]
    omega
  have hrk_step : ∀ {x y : V}, R x y → rk y < rk x := by
    intro x y hxy
    obtain ⟨_, ⟨L, hlen, hhd, hc⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem (S y) ⟨0, hS0 y⟩)
    cases L with
    | nil => cases hhd
    | cons y' t =>
      have hy' : y' = y := Option.some.inj hhd
      subst y'
      have hc' : (x :: y :: t).IsChain R := List.isChain_cons_cons.mpr ⟨hxy, hc⟩
      have hlen' : (x :: y :: t).length < k := hA_lt (x :: y :: t) hc'
      have hmem : rk y + 1 ∈ S x := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp only [rk]; rw [List.length_cons, hlen] at hlen'; omega),
          ⟨x :: y :: t, by dsimp only [rk]; rw [List.length_cons, hlen], rfl, hc'⟩⟩
      have hle : rk y + 1 ≤ rk x := Finset.le_max' (S x) (rk y + 1) hmem
      omega
  have hrk_trans : ∀ {x y : V}, Relation.TransGen R x y → rk y < rk x := by
    intro x y h
    induction h with
    | single hxy => exact hrk_step hxy
    | tail _ hbc ih => exact lt_trans (hrk_step hbc) ih
  apply hχ
  refine ⟨rk,fun v _ => hrk_lt v,?_⟩
  intro u _ v _ e eq
  rcases hcomp u v (mem_filter.mpr ⟨mem_univ _,o.ne e,e⟩) with h | h
  · exact (hrk_trans h).ne eq.symm
  exact (hrk_trans h).ne eq

def LinearRows (T : Digraph (Fin k)) (L : Finset (Fin k)) :=
  ∃ d : Fin k → ℕ, (∀ j ∈ L, d j < L.card) ∧ Set.InjOn d L ∧
    ∀ i ∈ L, ∀ j ∈ L, T.Adj i j → d j = d i + 1

theorem linePrice (o : Asym A) (tr : IsOrientedTree T) (lin : LinearRows T L)
    (m : q ∈ L) : Paint A (W \ centers A T W L q) (L.card-1) := by
  by_cases two : 2 ≤ L.card
  · let H := W \ centers A T W L q
    let R : ↥H → ↥H → Prop := fun u v => A u.val v.val
    by_contra no
    have bad : ¬Paint R univ (L.card-1) := by
      rintro ⟨f,b,c⟩
      apply no
      refine ⟨fun u => if h : u ∈ H then f ⟨u,h⟩ else 0,?_,?_⟩
      · intro u n
        change u ∈ H at n
        simp only [dif_pos n]
        exact b _ (mem_univ _)
      intro u n v l e
      change u ∈ H at n
      change v ∈ H at l
      simp only [dif_pos n,dif_pos l]
      exact c ⟨u,n⟩ (mem_univ _) ⟨v,l⟩ (mem_univ _) e
    obtain ⟨l,len,nd,ch⟩ := fullChain R (fun _ _ => o _ _) two bad
    obtain ⟨d,lt,inj,step⟩ := lin
    have bound (v) (n : v ∈ L) : d v < l.length := len.symm ▸ lt v n
    let f (v) := if n : v ∈ L then (l[d v]'(bound v n)).val else (l[0]'(by omega)).val
    have val (v) (n : v ∈ L) : f v = (l[d v]'(bound v n)).val := dif_pos n
    have mem (v) (n : v ∈ L) : f v ∈ H := by rw [val v n]; exact Subtype.property _
    refine (mem_sdiff.mp (mem q m)).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp (mem q m)).1,f,⟨fun _ n => (mem_sdiff.mp (mem _ n)).1,?_,?_⟩,rfl⟩)
    · intro u a v b e
      rw [val _ a,val _ b] at e
      exact inj a b (nd.getElem_inj_iff.mp (Subtype.ext e))
    intro u a v b e
    have uv := step u a v b e
    have ds : d u + 1 < l.length := uv ▸ bound v b
    have t := List.isChain_iff_getElem.mp ch (d u) ds
    rw [val _ a,val _ b]
    exact (show R (l[d u]'(bound u a)) (l[d v]'(bound v b)) from by
      simpa only [uv] using t)
  have eq : L = {q} := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
    (by simp; omega) |>.symm
  have z : W \ centers A T W L q = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y u
    obtain ⟨a,b⟩ := mem_sdiff.mp u
    apply b
    refine mem_filter.mpr ⟨a,fun _ => y,⟨fun _ _ => a,?_,?_⟩,rfl⟩
    · simp [eq,Set.InjOn]
    intro i r j s e
    exact False.elim (Asym.ne tr.1 e (by simp [eq] at r s; exact r.trans s.symm))
  rw [z]
  exact ⟨fun _ => 0,by simp,by simp⟩

theorem costOfPort (o : Asym A)
    (br : Port T F L q h)
    (adj : (fromRel T.Adj).Adj h q)
    (bound : ∀ W : Finset V, Paint A (W \ centers A T W L q) n)
    (no : ¬∃ z ∈ centers A T (spare S K ∅ F L w) L q, arcOk A T q h z (w h)) :
    Paint A (choices A T (S \ K) q h (w h)) (F.card - L.card - 1 + n) := by
  let R := (F \ L).erase h
  have d := card_sdiff_add_card_eq_card br.1
  have t := card_erase_add_one br.2.2.1
  have pos := card_pos.mpr (show L.Nonempty from ⟨q,br.2.1⟩)
  have e : (R.image w).card + n ≤ F.card - L.card - 1 + n := by
    have z : (R.image w).card ≤ R.card := card_image_le
    change R.card + 1 = _ at t
    omega
  refine (splitColors (paintSize o (R.image w)) ?_).mono Subset.rfl e
  refine (bound (spare S K ∅ F L w)).mono ?_ le_rfl
  intro z zm
  obtain ⟨v,n⟩ := mem_sdiff.mp zm
  obtain ⟨s,a⟩ := mem_filter.mp v
  have ne : z ≠ w h := by
    rcases ((fromRel_adj _ _ _).mp adj).2 with u|u
    · exact (o.ne (a.2 u)).symm
    exact o.ne (a.1 u)
  have out : z ∉ (F \ L).image w := by
    intro bad
    obtain ⟨j,m,p⟩ := mem_image.mp bad
    exact n (mem_image.mpr ⟨j,mem_erase.mpr ⟨fun jh => ne (p.symm.trans (by rw [jh])),m⟩,p⟩)
  refine mem_sdiff.mpr ⟨?_,fun c => no ⟨z,c,a⟩⟩
  rw [spare,sdiff_empty]
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp s).1,out⟩,(mem_sdiff.mp s).2⟩

def Available (A : V → V → Prop) (T : Digraph (Fin k)) (S K : Finset V)
    (F : Finset (Fin k)) (h : Fin k) (y : V) (L : Finset (Fin k)) :=
  ∃ q, Port T F L q h ∧ (fromRel T.Adj).Adj h q ∧
    ∃ n : ℕ, (∀ W : Finset V, Paint A (W \ centers A T W L q) n) ∧
    ¬Paint A (choices A T (S \ K) q h y) (F.card - L.card - 1 + n)

theorem lineAvailable (o : Asym A) (tr : IsOrientedTree T) (br : Port T F L q h)
    (adj : (fromRel T.Adj).Adj h q) (lin : LinearRows T L)
    (many : ¬Paint A (choices A T (S \ K) q h y) (F.card-2)) :
    Available A T S K F h y L := by
  refine ⟨q,br,adj,L.card-1,fun _ => linePrice o tr lin br.2.1,?_⟩
  have l := card_pos.mpr (show L.Nonempty from ⟨q,br.2.1⟩)
  have r := card_pos.mpr (show (F \ L).Nonempty from ⟨h,br.2.2.1⟩)
  have d := card_sdiff_add_card_eq_card br.1
  exact fun p => many (p.mono Subset.rfl (by omega))

noncomputable def frozen (A : V → V → Prop) (T : Digraph (Fin k)) (S K : Finset V)
    (F : Finset (Fin k)) (h : Fin k) (g : Fin k → V) :=
  F.filter fun j => ¬∃ L, Available A T S K F h (g h) L ∧ j ∈ L ∧ 0 < hits K L g

theorem clearAll (o : Asym A) (tr : IsOrientedTree T) (hc : h ∈ F)
    (b : Fits A T F S g)
    (cover : ∀ r ∈ F, g r ∈ K → ∃ L, Available A T S K F h (g h) L ∧ r ∈ L) :
    let M := frozen A T S K F h g
    h ∈ M ∧ ∃ w, Fits A T F S w ∧ (∀ j ∈ M, w j = g j) ∧ hits K F w = 0 := by
  intro M
  have hm : h ∈ M := by
    refine mem_filter.mpr ⟨hc,?_⟩
    rintro ⟨L,⟨q,br,_⟩,m,_⟩
    exact (mem_sdiff.mp br.2.2.1).2 m
  obtain ⟨w,opt,t⟩ := bestCopy b K M
  refine ⟨hm,w,opt.1,t,?_⟩
  by_contra no
  obtain ⟨z,zm⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
  obtain ⟨v,n⟩ := mem_inter.mp zm
  obtain ⟨r,rc,rfl⟩ := mem_image.mp v
  have rm : r ∉ M := by
    intro u
    obtain ⟨L,a,p⟩ := cover r rc (t _ u ▸ n)
    exact (mem_filter.mp u).2 ⟨L,a,p,budgetPos p (t _ u ▸ n)⟩
  have ex : ∃ L, Available A T S K F h (g h) L ∧ r ∈ L ∧ 0 < hits K L g :=
    of_not_not fun u => rm (mem_filter.mpr ⟨rc,u⟩)
  obtain ⟨L,a,p,d⟩ := ex
  have keep : M ⊆ F \ L := by
    intro j m
    exact mem_sdiff.mpr ⟨(mem_filter.mp m).1,
      fun l => (mem_filter.mp m).2 ⟨L,a,l,d⟩⟩
  obtain ⟨q,br,adj,l,bound,many⟩ := a
  rw [← t _ hm] at many
  apply many
  refine costOfPort o br adj bound ?_
  rintro ⟨v,m,e⟩
  exact locked tr br opt keep (B:=∅) (by rw [card_empty];exact budgetPos p n) v m e

theorem recompose (o : Asym A) (tr : IsOrientedTree T) (ic : i ∈ C) (hc : h ∈ Cᶜ)
    (cut : bridgeOnly T C i h) (a : Fits A T C S f) (b : Fits A T Cᶜ S g)
    (e : arcOk A T i h (f i) (g h))
    (cover : ∀ r ∈ Cᶜ, g r ∈ C.image f →
      ∃ L, Available A T S (C.image f) Cᶜ h (g h) L ∧ r ∈ L) :
    ∃ w, Fits A T univ S w ∧ w i = f i ∧ w h = g h ∧ (∀ j ∈ C, w j = f j) ∧
      ∀ j ∈ frozen A T S (C.image f) Cᶜ h g, w j = g j := by
  obtain ⟨hm,v,t,keep,zero⟩ := clearAll o tr hc b cover
  obtain ⟨w,z,l,r⟩ := zeroTie tr ic hc cut a t hm (filter_subset _ _) keep e zero
  exact ⟨w,z,l _ ic,r _ hm,l,r⟩

theorem repairByLines (o : Asym A) (tr : IsOrientedTree T) (ic : i ∈ C) (hc : h ∈ Cᶜ)
    (cut : bridgeOnly T C i h) (a : Fits A T C S f) (b : Fits A T Cᶜ S g)
    (e : arcOk A T i h (f i) (g h))
    (cover : ∀ r ∈ Cᶜ, g r ∈ C.image f → ∃ L q, r ∈ L ∧ Port T Cᶜ L q h ∧
      (fromRel T.Adj).Adj h q ∧ LinearRows T L ∧
      ¬Paint A (choices A T (S \ C.image f) q h (g h)) (Cᶜ.card-2)) :
    ∃ w, Fits A T univ S w ∧ w i = f i ∧ w h = g h ∧ (∀ j ∈ C, w j = f j) ∧
      ∀ j ∈ frozen A T S (C.image f) Cᶜ h g, w j = g j := by
  apply recompose o tr ic hc cut a b e
  intro r m n
  obtain ⟨L,q,u,br,adj,lin,many⟩ := cover r m n
  exact ⟨L,lineAvailable o tr br adj lin many,u⟩

end FixedBridge
