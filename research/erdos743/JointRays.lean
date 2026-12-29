import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Sym.Sym2

/-!
# Simultaneous neighbourhoods in a packing of trees
Rafael Jerônimo de Lima e Silva with OpenAI Codex. Related to the reduction
of @kumagi (#371723) and its sibling proved by @Furanmai (#372263).
The tag of a site records the position owning its projected spoke.
Options are tested locally against the retained edges and prescribed top.
-/
namespace JointRays
open Finset
variable {I V P A E : Type*}

/-- A whole set of spokes costs just one unordered pair of labels. -/
theorem collide (tag : V → P) (i j : P) (x y : V) (ne : i ≠ j) :
    (∃ u v, tag u = i ∧ tag v = j ∧ s(x,u) = s(y,v)) ↔
    s(i,tag x) = s(j,tag y) := by
  rw [Sym2.eq_iff]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    rcases Sym2.eq_iff.mp h with h | h
    · exact (ne (hu.symm.trans ((congrArg tag h.2).trans hv))).elim
    · exact .inr ⟨hu.symm.trans (congrArg tag h.2), (congrArg tag h.1).trans hv⟩
  · rintro (h|h)
    · exact (ne h.1).elim
    · exact ⟨y,x,h.1.symm,h.2,Sym2.eq_swap⟩

theorem choices [Finite I] [DecidableEq E] (L : I → Finset A) (key : A → E) :
    (∀ S : Finset I, S.card ≤ (S.biUnion fun i => (L i).image key).card) ↔
    ∃ f : I → A, (∀ i, f i ∈ L i) ∧ Function.Injective (fun i => key (f i)) := by
  rw [all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨g,hg,hm⟩
    choose f hf he using fun i => mem_image.mp (hm i)
    refine ⟨f,hf,fun i j h => hg ?_⟩
    exact (he i).symm.trans (h.trans (he j))
  · rintro ⟨f,hf,hi⟩
    exact ⟨_,hi,fun i => mem_image_of_mem _ (hf i)⟩

theorem bundles [Finite I] [DecidableEq P] (tag : V → P) (pos : A → P)
    (site : A → V) (L : I → Finset A)
    (sep : ∀ i j, i ≠ j → ∀ a ∈ L i, ∀ b ∈ L j, pos a ≠ pos b) :
    (∀ S : Finset I, S.card ≤
      (S.biUnion fun i => (L i).image fun a => s(pos a,tag (site a))).card) ↔
    ∃ f : I → A, (∀ i, f i ∈ L i) ∧
      ∀ i j, i ≠ j → ∀ u v, tag u = pos (f i) → tag v = pos (f j) →
        s(site (f i),u) ≠ s(site (f j),v) := by
  rw [choices L (fun a => s(pos a,tag (site a)))]
  constructor
  · rintro ⟨f,hf,hi⟩
    refine ⟨f,hf,fun i j h u v hu hv e => h (hi ?_)⟩
    exact (collide tag _ _ _ _ (sep i j h _ (hf i) _ (hf j))).mp ⟨u,v,hu,hv,e⟩
  · rintro ⟨f,hf,dis⟩
    refine ⟨f,hf,fun i j h => ?_⟩
    by_contra hij
    obtain ⟨u,v,hu,hv,e⟩ :=
      (collide tag _ _ (site (f i)) (site (f j)) (sep i j hij _ (hf i) _ (hf j))).mpr h
    exact dis i j hij u v hu hv e

/-- Count forced rays as singleton lists in the expanded demand. -/
theorem confined [Fintype I] [DecidableEq E] (L : I → Finset E) :
    (∀ C : Finset E, (univ.filter fun i => L i ⊆ C).card ≤ C.card) ↔
    ∃ f : I → E, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  rw [← all_card_le_biUnion_card_iff_existsInjective' L]
  constructor
  · intro h S
    apply le_trans _ (h (S.biUnion L))
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩⟩
  · intro h C
    apply le_trans (h _) (card_le_card _)
    intro e he
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hi).2 hm

/-- Schedule each leaf in one growth step avoiding the parent already
used by the prescribed tree. Only one-label cuts can be deficient. -/
theorem schedule {J : Type*} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq P]
    (src : I → P) (ban : J → P) (size : Fintype.card I = Fintype.card J) :
    (∀ a, (univ.filter fun i => src i = a).card +
      (univ.filter fun j => ban j = a).card ≤ Fintype.card J) ↔
    ∃ f : I → J, Function.Injective f ∧ ∀ i, src i ≠ ban (f i) := by
  classical
  let L := fun i => univ.filter fun j => ban j ≠ src i
  have aux (a : P) : (univ.filter fun j => ban j ≠ a).card +
      (univ.filter fun j => ban j = a).card = Fintype.card J := by
    rw [add_comm, ← card_univ]
    exact card_filter_add_card_filter_not (fun j => ban j = a)
  constructor
  · intro h
    have hall : ∀ S : Finset I, S.card ≤ (S.biUnion L).card := by
      intro S
      by_cases full : univ ⊆ S.biUnion L
      · exact (card_le_univ S).trans (by rw [size, ← card_univ]; exact card_le_card full)
      obtain ⟨j,_,hj⟩ := not_subset.mp full
      have same : S ⊆ univ.filter fun i => src i = ban j := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra ne
        exact hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _,Ne.symm ne⟩⟩)
      rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
      · simp [e]
      have eq := (mem_filter.mp (same hi)).2
      have inc : L i ⊆ S.biUnion L := fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩
      have bound := card_le_card inc
      unfold L at bound
      rw [eq] at bound
      have hs := card_le_card same
      have ha := h (ban j)
      have hb := aux (ban j)
      exact hs.trans ((show _ ≤ _ from Nat.le_of_add_le_add_right (ha.trans_eq hb.symm)).trans bound)
    obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
    exact ⟨f,hf,fun i => Ne.symm (mem_filter.mp (hm i)).2⟩
  · rintro ⟨f,hf,hn⟩ a
    have inc : (univ.filter fun i => src i = a).image f ⊆
        univ.filter fun j => ban j ≠ a := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _, fun he => hn i ((mem_filter.mp hi).2.trans he.symm)⟩
    have bound := card_le_card inc
    rw [card_image_of_injective _ hf] at bound
    exact (Nat.add_le_add_right bound _).trans_eq (aux a)

theorem secondLoad (L b f : ℕ) (h : 2*b ≤ L+3) (used : f+1 ≤ b) :
    f ≤ (L+1)/2 := by omega

theorem thirdLoad (L b : ℕ) (h : 3*b ≤ L+3) (pos : 1 ≤ L) :
    b ≤ (L+1)/2 := by omega

theorem tailRoom (r f L : ℕ) (hr : 2*r ≤ L+1) (hf : 2*f ≤ L+1)
    (sep : 2*r ≤ L ∨ 2*f ≤ L) : r+f ≤ L := by omega

theorem column [DecidableEq V] (s : Finset V) (x y : V)
    (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    ((s.erase x).erase y).card + 2 = s.card ∧
    Disjoint ((s.erase x).erase y) {x,y} ∧
    ((s.erase x).erase y) ∪ {x,y} = s := by
  have h := card_erase_add_one (mem_erase.mpr ⟨Ne.symm ne,hy⟩ : y ∈ s.erase x)
  have := card_erase_add_one hx
  refine ⟨by omega,disjoint_left.mpr ?_,?_⟩
  · intro z hz
    simp only [mem_erase] at hz
    simp [hz.1,hz.2.1]
  · ext z
    by_cases a : z = x
    · simp [a,hx]
    by_cases b : z = y
    · simp [b,hy]
    simp [a,b]

/-- Permuting two freely assignable arms resolves the unique possible
coincidence of two loads both strictly above half the number of steps. -/
theorem relabel [Nontrivial V] (L : ℕ) (r f : V → ℕ)
    (hr : ∀ i, 2*r i ≤ L+1) (hf : ∀ i, 2*f i ≤ L+1)
    (sr : ∀ i j, i ≠ j → r i + r j ≤ L)
    (sf : ∀ i j, i ≠ j → f i + f j ≤ L) :
    ∃ e : Equiv.Perm V, ∀ i, r (e i) + f i ≤ L := by
  classical
  by_cases ok : ∀ i, r i + f i ≤ L
  · exact ⟨Equiv.refl _,ok⟩
  push Not at ok
  obtain ⟨i,hi⟩ := ok
  obtain ⟨j,hji⟩ := exists_ne i
  refine ⟨Equiv.swap i j, fun k => ?_⟩
  have a := hr i
  have b := hf i
  have c := sr j i hji
  have d := sf j i hji
  by_cases e : k = i
  · rw [e,Equiv.swap_apply_left]
    omega
  by_cases g : k = j
  · rw [g,Equiv.swap_apply_right]
    omega
  rw [Equiv.swap_apply_of_ne_of_ne e g]
  have := sr k i e
  have := sf k i e
  omega

theorem maxArm (L x r : ℕ) (total : x+r ≤ L+1) (big : r ≤ x) :
    2*r ≤ L+1 := by omega

theorem smallBase (L a b : ℕ) (h : a+b ≤ L) (ord : b ≤ a) :
    2*b ≤ L := by omega

/-- The four seed patterns. For each old column the Boolean flags denote
incidence with x, y and the three possible old parents a,b,c. Parents may
coincide. The entries in each row count X, the first and second double
stars, and the prescribed tree in that order. -/
def once (x d e h : Bool) : Prop :=
  x.toNat + d.toNat + e.toNat + h.toNat = 1

instance (x d e h : Bool) : Decidable (once x d e h) := by
  unfold once
  infer_instance

def lossAtU (k : Fin 4) (a b c : Bool) : Bool :=
  if k = 0 then b else if k = 1 then c else a

theorem seedColumns :
    ∀ (k : Fin 4) (x y a b c : Bool), (x && y) = false →
    ((x || y) && (a || b || c)) = false →
    once (!(y || a)) y (a && k == 3) (a && k != 3) ∧
    once x (!(x || lossAtU k a b c))
      (lossAtU k a b c && (k == 1 || k == 2))
      (lossAtU k a b c && (k == 0 || k == 3)) ∧
    once y false (!(y || (c && k.val < 2))) (c && k.val < 2) := by
  decide

theorem seedTriangle :
    ∀ k : Fin 4,
    once true false false false ∧
    once false false (k == 0) (k != 0) ∧
    once false false (k.val < 2) (2 ≤ k.val) := by
  decide

end JointRays
