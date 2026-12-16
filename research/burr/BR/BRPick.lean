import BRAnchor
namespace BurrP1.Twin.Spine.Multi.Seven
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s : ℕ}
set_option maxHeartbeats 1800000

include ori in
theorem anchorPath (S : Finset V) (ne : S.Nonempty) (hc : 0<c)
    (deg : ∀ x ∈ S, max (c+2) (b+2) ≤ (inc A S x).card)
    (up : ∀ x ∈ S, (out A univ x).card ≤ b+c) :
    ∃ p : Fin (c+1) → V, Function.Injective p ∧
      (∀ j, p j ∈ S) ∧ (∀ j l,j.val+1=l.val → A (p j) (p l)) ∧
      ∀ i, 1 ≤ (options A S (univ.image p) (p i)).card ∧
        (i.val+1<c+1 → 2 ≤ (options A S (univ.image p) (p i)).card) := by
  obtain ⟨q,qi,qs,qe⟩ := regSequence A (n:=c) S ne
    (fun x hx => by have := deg x hx;omega)
  let B := univ.image q
  have mem (l) : q l ∈ B := mem_image_of_mem _ (mem_univ _)
  have bs : B ⊆ S := image_subset_iff.mpr (fun l _ => qs l)
  have len : B.card = c := by rw [show B=univ.image q from rfl,
    card_image_of_injective _ qi,card_univ,Fintype.card_fin]
  let o : Fin c := ⟨0,by omega⟩
  obtain ⟨x,xs,xu,alt⟩ := anchor A ori S B bs len deg up _ (mem o)
  let p : Fin (c+1) → V := Fin.cons x q
  have sep (l) : x ≠ q l := fun e => (mem_sdiff.mp xs).2 (e.symm ▸ mem l)
  have image : univ.image p = insert x B := by
    ext w
    constructor
    · intro h
      obtain ⟨l,_,rfl⟩ := mem_image.mp h
      cases l using Fin.cases with
      | zero => simp [p]
      | succ l => rw [show p l.succ=q l by simp [p]];exact mem_insert_of_mem (mem l)
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [p]⟩
    obtain ⟨l,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨l.succ,mem_univ _,by simp [p]⟩
  have pi : Function.Injective p := by
    intro l k
    cases l using Fin.cases <;> cases k using Fin.cases <;> simp [p]
    · exact fun h => (sep _ h).elim
    · exact fun h => (sep _ h.symm).elim
    exact fun h => qi h
  have ps (k) : p k ∈ S := by
    cases k using Fin.cases with
    | zero => simpa [p] using (mem_sdiff.mp xs).1
    | succ l => simpa [p] using qs l
  have path : ∀ i j,i.val+1=j.val → A (p i) (p j) := by
    intro l k e
    cases k using Fin.cases with
    | zero => simp at e
    | succ k =>
      cases l using Fin.cases with
      | zero =>
        rw [show k=o from Fin.ext (by simp at e;unfold o;omega)]
        simpa [p] using xu
      | succ l => simpa [p] using qe l k (by simp at e;omega)
  refine ⟨p,pi,ps,path,?_⟩
  intro i
  rw [← image] at alt
  rcases alt with low | yes
  · have lower (l) : 1+(c+1) ≤ (inc A S (p l)).card := by have := deg _ (ps l);omega
    have e := bill A S (univ.image p) (p i)
    have := outside A ori S p i
    have := lower i
    refine ⟨by omega,?_⟩
    intro h
    have := regSpare A ori S p pi path lower i h
    omega
  have := yes (p i) (mem_image_of_mem _ (mem_univ _))
  exact ⟨by omega,fun _ => this⟩

omit [Fintype V] in
theorem matchPair (S : Finset V) (p : Fin c → V)
    (ok : ∀ i, 1 ≤ (options A S (univ.image p) (p i)).card ∧
      (i.val+1<c → 2 ≤ (options A S (univ.image p) (p i)).card))
    (a : Fin 2 → Fin c) (ai : Function.Injective a) :
    ∃ g : Fin 2 → V, Function.Injective g ∧
      (∀ z,A (g z) (p (a z)) ∧ g z ∉ univ.image p) ∧
      ∀ z,g z ∈ S ∧ ∃ v ∈ univ.image p, ¬A (g z) v := by
  let L := fun z => options A S (univ.image p) (p (a z))
  have hall (J : Finset (Fin 2)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,low⟩ := J.exists_min_image (fun z => (a z).val) ne
      have sz : J.card ≤ 2 := by simpa using card_le_univ J
      have sub : L i ⊆ J.biUnion L := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
      apply le_trans _ (card_le_card sub)
      dsimp [L]
      obtain ⟨one,two⟩ := ok (a i)
      by_cases live : (a i).val+1<c
      · exact sz.trans (two live)
      have sm : J ⊆ {i} := by
        intro z hz
        have := low z hz
        exact mem_singleton.mpr (ai (Fin.ext (by omega)))
      have := card_le_card sm
      rw [card_singleton] at this;omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have h (z) := mem_filter.mp (good z)
  exact ⟨g,gi,fun z => ⟨(mem_filter.mp (mem_sdiff.mp (h z).1).1).2,
    (mem_sdiff.mp (h z).1).2⟩,fun z => ⟨(mem_filter.mp (mem_sdiff.mp (h z).1).1).1,(h z).2⟩⟩
#print axioms anchorPath
#print axioms matchPair
end BurrP1.Twin.Spine.Multi.Seven
