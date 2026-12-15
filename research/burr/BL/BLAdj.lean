import BKFit
/- BL. No empate do pivô, as cobranças admitem o corte extremo H−1.
   Nos dois casos, a imagem dos postos adjacentes abaixo do corte
   omite no máximo uma posição. Adaptação de BKTop.chargePrev. -/
namespace BurrP1.Twin.Spine.Packing
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 4500000

open Nine Reach Rebook
variable {s : ℕ}
variable {Q : Finset V}
theorem tightPrev (ori : ∀ x y,A x y → ¬ A y x) (b : Loose A f s r p w)
    (positive : ∀ x∈Q, 0<f x) (fresh : ∀ x∈Q, ∀ j, f x≠f (p j))
    (injQ : Set.InjOn f Q)
    {i : Fin c} (bd : c+d=m+2) (cut : q<f (p i)) (pos : 0<q)
    (cert : PairStage.Bill A m f (p i) q (Terminal.debit A f q (p i)))
    (j : Fin c) (ji : j.val+1=i.val) (early : ∀ x∈Q, f x<f (p j))
    (early2 : ∀ k : Fin c, k.val+1=j.val → ∀ x∈Q, f x<f (p k))
    (N : ℕ) (cnt : let I := inc A (pool f q) (p i)
      I.card + N ≤ (I \ insert w (univ.image p)).card+c+(backers A f p i q).card)
    (eq : 2*(inc A univ (p i) \ (insert w (univ.image p) ∪ Q)).card+
      1+f (p i) ≤ 2*d+2*N) :
    q≤((both A f q (p i)).image f).card+1 ∧ f (p i)≤q+i.val+Q.card+2 ∧
      (q+1=f (p i) ∨ ∀ k : Fin c, k.val+1=j.val → A (p k) (p i)) := by
  let H := f (p i)
  let D := backers A f p i q
  let I := inc A (pool f q) (p i)
  let U := insert w (univ.image p)
  let L := (I ∩ Q).filter fun x => f x<H
  let E := inc A univ (p i) \ (U ∪ Q)
  have part : I \ U ⊆ E ∪ L := by
    intro x hx
    obtain ⟨a,u⟩ := mem_sdiff.mp hx
    by_cases y : x∈Q
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_inter.mpr ⟨a,y⟩,(early x y).trans (b.mono j i (by omega))⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp a).2⟩,fun h => (mem_union.mp h).elim u y⟩)
  have ext : (I \ U).card ≤ E.card+L.card := (card_le_card part).trans (card_union_le _ _)
  have info (x) (hx : x∈L) : x∈Q ∧ q<f x ∧ f x<H ∧ A x (p i) := by
    obtain ⟨h,l⟩ := mem_filter.mp hx
    obtain ⟨e,v⟩ := mem_inter.mp h
    obtain ⟨a,z⟩ := mem_filter.mp e
    exact ⟨v,(mem_filter.mp a).2.resolve_left (positive x v).ne',l,z⟩
  have rankD (j) (hj : j∈D) : q<f (p j) ∧ f (p j)<H ∧ A (p j) (p i) := by
    obtain ⟨l,h,a⟩ := (mem_filter.mp hj).2
    exact ⟨h,b.mono _ _ l,a⟩
  let M := D.image p ∪ L
  have dis : Disjoint (D.image p) L := by
    apply Finset.disjoint_left.mpr
    intro z hz zl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact fresh _ (info _ zl).1 j rfl
  have mc : M.card=D.card+L.card := by
    unfold M;rw [card_union_of_disjoint dis,card_image_of_injective _ (Function.Injective.of_comp b.inj : Function.Injective p)]
  have inj : Set.InjOn f M := by
    intro x hx y hy e
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with g|g
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp g
      exact congrArg p (b.inj e)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (fresh _ (info _ g).1 i e.symm).elim
    · obtain ⟨i,_,rfl⟩ := mem_image.mp g
      exact (fresh _ (info _ h).1 i e).elim
    exact injQ (info _ h).1 (info _ g).1 e
  have mid (x) (hx : x∈M) : q<f x ∧ f x<H ∧ A x (p i) := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h;exact rankD j hj
    exact (info _ h).2
  have debit : M.card ≤ Terminal.debit A f q (p i) := by
    apply card_le_card;intro x hx
    obtain ⟨hi,lo,a⟩ := mid _ hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,a⟩,lo.le⟩
  have prev : f (p j)<H := b.mono _ _ (by omega)
  have bound : M.image f ⊆ Ioo q (f (p j)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    apply mem_Ioo.mpr
    refine ⟨(mid x hx).1,?_⟩
    rcases mem_union.mp hx with h|h
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨lt,_,edge⟩ := (mem_filter.mp hk).2
      have ne : k≠j := by
        rintro rfl
        exact ori _ _ edge (b.path k i ji)
      exact b.mono _ _ (by omega)
    exact early x (info x h).1
  have len := card_le_card bound
  rw [card_image_of_injOn inj,Nat.card_Ioo] at len
  have lo : (both A f q (p i)).image f ⊆ Icc 1 q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h : x∈Rich.Low f q := by
      rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
    exact mem_Icc.mpr (mem_filter.mp h).2
  have cap := card_le_card lo
  rw [Nat.card_Icc] at cap
  change I.card+N ≤ (I \ U).card+c+D.card at cnt
  change 2*E.card+1+H ≤ 2*d+2*N at eq
  change q<H at cut
  have bill := cert.1.2 pos
  change 2*m+1+_ ≤ 2*I.card+_ at bill
  have pair : 2*m+2 ≤ 2*I.card+q := cert.2
  have smallD := Ascent.width D 0 i.val (fun _ h => ⟨Nat.zero_le _,(mem_filter.mp h).2.1⟩)
  have smallL : L.card≤Q.card := card_le_card (fun _ h => (info _ h).1)
  refine ⟨by omega,by omega,?_⟩
  by_cases hi : q+1=H
  · exact .inl hi
  right
  intro k kj
  by_contra ne
  have sub : M.image f ⊆ Ioo q (f (p k)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    apply mem_Ioo.mpr
    refine ⟨(mid x hx).1,?_⟩
    rcases mem_union.mp hx with h|h
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      obtain ⟨lt,_,edge⟩ := (mem_filter.mp hl).2
      have lj : l≠j := by
        rintro rfl
        exact ori _ _ edge (b.path l i ji)
      have lk : l≠k := by rintro rfl;exact ne edge
      exact b.mono _ _ (by omega)
    exact early2 k kj x (info x h).1
  have len2 := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ioo] at len2
  have := b.mono k j (by omega)
  omega

#print axioms tightPrev

end BurrP1.Twin.Spine.Packing
