import MixedSide
namespace BurrP1.Twin.Thirteen
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
  [DecidableRel A] (ori : ∀ u v, A u v → ¬ A v u) {r s a b i j m R S : ℕ}

def Setup (R s b m : ℕ) :=
  ∃ x : V, ∃ P Q : Finset V, P.card = R ∧ Q.card = s ∧ m < (out A univ x).card ∧
    (∀ z ∈ P, A z x ∧ m < (out A univ z).card) ∧
    (∀ z ∈ Q, A x z) ∧ Expand A (b+R) s Q

omit [DecidableEq V] in
theorem liftOut (x : V) (Z : Finset V) : (out A Z x).card ≤ (out A univ x).card :=
  card_le_card (filter_subset_filter _ (subset_univ _))

theorem setup {X G : Finset V} (high : ∀ z ∈ X, m < (out A univ z).card)
    (good : Expand A (b+R) s G) (choice : ∃ x ∈ X, R ≤ (inc A X x).card ∧ s ≤ (out A G x).card) :
    Setup A R s b m := by
  obtain ⟨x,hx,l,r⟩ := choice
  obtain ⟨P,p,u⟩ := exists_subset_card_eq l
  obtain ⟨Q,q,v⟩ := exists_subset_card_eq r
  refine ⟨x,P,Q,u,v,high _ hx,fun z h => ⟨(mem_filter.mp (p h)).2,high _ (mem_filter.mp (p h)).1⟩,
    fun _ h => (mem_filter.mp (q h)).2,?_⟩
  intro U sub
  exact good U (sub.trans (q.trans (filter_subset _ _)))

include ori in
theorem findSetup (pr : 0 < R) (ps : 0 < S)
    (cap : R+S+r+s ≤ m+1)
    (small : b+R+s ≤ m+1) (small' : a+S+r ≤ m+1)
    (fit : a+S+r+S ≤ m+1 ∨ b+R+s+R ≤ m+1)
    (chi : ((2*m+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Setup A R s b m ∨ Setup (flip A) S r a m := by
  obtain ⟨Z,_,bad,minD⟩ := Density.core A ori (p:=2*m+1) (by omega) chi
  change ∀ x ∈ Z, 2*m+1 ≤ (inc A Z x).card + (out A Z x).card at minD
  let X := Z.filter fun x => m < (out A univ x).card
  let Y := Z \ X
  have xh : ∀ z ∈ X, m < (out A univ z).card := fun _ h => (mem_filter.mp h).2
  have yh : ∀ z ∈ Y, m < (out (flip A) univ z).card := by
    intro z hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    have e : (out A univ z).card ≤ m := le_of_not_gt (fun h => v (mem_filter.mpr ⟨u,h⟩))
    have := minD z u
    have := liftOut A z Z
    apply lt_of_lt_of_le _ (liftOut (flip A) z Z)
    change m < (inc A Z z).card
    omega
  have dis : Disjoint X Y := Finset.disjoint_left.mpr (fun _ h u => (mem_sdiff.mp u).2 h)
  obtain ⟨G,ge,gh,gt⟩ := pool A ori (b+R) s (Weak A X R)
  obtain ⟨F,fe,fk,ft⟩ := pool (flip A) (fun x y => ori y x) (a+S) r (Weak (flip A) Y S)
  have xf : X ⊆ F := by
    intro x hx;by_contra h
    have v : (out A univ x).card < a+S+r := (ft x (fun t => Finset.disjoint_left.mp dis hx (mem_filter.mp t).1) h).2
    have := xh x hx;omega
  have yg : Y ⊆ G := by
    intro y hy;by_contra h
    have v : (out (flip A) univ y).card < b+R+s := (gt y (fun t => Finset.disjoint_left.mp dis.symm hy (mem_filter.mp t).1) h).2
    have := yh y hy;omega
  have eq : Z = X ∪ Y := by unfold Y;rw [union_sdiff_of_subset (show X ⊆ Z from filter_subset _ _)]
  rcases fit with t|t
  · exact (chooseSide A ori Z X Y F G dis eq xf yg gh gt ft pr ps cap small t bad).imp
      (setup A xh ge) (setup (flip A) yh fe)
  have b' : ¬ Density.colours (flip A) Z (2*m+1) := by
    rintro ⟨f,hf⟩
    exact bad ⟨f,fun x h y k a e => hf y k x h a e.symm⟩
  have res := chooseSide (flip A) (fun x y => ori y x) Z Y X G F dis.symm
    (eq.trans (union_comm _ _)) yg xf fk ft gt ps pr (by omega) small' t b'
  exact res.symm.imp (setup A xh ge) (setup (flip A) yh fe)

theorem reserve {P Q : Finset V} {x : V} (ps : P.card=R) (qs : Q.card=s)
    (room : Expand A (b+R) s Q)
    (q : Fin s → V) (onto : ∀ y, y ∈ Q ↔ ∃ i, q i = y)
    (d : Fin b → Fin s) (sur : Function.Surjective d) :
    ∃ g : Fin b → V, Function.Injective g ∧
      ∀ u, g u ∉ insert x (P ∪ Q) ∧ A (g u) (q (d u)) := by
  let B := insert x (P ∪ Q)
  let w := q ∘ d
  let L := fun z => inc A univ (w z) \ B
  have full : univ.image w = Q := by
    ext y
    rw [onto]
    constructor
    · intro h;obtain ⟨z,_,rfl⟩ := mem_image.mp h;exact ⟨d z,rfl⟩
    rintro ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := sur i
    exact mem_image.mpr ⟨z,mem_univ _,by simp [w,hz]⟩
  have hall (J : Finset (Fin b)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · let U := J.image w
      have sub : U ⊆ Q := (image_mono w (subset_univ J)).trans full.subset
      obtain ⟨y,hy,gt⟩ := room U sub (ne.image w) ((card_le_card sub).trans qs.le)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have bound : inc A univ (w z) \ U ⊆ insert x (P ∪ (Q \ U) ∪ J.biUnion L) := by
        intro v hv
        obtain ⟨u,vn⟩ := mem_sdiff.mp hv
        by_cases e : v ∈ B
        · simp only [B,mem_insert,mem_union] at e
          simp only [mem_insert,mem_union,mem_sdiff];tauto
        exact mem_insert.mpr (.inr (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨u,e⟩⟩)))
      have := (card_le_card bound).trans (card_insert_le _ _)
      have := card_union_le (P ∪ (Q \ U)) (J.biUnion L)
      have := card_union_le P (Q \ U)
      have := card_sdiff_add_card_eq_card sub
      have c := Half.loadCount w J univ (subset_univ _)
      rw [full,card_univ,Fintype.card_fin] at c
      change J.card+Q.card ≤ b+U.card at c
      omega
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨g,gi,fun u => ⟨(mem_sdiff.mp (gl u)).2,(mem_filter.mp (mem_sdiff.mp (gl u)).1).2⟩⟩

include ori in
theorem finish {I : Type} [Fintype I] (B : Finset V) (w : I → V)
    (inside : ∀ z, w z ∈ B)
    (enough : ∀ z, B.card + Fintype.card I ≤ (out A univ (w z)).card+1) :
    ∃ g : I → V, Function.Injective g ∧ ∀ z, g z ∉ B ∧ A (w z) (g z) := by
  let L := fun z => out A univ (w z) \ B
  have hall (J : Finset I) : J.card ≤ (J.biUnion L).card := by
    by_cases h : J.Nonempty
    · obtain ⟨z,hz⟩ := h
      let N := out A univ (w z)
      have tight : N ∩ B ⊆ B.erase (w z) := by
        intro v hv
        obtain ⟨p,q⟩ := mem_inter.mp hv
        have a := (mem_filter.mp p).2
        exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ a a,q⟩
      have sub : N \ B ⊆ J.biUnion L := fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩
      have c := enough z
      change _ ≤ N.card+1 at c
      have h1 := card_le_card tight
      have h2 := card_le_card sub
      have h3 := card_erase_add_one (inside z)
      have h4 := card_sdiff_add_card_inter N B
      have := card_le_univ J
      omega
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨g,gi,gl⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  exact ⟨g,gi,fun u => ⟨(mem_sdiff.mp (gl u)).2,(mem_filter.mp (mem_sdiff.mp (gl u)).1).2⟩⟩
#print axioms liftOut
#print axioms setup
#print axioms findSetup
#print axioms reserve
#print axioms finish
end BurrP1.Twin.Thirteen
