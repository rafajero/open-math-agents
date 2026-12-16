import PairGate
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   A local obstruction on the non-neighbours of a vertex. -/
namespace E628.ShortSide
open Finset E628.Block E628.Partners E628.Escape
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A : Finset V} {u v z x y : V}

omit [DecidableEq V] in
theorem included : nb G R u ⊆ R := fun _ h => ((nbMem G).mp h).1

omit [DecidableEq V] in
theorem apart (thin : Thin G R) (ur : u ∈ R) (vr : v ∈ R) (uv : G.Adj u v) :
    Disjoint (nb G R u) (nb G R v) := by
  exact disjoint_left.mpr fun t a b =>
    thin u ur v vr t (included G a) uv ((nbMem G).mp a).2 ((nbMem G).mp b).2

theorem seven (h : Rich G R 6) (thin : Thin G R) (zr : z ∈ R) :
    (nb G R z).card + 7 ≤ R.card := by
  obtain ⟨x,xr,zx,_⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h zr z
  have sub := union_subset (included G (R:=R) (u:=z)) (included G (R:=R) (u:=x))
  have b := pairCost G (by decide : 3 ≤ 6) h thin zr xr zx
    (T:=R \ (nb G R z ∪ nb G R x)) (by
      intro p pr a c
      exact mem_sdiff.mpr ⟨pr,fun m => (mem_union.mp m).elim
        (fun q => a ((nbMem G).mp q).2) (fun q => c ((nbMem G).mp q).2)⟩)
  rw [card_sdiff_of_subset sub,card_union_of_disjoint (apart G thin zr xr zx)] at b
  change 2 ≤ _ at b
  have d := (h x xr).1
  omega

/- Two different vertices cannot both send all their neighbours into
the same five positions. -/
omit [DecidableEq V] in
theorem unique (h : Rich G R 6) (ur : u ∈ R) (vr : v ∈ R)
    (ut : nb G R u ⊆ T) (vt : nb G R v ⊆ T) (sm : T.card ≤ 5) : u = v := by
  have d := (h v vr).1
  have eq := eq_of_subset_of_card_le vt (by omega)
  by_contra n
  obtain ⟨p,hp,no⟩ := (h u ur).2 v vr (Ne.symm n)
  exact no ((nbMem G).mp (show p ∈ nb G R v from eq.symm ▸ ut hp)).2

theorem reach (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (small : (R \ nb G R z).card ≤ 7)
    (ur : u ∈ R) (touch : (nb G R u ∩ nb G R z).Nonempty) :
    4 ≤ (nb G R u ∩ nb G R z).card := by
  let A := nb G R z
  let T := (R \ A) \ nb G R u
  have sub : ∀ x ∈ nb G R u ∩ A, nb G R x ⊆ T := by
    intro x hx t ht
    obtain ⟨p,q⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨included G ht,
      fun i => disjoint_left.mp (apart G thin zr (included G q) ((nbMem G).mp q).2) i ht⟩,
      fun i => disjoint_left.mp (apart G thin ur (included G p) ((nbMem G).mp p).2) i ht⟩
  have d := (h u ur).1
  have b : (nb G R u \ A) ⊆ R \ A := fun _ p =>
    mem_sdiff.mpr ⟨included G (mem_sdiff.mp p).1,(mem_sdiff.mp p).2⟩
  have eq : T = (R \ A) \ (nb G R u \ A) := by
    ext t; simp only [T,mem_sdiff];tauto
  have count : T.card + (nb G R u \ A).card = (R \ A).card := by
    rw [eq,card_sdiff_add_card_eq_card b]
  obtain ⟨x,hx⟩ := touch
  have m := (h x (included G (mem_inter.mp hx).1)).1
  have n := card_le_card (sub x hx)
  have total := card_sdiff_add_card_inter (nb G R u) A
  change (R \ A).card ≤ 7 at small
  change 4 ≤ (nb G R u ∩ A).card
  by_contra! bad
  have lim : (nb G R u ∩ A).card ≤ 1 := card_le_one.mpr (by
    intro i hi j hj
    exact unique G h (included G (mem_inter.mp hi).1) (included G (mem_inter.mp hj).1)
      (sub i hi) (sub j hj) (by omega))
  omega

theorem remote (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (size : R.card ≤ 13) (small : (R \ nb G R z).card ≤ 7) :
    ∃ s ∈ R, s ≠ z ∧ ¬ G.Adj z s ∧ Disjoint (nb G R z) (nb G R s) := by
  obtain ⟨x,xr,zx,_⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h zr z
  obtain ⟨t,tr,xt,n⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h xr z
  obtain ⟨s,hs,zs⟩ := (h t tr).2 z zr n.symm
  obtain ⟨sr,ts⟩ := (nbMem G).mp hs
  have zt := thin x xr z zr t tr zx.symm xt
  refine ⟨s,sr,fun e => zt (e ▸ ts.symm),zs,?_⟩
  have p := reach G h thin zr small tr
    ⟨x,mem_inter.mpr ⟨(nbMem G).mpr ⟨xr,xt.symm⟩,(nbMem G).mpr ⟨xr,zx⟩⟩⟩
  apply disjoint_left.mpr
  intro y ya yb
  have q := reach G h thin zr small sr ⟨y,mem_inter.mpr ⟨yb,ya⟩⟩
  have dis : Disjoint (nb G R t ∩ nb G R z) (nb G R s ∩ nb G R z) :=
    (apart G thin tr sr ts).mono inter_subset_left inter_subset_left
  have c := card_le_card (union_subset
    (show nb G R t ∩ nb G R z ⊆ nb G R z from inter_subset_right)
    (show nb G R s ∩ nb G R z ⊆ nb G R z from inter_subset_right))
  rw [card_union_of_disjoint dis] at c
  have a := seven G h thin zr
  omega
#print axioms included
#print axioms apart
#print axioms seven
#print axioms unique
#print axioms reach
#print axioms remote
end E628.ShortSide
