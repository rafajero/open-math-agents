import RelaySlide
namespace BurrP1.Twin.Spine.Relay
open Finset SimpleGraph Wide
open scoped Classical
variable {V : Type} [Fintype V] {c d a m s : ℕ}

def weight (r j : Fin c) : ℕ :=
  if j=r then 0 else if j.val=0 then r.val+2 else
    min (if j.val=1 then r.val+1 else r.val) (c-j.val)

-- A bound at the last two vertices, even with a completely unranked tip.
set_option maxHeartbeats 1200000 in
theorem low (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (f : V → ℕ) (safe : Wide.Reserve A m s f)
    (budget : c+d=m+2) (P : Fin c → V) (y : V) (j : Fin c)
    (path : ∀ i j, i.val+1=j.val → A (P j) (P i))
    (pos : 0 < f (P j)) (cap : f (P j) ≤ a+j.val) (small : j.val ≤ 1) :
    2*d ≤ 2*(inc A univ (P j) \ insert y (univ.image P)).card+
      (if j.val=0 then a+2 else a+1) := by
  obtain ⟨t,_,lt,cnt⟩ := safe _ pos
  let B := insert y (univ.image P)
  let I := inc A (pool f t) (P j)
  have size : B.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (by simp : (univ : Finset (Fin c)).card ≤ c)) _)
  have mem (v) : P v ∈ B := mem_insert_of_mem (mem_image_of_mem P (mem_univ v))
  have sub : I ∩ B ⊆ B.erase (P j) := by
    intro v hv
    obtain ⟨g,b⟩ := mem_inter.mp hv
    have e := (mem_filter.mp g).2
    exact mem_erase.mpr ⟨by rintro rfl;exact ori _ _ e e,b⟩
  have u := card_le_card sub
  have v := card_erase_add_one (mem j)
  have t1 := card_sdiff_add_card_inter I B
  have t2 := card_le_card (show I \ B ⊆ inc A univ (P j) \ B from
    sdiff_subset_sdiff (filter_subset_filter _ (subset_univ _)) Subset.rfl)
  change 2*m+1 ≤ 2*I.card+t at cnt
  change 2*d ≤ 2*(inc A univ (P j) \ B).card+_
  split
  · omega
  let i : Fin c := ⟨0,by omega⟩
  have e := path i j (by dsimp [i];omega)
  have pi : P i ∈ B.erase (P j) := mem_erase.mpr ⟨fun h => ori _ _ e (by rw [h] at e ⊢;exact e),mem i⟩
  have sub' : I ∩ B ⊆ (B.erase (P j)).erase (P i) := by
    intro z hz
    refine mem_erase.mpr ⟨?_,sub hz⟩
    rintro rfl
    exact ori _ _ e (mem_filter.mp (mem_inter.mp hz).1).2
  have := card_erase_add_one pi
  have := card_le_card sub'
  omega
#print axioms low

set_option maxHeartbeats 1800000 in
theorem onPrefix (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (r j : Fin c) (len : c=r.val+1+a) (jl : j.val ≤ r.val) (hi : 2 ≤ j.val)
    (budget : c+d=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (p : Fin c → V) (ceil : ∀ i, f (p i) ≤ r.val+i.val) (positive : ∀ i, 0 < f (p i))
    (mono : ∀ i j : Fin c, i.val < j.val → f (p i) < f (p j))
    (path : ∀ i j, i.val+1=j.val → A (p j) (p i)) (pi : Function.Injective (f ∘ p))
    (P : Fin c → V) (y : V) (agree : ∀ j, j.val ≤ r.val → P j=p j) :
    2*d ≤ 2*(inc A univ (P j) \ insert y (univ.image P)).card+r.val := by
  let h := fun v : Fin (r.val+1) => (⟨v.val,by omega⟩ : Fin c)
  let u := p ∘ h
  have ui : Function.Injective (f ∘ u) := pi.comp (show Function.Injective h from
    fun _ _ e => Fin.ext (congrArg (@Fin.val c) e))
  have fit (v : Fin (r.val+1)) : 0 < f (u v) ∧ f (u v) ≤ r.val+1+r.val-1 :=
    ⟨positive _,(ceil (h v)).trans (by dsimp [h];omega)⟩
  let i : Fin c := ⟨j.val-1,by omega⟩
  let z : Fin c := ⟨j.val-2,by omega⟩
  have Y : i.val+1=j.val := by dsimp [i];omega
  have Z : z.val+1=i.val := by dsimp [z,i];omega
  have incl (v : Fin c) (b : v.val ≤ r.val) : p v ∈ univ.image u :=
    mem_image.mpr ⟨⟨v.val,by omega⟩,mem_univ _,rfl⟩
  have full := (Jump.inside A ori f ok.safe u ui fit (p j) (p i) (p z) y
    (incl j jl) (incl i (by omega)) (incl z (by omega)) (path _ _ Y)
    (mono z i (by omega)) (mono i j (by omega)) (a:=a) (d:=d) (by omega)).1
  let D := univ.filter fun v : Fin c => r.val < v.val
  have dc : D.image Fin.val ⊆ Ico (r.val+1) c := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨(mem_filter.mp hk).2,k.isLt⟩
  have ct := card_le_card dc
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at ct
  have cd : (D.image P).card ≤ D.card := card_image_le
  rw [agree j jl]
  have sub : inc A univ (p j) \ insert y (univ.image u) ⊆
      (inc A univ (p j) \ insert y (univ.image P)) ∪ D.image P := by
    intro v hv
    obtain ⟨g,b⟩ := mem_sdiff.mp hv
    by_cases t : v ∈ insert y (univ.image P)
    · rcases mem_insert.mp t with e|e
      · exact False.elim (b (mem_insert.mpr (.inl e)))
      obtain ⟨k,hk,rfl⟩ := mem_image.mp e
      by_cases l : k.val ≤ r.val
      · rw [agree k l] at b
        exact False.elim (b (mem_insert_of_mem (incl k l)))
      exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,by omega⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨g,t⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega
#print axioms onPrefix
end BurrP1.Twin.Spine.Relay
