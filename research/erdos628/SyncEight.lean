import SyncStar
/- Erdős 628 P61. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary results on the (6,3) split. -/
namespace E628.Sync
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I : Finset V} {u v x y z a b : V} {k : ℕ}
variable {F : V → V → Fin k} {f : V → Fin k}

/-- A triangle-free graph of minimum degree five with incomparable
open neighbourhoods and order at least fourteen has maximum degree
at most its order minus eight. No colouring hypothesis. -/
theorem eight (h : Rich G R 6) (thin : Thin G R)
    (zr : z ∈ R) (size : 14 ≤ R.card) : (nb G R z).card + 8 ≤ R.card := by
  by_contra! bad
  let A := nb G R z
  let T := R \ A
  have small : T.card ≤ 7 := by
    unfold T A;rw [card_sdiff_of_subset (included G)];omega
  obtain ⟨x,xr,zx,_⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h zr z
  obtain ⟨a,ar,xa,az⟩ := anotherNeighbor G (by decide : 3 ≤ 6) h xr z
  obtain ⟨b,hb,zb⟩ := (h a ar).2 z zr az.symm
  obtain ⟨br,ab⟩ := (nbMem G).mp hb
  have bt : b ∈ T := mem_sdiff.mpr ⟨br,fun i => zb ((nbMem G).mp i).2⟩
  have bz : b ≠ z := fun e => thin x xr z zr a ar zx.symm xa (e ▸ ab.symm)
  have touch : (nb G R a ∩ A).Nonempty :=
    ⟨x,mem_inter.mpr ⟨(nbMem G).mpr ⟨xr,xa.symm⟩,(nbMem G).mpr ⟨xr,zx⟩⟩⟩
  have sub : ∀ w ∈ A, nb G R w ⊆ T.erase b := by
    intro w i p j
    obtain ⟨wr,zw⟩ := (nbMem G).mp i
    have pt : p ∈ T := mem_sdiff.mpr ⟨included G j,fun m =>
      disjoint_left.mp (apart G thin zr wr zw) m j⟩
    refine mem_erase.mpr ⟨?_,pt⟩
    intro pb
    subst b
    have plenty : 2 < ((nb G R w).erase z).card := by
      rw [card_erase_of_mem ((nbMem G).mpr ⟨zr,zw.symm⟩)]
      have := (h w wr).1
      omega
    obtain ⟨q,qi,qb⟩ := exists_mem_ne (show 1 < ((nb G R w).erase z).card by omega) p
    obtain ⟨qz,qw⟩ := mem_erase.mp qi
    obtain ⟨qr,wq⟩ := (nbMem G).mp qw
    have qt : q ∈ T := mem_sdiff.mpr ⟨qr,fun m =>
      thin w wr z zr q qr zw.symm wq ((nbMem G).mp m).2⟩
    obtain ⟨v,hv,zv⟩ := (h q qr).2 z zr qz.symm
    have vt : v ∈ T := mem_sdiff.mpr ⟨included G hv,fun m => zv ((nbMem G).mp m).2⟩
    have wb := ((nbMem G).mp j).2
    have vp := (star G h thin zr small ar touch ab pt qt vt ((nbMem G).mp hv).2).resolve_left qb
    exact thin w wr q qr p (included G j) wq wb (vp ▸ ((nbMem G).mp hv).2)
  obtain ⟨C,ca,n⟩ := exists_subset_card_eq (show 6 ≤ A.card by unfold A;omega)
  have c := Link.spread G h (ca.trans (included G)) n (fun _ i => sub _ (ca i))
    (mem_erase.mpr ⟨bz.symm,mem_sdiff.mpr ⟨zr,fun i => ((nbMem G).mp i).2.ne rfl⟩⟩)
    (fun _ i => ((nbMem G).mp (ca i)).2.symm)
  rw [card_erase_of_mem bt] at c
  omega

#print axioms eight
end E628.Sync
