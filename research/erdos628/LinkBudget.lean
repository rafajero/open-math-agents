import LinkColors
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

theorem budget (h : Rich G R 6) (ar : A ⊆ R) (br : B ⊆ R)
    (sa : A.card = 7) (sb : B.card = 7)
    (ab : ∀ a ∈ A, nb G R a ⊆ B) (ba : ∀ b ∈ B, nb G R b ⊆ A)
    (za : z ∈ A) (zb : z ∉ B)
    {f : V → Fin 5} (hf : TihanySeparator.Proper G (R.erase z) f)
    (all : ∀ i, ∃ x ∈ R, G.Adj z x ∧ f x = i) :
    ((high G R (nb G R z)).image f).card ≤ 2 := by
  let D := (high G R (nb G R z)).image f
  let X := fun i => (A.erase z).filter fun a => f a = i
  let Y := fun i => B.filter fun b => f b = i
  have pos (i) : (Y i).Nonempty := by
    obtain ⟨x,xr,zx,fx⟩ := all i
    exact ⟨x,mem_filter.mpr ⟨ab z za ((nbMem G).mpr ⟨xr,zx⟩),fx⟩⟩
  have tot : ∑ i, (Y i).card = 7 := by
    simp only [Y,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,sb]
  have tot' : ∑ i, (X i).card = 6 := by
    simp only [X,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,card_erase_of_mem za,sa]
  have per (i : Fin 5) : (X i).card + (Y i).card + (if i ∈ D then 1 else 0) ≤ 3 := by
    by_cases hi : i ∈ D
    · rw [if_pos hi]
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨tz,d⟩ := mem_filter.mp ht
      obtain ⟨l,r⟩ := tightClass G h ar br sa sb ba zb hf all (ab z za)
        (ab z za tz) ((nbMem G).mp tz).2 d
      exact Nat.add_le_add (Nat.add_le_add l r) le_rfl
    rw [if_neg hi,add_zero]
    have small : (Y i).card ≤ 3 := by
      have b : ∑ j ∈ univ.erase i, 1 ≤ ∑ j ∈ univ.erase i, (Y j).card :=
        sum_le_sum fun j _ => card_pos.mpr (pos j)
      rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin] at b
      have e := sum_erase_add univ (fun j => (Y j).card) (mem_univ i)
      omega
    apply freeClass G h ar br sa sb ab ba ((filter_subset _ _).trans (erase_subset _ _))
      (filter_subset _ _) (pos i) small
    intro a ia b ib edge
    obtain ⟨ha,ea⟩ := mem_filter.mp ia
    obtain ⟨hb,eb⟩ := mem_filter.mp ib
    exact hf a (mem_erase.mpr ⟨(mem_erase.mp ha).1,ar (mem_erase.mp ha).2⟩)
      b (mem_erase.mpr ⟨fun e => zb (e ▸ hb),br hb⟩) edge (ea.trans eb.symm)
  have b := sum_le_sum (s:=univ) (fun i _ => per i)
  rw [sum_add_distrib,sum_add_distrib,tot,tot',← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,Fintype.card_fin] at b
  change D.card ≤ 2
  omega

theorem impossible (h : Rich G R 6) (thin : Thin G R) (p : Paint G R) (pr : Pressure G R)
    (size : R.card = 14) : False := by
  obtain ⟨v,vr⟩ := card_pos.mp (show 0 < R.card by omega)
  have pick : ∃ z ∈ R, ∃ f : V → Fin 5, TihanySeparator.Proper G (R.erase z) f ∧
      (∀ i, ∃ x ∈ R, G.Adj z x ∧ f x = i) ∧ 3 ≤ ((high G R (nb G R z)).image f).card := by
    by_cases lo : ∃ z ∈ R, (nb G R z).card = 5
    · obtain ⟨z,zr,d⟩ := lo
      obtain ⟨f,hf,pal⟩ := p z zr
      have full : (nb G R z).image f = univ := eq_univ_of_forall (by
        intro i
        obtain ⟨x,xr,zx,fx⟩ := pal i
        exact mem_image.mpr ⟨x,(nbMem G).mpr ⟨xr,zx⟩,fx⟩)
      have inj := card_image_iff.mp (show ((nb G R z).image f).card = (nb G R z).card by
        rw [full,d,card_univ,Fintype.card_fin])
      refine ⟨z,zr,f,hf,pal,?_⟩
      rw [card_image_of_injOn (inj.mono (show ↑(high G R (nb G R z)) ⊆
        (↑(nb G R z) : Set V) from fun _ i => (mem_filter.mp i).1))]
      exact pr z zr d
    obtain ⟨f,hf,pal⟩ := p v vr
    refine ⟨v,vr,f,hf,pal,?_⟩
    have full : (high G R (nb G R v)).image f = univ := eq_univ_of_forall (by
      intro i
      obtain ⟨x,xr,vx,fx⟩ := pal i
      have d := (h x xr).1
      have n : (nb G R x).card ≠ 5 := fun e => lo ⟨x,xr,e⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨(nbMem G).mpr ⟨xr,vx⟩,by omega⟩,fx⟩)
    rw [full,card_univ,Fintype.card_fin];decide
  obtain ⟨z,zr,f,hf,pal,m⟩ := pick
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((high G R (nb G R z)).image f).card by omega)
  obtain ⟨u,i,_⟩ := mem_image.mp ht
  obtain ⟨uz,l⟩ := mem_filter.mp i
  have ur := included G uz
  obtain ⟨M,Q,eq,ms,qs,mq,qm⟩ := parts G h thin pr size ur (le_antisymm
    (ceiling G h thin p ur size.le) l)
  have mr : M ⊆ R := eq ▸ subset_union_left
  have qr : Q ⊆ R := eq ▸ subset_union_right
  have dis : Disjoint M Q := by
    apply disjoint_left.mpr
    intro a i j
    have a0 := card_pos.mpr (show (M ∩ Q).Nonempty from ⟨a,mem_inter.mpr ⟨i,j⟩⟩)
    have b := card_union_add_card_inter M Q
    rw [eq] at b;omega
  rcases mem_union.mp (show z ∈ M ∪ Q by rw [eq];exact zr) with zm|zq
  · exact absurd (budget G h mr qr ms qs mq qm zm (disjoint_left.mp dis zm) hf pal)
      (by omega)
  exact absurd (budget G h qr mr qs ms qm mq zq (disjoint_left.mp dis.symm zq) hf pal)
    (by omega)

#print axioms budget
#print axioms impossible
end E628.Link
