import ExitPool
/- Erdős 628 P58. First exits meeting the paired 2+4 decomposition.
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ExitFour
open Finset E628.Block E628.Partners E628.EdgeHull E628.PairedFour
open E628.FirstExit E628.ExitCompare
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {J W K R : Finset V} {f g : V → Fin 5} {u v x y : V} {i : Fin 5}
variable {p : Equiv.Perm (Fin 5)}

omit [Fintype V] in
theorem blockOf (ur : u ∈ R) (xy : x ∈ J \ R) (c : f x = f v) :
    x ∈ block J u v f :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (mem_sdiff.mp xy).2 (e.symm ▸ ur),
    (mem_sdiff.mp xy).1⟩,c⟩

omit [Fintype V] in
theorem residual (xy : x ∈ J \ R) (yy : y ∈ J \ R) (a : x ∈ block J u v f)
    (adj : G.Adj x y) (st : Stable G (both J u v f g ∩ (J \ R))) :
    y ∈ left J u v f g :=
  mem_sdiff.mpr ⟨(mem_sdiff.mp yy).1,fun b =>
    st _ (mem_inter.mpr ⟨mem_union_left _ a,xy⟩) _ (mem_inter.mpr ⟨b,yy⟩) adj⟩

theorem direct (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (fit : p (g u) = f v) (small : palette G R u v f g p ⊆ {f v,i})
    (a : Uses G J R u v f g p x y) :
    (x ∈ block J u v f ∧ g x ≠ g u ∧ f y = i) ∨
    (y ∈ block J u v f ∧ g y ≠ g u ∧ f x = i) := by
  have h := support G ur vr hf hg a
  have s := h.2.2.1.trans small
  have b := s (mem_insert_self _ _)
  have c := s (mem_insert_of_mem (mem_singleton_self _))
  simp only [mem_insert,mem_singleton] at b c
  rcases b with b|b
  · refine .inl ⟨blockOf ur (FirstExit.outside G a.1) b,fun ne =>
      h.2.2.2.1 (p.symm_apply_eq.mpr (b.trans (by rw [ne,fit]))),?_⟩
    exact c.resolve_left (fun eq => h.1 (b.trans eq.symm))
  · have e := c.resolve_right (fun eq => h.1 (b.trans eq.symm))
    exact .inr ⟨blockOf ur (FirstExit.outside G a.2.1) e,fun ne =>
      h.2.2.2.2 (p.symm_apply_eq.mpr (e.trans (by rw [ne,fit]))),b⟩

theorem bridge (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    (fit : p (g u) = f v) (small : palette G R u v f g p ⊆ {f v,i})
    (a : Uses G J R u v f g p x y)
    (st : Stable G (both J u v f g ∩ (J \ R))) :
    (x ∈ block J u v f ∧ g x ≠ g u ∧ y ∈ left J u v f g ∧ f y = i) ∨
    (y ∈ block J u v f ∧ g y ≠ g u ∧ x ∈ left J u v f g ∧ f x = i) := by
  have h := FirstExit.outside G a.1
  have l := FirstExit.outside G a.2.1
  rcases direct G ur vr hf hg fit small a with ⟨b,c,d⟩|⟨b,c,d⟩
  · exact .inl ⟨b,c,residual G h l b a.2.2 st,d⟩
  · exact .inr ⟨b,c,residual G l h b a.2.2.symm st,d⟩

theorem noReuse (ur : u ∈ R) (vr : v ∈ R)
    (hf : TihanySeparator.Proper G (J.erase u) f)
    (hg : TihanySeparator.Proper G (J.erase v) g)
    {q : Equiv.Perm (Fin 5)} {j : Fin 5}
    (fit : p (g u) = f v) (small : palette G R u v f g p ⊆ {f v,i})
    (fit' : q (f v) = g u) (small' : palette G R v u g f q ⊆ {g u,j})
    (a : Uses G J R u v f g p x y)
    (st : Stable G (both J u v f g ∩ (J \ R))) :
    ¬ Uses G J R v u g f q x y := by
  intro b
  have t := bridge G ur vr hf hg fit small a st
  have r := direct G vr ur hg hf fit' small' b
  rcases t with ⟨_,c,d,_⟩|⟨_,c,d,_⟩ <;> rcases r with ⟨e,_,_⟩|⟨e,_,_⟩
  · exact c (mem_filter.mp e).2
  · exact (mem_sdiff.mp d).2 (mem_union_right _ e)
  · exact (mem_sdiff.mp d).2 (mem_union_right _ e)
  · exact c (mem_filter.mp e).2

theorem allFour (rank : rk G W = 8) (two : K.card = 2)
    (ur : u ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (low : rk G (common G W K) ≤ 2)
    (st : Stable G (both (W \ K) u v f g ∩ far G W K)) (n : f v ≠ i) :
    ∃ a ∈ block (W \ K) u v f ∩ far G W K,
    ∃ b ∈ left (W \ K) u v f g ∩ far G W K, G.Adj a b ∧ f b = i := by
  have sub : far G W K ⊆ (W \ K).erase u :=
    fun _ h => mem_erase.mpr ⟨fun e => (mem_sdiff.mp h).2 (e.symm ▸ ur),(mem_sdiff.mp h).1⟩
  have h := ExitGraph.complete G rank two (TihanySeparator.restrict G hf sub) low n
  obtain ⟨a,m,b,l,e,c,d⟩ := (ExitGraph.pair G).mp h
  have r := ((ExitGraph.contact G).mp m).1
  have s := ((ExitGraph.contact G).mp l).1
  have t := blockOf ur r c
  exact ⟨a,mem_inter.mpr ⟨t,r⟩,b,mem_inter.mpr ⟨residual G r s t e st,s⟩,e,d⟩
#print axioms blockOf
#print axioms residual
#print axioms direct
#print axioms bridge
#print axioms noReuse
#print axioms allFour
end E628.ExitFour
