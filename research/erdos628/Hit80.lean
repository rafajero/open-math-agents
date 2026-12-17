import Cost80
namespace E628.Cuts80
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {Y P C D : Finset V} {a b c d : V} {k : ℕ}

theorem both (r : rk G Y = k+2) {f : V → Fin k}
    (p : TihanySeparator.Proper G (Y \ {a,b}) f) (i : Fin k) :
    ∃ z ∈ Y \ {a,b}, G.Adj a z ∧ G.Adj b z ∧ f z = i := by
  let Z := Y \ {a,b}
  let g := fun v => (f v).val
  have col : Proper G Z g := fun v m w n j eq => p _ m _ n j (Fin.ext eq)
  have size : (Z.image g).card ≤ k := by
    have h : Z.image g ⊆ range k := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (f x).isLt
    simpa using card_le_card h
  have full : i.val ∈ Z.image g := by
    have sub : Y ⊆ Z ∪ {a,b} := by
      intro v hv
      simp only [Z,mem_union,mem_sdiff]
      tauto
    have lim := (rmono G sub).trans (runion G _ _)
    have small := OMA.R_Erdos628_erdos_628_R2_H2_R1.rankSmall G (rk G)
      (OMA.R_Erdos628_erdos_628_R2.color_minimum G) ({a,b} : Finset V)
    have two : ({a,b} : Finset V).card ≤ 2 := by
      simpa using card_insert_le a ({b} : Finset V)
    have bound : rk G Z ≤ (Z.image g).card :=
      (OMA.R_Erdos628_erdos_628_R2.color_minimum G Z).2 ⟨g,col,rfl⟩
    have co : Z.image g ⊆ range k := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (f x).isLt
    rw [eq_of_subset_of_card_le co (by rw [card_range]; omega)]
    exact mem_range.mpr i.isLt
  have one : Proper G {b} (fun _ => 0) := by
    intro v hv w hw j
    exact (j.ne ((mem_singleton.mp hv).trans (mem_singleton.mp hw).symm)).elim
  obtain ⟨z,hz,e,eq⟩ := forcedColors G (a:=k+1) (b:=2) (x:=a)
    (by omega) col (Nat.lt_succ_of_le size) one (by simp) full
  obtain ⟨m,h⟩ := (sigMem G).mp hz
  obtain ⟨u,hu,adj,_⟩ := h _ (mem_image_of_mem _ (mem_singleton_self b))
  rw [mem_singleton] at hu
  subst u
  exact ⟨z,mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun t => (mem_insert.mp t).elim
    (fun s => e.ne s.symm) (mem_sdiff.mp m).2⟩,e,adj.symm,Fin.ext eq⟩

theorem noTriangle (hi : rk G Y ≤ 2) (ab : G.Adj a b)
    (am : a ∈ Y) (bm : b ∈ Y) {z : V} (zm : z ∈ Y) (az : G.Adj a z) (bz : G.Adj b z) :
    False := by
  obtain ⟨f,p,_,_⟩ := bit G hi ab
  have := p _ am _ bm ab
  have := p _ am _ zm az
  have := p _ bm _ zm bz
  omega

theorem twin (hi : 4 ≤ rk G Y)
    (ac : ¬ G.Adj a c) (bd : ¬ G.Adj b d)
    {f : V → Fin 2} (p : TihanySeparator.Proper G (Y \ {a,b}) f) :
    ∀ i : Fin 2, ∃ z ∈ (Y \ {a,b}) \ {c,d}, G.Adj a z ∧ G.Adj b z ∧ f z = i := by
  intro i
  obtain ⟨_,_,_,r⟩ := oneSide G hi (a:=a) (b:=b) (TihanySeparator.lower G p)
  obtain ⟨v,m,s,t,u⟩ := both G r p i
  exact ⟨v,mem_sdiff.mpr ⟨m,fun n => (mem_insert.mp n).elim (fun h => ac (h ▸ s))
    (fun h => bd ((mem_singleton.mp h) ▸ t))⟩,s,t,u⟩

#print axioms both
#print axioms noTriangle
#print axioms twin
end E628.Cuts80
