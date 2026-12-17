import Equal80
namespace E628.Cuts80
open Finset E628.Block
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {P D C K : Finset V} {a b c d : V}

theorem interval (u : c ∈ P \ {a,b}) (v : d ∈ P \ {a,b})
    (w : a ∈ P \ {c,d}) (z : b ∈ P \ {c,d}) (e : G.Adj a b) (j : G.Adj c d)
    (sep : Disjoint ({a,b} : Finset V) {c,d}) (gap : ¬ G.Adj b d)
    {f g : V → Fin 5} (p : TihanySeparator.Proper G (P \ {a,b}) f)
    (q : TihanySeparator.Proper G (P \ {c,d}) g) (s : D ⊆ P) (hi : 7 ≤ rk G D) :
    let M := cut P {a,b} f c d ∪ cut P {c,d} g a b
    4 ≤ rk G (D ∩ M) ∧ rk G M ≤ 5 ∧ ∃ U ⊆ D ∩ M, Critical G U 4 := by
  intro M
  obtain ⟨o,l,r⟩ := combine G u v w z e j p q
  have h : 4 ≤ rk G (D ∩ M) := commonCost G (k:=5) e j sep gap r l s hi
  obtain ⟨U,t,x,_⟩ := E628.CoreIntersection.extract G (X:=D ∩ M) (I:=∅) (k:=4)
    (by rw [sdiff_empty]; exact h)
  exact ⟨h,TihanySeparator.lower G (TihanySeparator.restrict G p (o.trans sdiff_subset)),U,t,x⟩

theorem compulsory (h : joint G P {a,b} {c,d} C)
    (w : a ∈ P \ {c,d}) (z : b ∈ P \ {c,d}) (e : G.Adj a b)
    {y : V} (ym : y ∈ P \ {c,d}) (ay : G.Adj a y) (byy : G.Adj b y) : y ∈ C := by
  by_contra n
  have inc : ∀ x ∈ P \ {c,d}, x ∉ C → x ∈ (P \ C) \ {c,d} := by
    intro x hx i
    obtain ⟨m,l⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,i⟩,l⟩
  have out : ∀ x ∈ C, x ∉ ({a,b} : Finset V) :=
    fun _ m => (mem_sdiff.mp (mem_sdiff.mp (h.1 m)).1).2
  exact noTriangle G h.2.2 e (inc _ w (fun l => out _ l (by simp)))
    (inc _ z (fun l => out _ l (by simp))) (inc _ ym n) ay byy

theorem bridge
    (sub : K ⊆ P \ C) (r : 4 ≤ rk G K) (ac : ¬ G.Adj a c) (bd : ¬ G.Adj b d)
    {f : V → Fin 2} (p : TihanySeparator.Proper G (K \ {a,b}) f)
    {g : V → Fin 5} (q : TihanySeparator.Proper G (P \ {c,d}) g)
    (w : a ∈ P \ {c,d}) (z : b ∈ P \ {c,d}) :
    ∀ i : Fin 2, ∃ y ∈ K ∩ (cut P {c,d} g a b \ C), G.Adj a y ∧ G.Adj b y ∧ f y = i := by
  intro i
  obtain ⟨y,m,u,v,t⟩ := twin G r ac bd p i
  have l := (mem_sdiff.mp (mem_sdiff.mp m).1).1
  have n := mem_sdiff.mp (sub l)
  have j := mem_sdiff.mpr ⟨n.1,(mem_sdiff.mp m).2⟩
  exact ⟨y,mem_inter.mpr ⟨l,mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨j,(q _ w _ j u).symm,(q _ z _ j v).symm⟩,n.2⟩⟩,u,v,t⟩

#print axioms interval
#print axioms compulsory
#print axioms bridge
end E628.Cuts80
