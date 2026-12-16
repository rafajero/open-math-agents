import ExitReverse
/- Erdős 628 P58. Colour pairs on the graph of exterior contacts.
   Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.ExitGraph
open Finset E628.Block E628.Partners E628.EdgeHull
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K R Y : Finset V} {f : V → Fin 5} {i j : Fin 5}

noncomputable def boundary (R Y : Finset V) : Finset V := by
  classical
  exact Y.filter fun y => ∃ x ∈ R, G.Adj x y

omit [Fintype V] [DecidableEq V] in
theorem contact {y : V} : y ∈ boundary G R Y ↔ y ∈ Y ∧ ∃ x ∈ R, G.Adj x y := by
  classical
  exact mem_filter

noncomputable def arcs (D : Finset V) : Finset (V × V) := by
  classical
  exact (D ×ˢ D).filter (fun t => G.Adj t.1 t.2)

noncomputable def pairs (R Y : Finset V) (f : V → Fin 5) : Finset (Fin 5 × Fin 5) :=
  (arcs G (boundary G R Y)).image (fun t => (f t.1,f t.2))

omit [Fintype V] [DecidableEq V] in
theorem pair : (i,j) ∈ pairs G R Y f ↔
    ∃ x ∈ boundary G R Y, ∃ y ∈ boundary G R Y, G.Adj x y ∧ f x = i ∧ f y = j := by
  classical
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,m,e⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨c,d⟩ := mem_product.mp a
    exact ⟨x,c,y,d,b,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
  · rintro ⟨x,c,y,d,b,rfl,rfl⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨c,d⟩,b⟩,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem flip (h : (i,j) ∈ pairs G R Y f) : (j,i) ∈ pairs G R Y f := by
  obtain ⟨x,c,y,d,b,rfl,rfl⟩ := (pair G).mp h
  exact (pair G).mpr ⟨y,d,x,c,b.symm,rfl,rfl⟩

theorem hit (rank : rk G W = 8) (two : K.card = 2)
    (hf : TihanySeparator.Proper G (far G W K) f)
    (P : Finset (Fin 5)) (enough : rk G (common G W K) ≤ P.card) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ (i,j) ∈ pairs G (common G W K) (far G W K) f := by
  let R := common G W K
  let Y := far G W K
  obtain ⟨h,hh,hp,_⟩ := TihanySeparator.paint G (S:=R) (by decide : 0 < 5) P enough
  obtain ⟨a,s,b,t,e⟩ := ExitConflict.edge G rank two hh hf
  obtain ⟨ay,x,xr,xa,eq⟩ := (ExitConflict.mem G).mp s
  obtain ⟨by',y,yr,yb,eq'⟩ := (ExitConflict.mem G).mp t
  exact ⟨f a,hp (mem_image.mpr ⟨x,xr,eq⟩),f b,hp (mem_image.mpr ⟨y,yr,eq'⟩),
    hf _ ay _ by' e,(pair G).mpr ⟨a,(contact G).mpr ⟨ay,x,xr,xa⟩,
      b,(contact G).mpr ⟨by',y,yr,yb⟩,e,rfl,rfl⟩⟩

theorem complete (rank : rk G W = 8) (two : K.card = 2)
    (hf : TihanySeparator.Proper G (far G W K) f)
    (low : rk G (common G W K) ≤ 2) (ne : i ≠ j) :
    (i,j) ∈ pairs G (common G W K) (far G W K) f := by
  obtain ⟨a,ha,b,hb,n,h⟩ := hit G rank two hf {i,j} (by rw [card_pair ne]; exact low)
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (n rfl).elim
  · exact h
  · exact flip G h
  · exact (n rfl).elim

theorem triples (rank : rk G W = 8) (two : K.card = 2)
    (hf : TihanySeparator.Proper G (far G W K) f)
    (low : rk G (common G W K) ≤ 3)
    (a b c : Fin 5) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let S := pairs G (common G W K) (far G W K) f
    (a,b) ∈ S ∨ (a,c) ∈ S ∨ (b,c) ∈ S := by
  obtain ⟨i,hi,j,hj,n,h⟩ := hit G rank two hf {a,b,c}
    (by rw [card_insert_of_notMem (by simp [ab,ac]),card_pair bc];exact low)
  simp only [mem_insert,mem_singleton] at hi hj
  have h' := flip G h
  dsimp only
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first
    | exact (n rfl).elim
    | exact .inl h
    | exact .inl h'
    | exact .inr (.inl h)
    | exact .inr (.inl h')
    | exact .inr (.inr h)
    | exact .inr (.inr h')
#print axioms contact
#print axioms pair
#print axioms flip
#print axioms hit
#print axioms complete
#print axioms triples
end E628.ExitGraph
