import Saturated

/- Erdős 628 P46. Rafael Jerônimo (@rafajero) with Codex.
   Kempe chains for a set forced to see every colour. Uses the optimality
   argument of Saturated.rigid and CoreClass.localPalette (P43). -/
namespace E628.Kempe
open Finset E628.Block E628.Partners E628.Second E628.CoreClass
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {D P W S H T : Finset V} {f : V → ℕ} {i j k : ℕ} {v : V}

/-- A step in the subgraph induced by the two colour classes in D. -/
def Step (D : Finset V) (f : V → ℕ) (i j : ℕ) (x y : V) : Prop :=
  x ∈ D ∧ y ∈ D ∧ (f x = i ∨ f x = j) ∧ (f y = i ∨ f y = j) ∧ G.Adj x y

omit [Fintype V] [DecidableEq V] in
/-- Swapping two labels on any union of their components preserves a
proper colouring, using only labels that already occurred on D. -/
theorem switch (hf : Proper G D f) (hi : i ∈ D.image f) (hj : j ∈ D.image f)
    (R : V → Prop) [DecidablePred R]
    (col : ∀ x, R x → f x = i ∨ f x = j)
    (closed : ∀ x y, R x → Step G D f i j x y → R y) :
    let g := fun x => if R x then Equiv.swap i j (f x) else f x
    Proper G D g ∧ D.image g ⊆ D.image f := by
  intro g
  have cross {x y : V} (xd : x ∈ D) (yd : y ∈ D) (e : G.Adj x y)
      (rx : R x) (ny : ¬ R y) : g x ≠ g y := by
    have out : ¬ (f y = i ∨ f y = j) :=
      fun c => ny (closed x y rx ⟨xd,yd,col _ rx,c,e⟩)
    simp only [g,if_pos rx,if_neg ny]
    intro eq
    apply out
    rcases col _ rx with h|h
    · rw [h,Equiv.swap_apply_left] at eq
      exact Or.inr eq.symm
    · rw [h,Equiv.swap_apply_right] at eq
      exact Or.inl eq.symm
  constructor
  · intro x xd y yd e
    by_cases rx : R x <;> by_cases ry : R y
    · simpa only [g,if_pos rx,if_pos ry] using
        (Equiv.swap i j).injective.ne (hf _ xd _ yd e)
    · exact cross xd yd e rx ry
    · exact (cross yd xd e.symm ry rx).symm
    · simpa only [g,if_neg rx,if_neg ry] using hf _ xd _ yd e
  · intro c hc
    obtain ⟨x,xd,rfl⟩ := mem_image.mp hc
    by_cases rx : R x
    · simp only [g,if_pos rx]
      rcases col _ rx with h|h
      · rw [h,Equiv.swap_apply_left]; exact hj
      · rw [h,Equiv.swap_apply_right]; exact hi
    simpa only [g,if_neg rx] using mem_image_of_mem f xd

omit [DecidableEq V] in
/-- Some i-vertex of P and some j-vertex of P are connected in their
two-colour subgraph. The endpoints can depend on the pair of colours. -/
theorem chain (pd : P ⊆ D) (rkD : rk G D = k)
    (forced : ∀ g : V → ℕ, Proper G D g → (D.image g).card ≤ k → D.image g ⊆ P.image g)
    (hf : Proper G D f) (sz : (D.image f).card ≤ k)
    (hi : i ∈ D.image f) (hj : j ∈ D.image f) (ne : i ≠ j) :
    ∃ u ∈ P, ∃ w ∈ P, f u = i ∧ f w = j ∧ Relation.ReflTransGen (Step G D f i j) u w := by
  classical
  let R := fun x => x ∈ D ∧ (f x = i ∨ f x = j) ∧
    ∃ u ∈ P, f u = i ∧ Relation.ReflTransGen (Step G D f i j) u x
  have closed : ∀ x y, R x → Step G D f i j x y → R y := by
    rintro x y ⟨_,_,u,up,ui,path⟩ ⟨xd,yd,xc,yc,e⟩
    exact ⟨yd,yc,u,up,ui,path.tail ⟨xd,yd,xc,yc,e⟩⟩
  let g := fun x => if R x then Equiv.swap i j (f x) else f x
  obtain ⟨hg,sub⟩ := switch G hf hi hj R (fun _ h => h.2.1) closed
  have low : rk G D ≤ (D.image g).card := TihanyCompression.lower G hg
  change D.image g ⊆ D.image f at sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have hit := forced g hg ((card_le_card sub).trans sz) (eq.symm ▸ hi : i ∈ D.image g)
  obtain ⟨w,wp,e⟩ := mem_image.mp hit
  by_cases rw' : R w
  · simp only [g,if_pos rw'] at e
    obtain ⟨_,c,u,up,ui,path⟩ := rw'
    refine ⟨u,up,w,wp,ui,?_,path⟩
    rcases c with wi|wj
    · rw [wi,Equiv.swap_apply_left] at e
      exact False.elim (ne e.symm)
    exact wj
  have wi : f w = i := by simpa only [g,if_neg rw'] using e
  exact False.elim (rw' ⟨pd wp,Or.inl wi,w,wp,wi,.refl⟩)

/-- Applied to an edge, both endpoints of the chain can be chosen
among its common neighbours in the second layer. -/
theorem pair (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    (ed : D = H \ T) (rkD : rk G D = 5) (hf : Proper G D f)
    (sz : (D.image f).card ≤ 5) (hi : i ∈ D.image f) (hj : j ∈ D.image f) (ne : i ≠ j) :
    let P := common G (layer G S H) T
    ∃ u ∈ P, ∃ w ∈ P, f u = i ∧ f w = j ∧ Relation.ReflTransGen (Step G D f i j) u w := by
  subst D
  intro P
  have pd : P ⊆ H \ T := by
    intro x hx
    obtain ⟨xl,nt⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
    exact mem_sdiff.mpr ⟨((Second.mem G).mp xl).1,nt⟩
  exact chain G pd rkD (fun g p s => localPalette G rank hs st he cl (a:=6)
    (by omega) p (by omega)) hf sz hi hj ne

#print axioms Step
#print axioms switch
#print axioms chain
#print axioms pair
end E628.Kempe
