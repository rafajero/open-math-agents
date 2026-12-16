import TurnFlags
/- Erdős 628, P63. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Turn
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync E628.Trio
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

omit [Fintype V] in
theorem crossPairs (Q R : Finset V) (three : Q.card = 3) :
    ((Q ∩ R) ×ˢ (Q \ R)).card ≤ 2 := by
  rw [card_product]
  have n := card_sdiff_add_card_inter Q R
  have d : (Q ∩ R).card = 0 ∨ (Q ∩ R).card = 1 ∨ (Q ∩ R).card = 2 ∨
      (Q ∩ R).card = 3 := by omega
  rcases d with v|v|v|v <;> rw [v] <;> omega

theorem atMostTwo (sys : System G W 5 3 P B₀) (two : K.card = 2)
    (ur : u ∈ common G W K) (all : ∀ T ∈ M, Hit G W K u T)
    (hit : Q ∈ (flags M B₀ u).image (project K)) :
    ((flags M B₀ u).filter fun l => project K l = Q).card ≤ 2 := by
  classical
  obtain ⟨o,i,q⟩ := mem_image.mp hit
  have sz := (frame G sys two ur all i).1.2.2
  rw [q] at sz
  let R := common G W K
  let F := (flags M B₀ u).filter fun l => project K l = Q
  have one : ∀ l ∈ F, ∃ p ∈ (Q ∩ R) ×ˢ (Q \ R),
      ∃ a, common G W Q ∩ K = {a} ∧ l.1 = {p.1,p.2,a} ∧
        Q = {l.2,p.1,p.2} ∧ l.2 ∉ l.1 := by
    intro l m
    obtain ⟨j,e⟩ := mem_filter.mp m
    have h := (frame G sys two ur all j).2.2
    rw [e] at h
    obtain ⟨x,xq,y,yq,a,_,v⟩ := h
    exact ⟨(x,y),mem_product.mpr ⟨xq,yq⟩,a,v⟩
  have : Nonempty V := ⟨o.2⟩
  choose! p mp h using one
  apply le_trans _ (crossPairs Q R sz)
  apply card_le_card_of_injOn p
  · exact mp
  intro l m t j eq
  obtain ⟨a,c,r,d,n⟩ := h l m
  obtain ⟨b,w,v,g,_⟩ := h t j
  have ab : a = b := singleton_inj.mp (c.symm.trans w)
  have e : l.1 = t.1 := by rw [r,v,eq,ab]
  have k : l.2 ∈ Q := by rw [d];simp
  rw [g,← eq] at k
  have b' : l.2 = t.2 := (mem_insert.mp k).resolve_right (fun i => n
    (by rw [r];simp only [mem_insert,mem_singleton] at i ⊢;tauto))
  exact Sigma.ext e (heq_of_eq b')

theorem rotations (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) (sys : System G W 5 3 P B₀) :
    ∃ F : Finset (Finset V), 433 ≤ F.card ∧
      ∀ Q ∈ F, Target G W 3 Q ∧ Q ⊆ (W \ K).erase u ∧ ∃ a ∈ K, common G W Q ∩ K = {a} := by
  classical
  obtain ⟨M,m,b,N,sub,l,o⟩ := collect G rank ns cap kw ck two ur
  have z := flagCount G sys m b sub l o
  let F := (flags M B₀ u).image (project K)
  have d := sum_le_sum (s:=F) fun _ i => atMostTwo G sys two ur m i
  rw [sum_const,smul_eq_mul] at d
  rw [card_eq_sum_card_image (project K)] at z
  have h := z.trans d
  refine ⟨F,by omega,?_⟩
  intro Q i
  obtain ⟨q,j,rfl⟩ := mem_image.mp i
  obtain ⟨t,s,_,_,_,_,a,k,e,_⟩ := frame G sys two ur m j
  exact ⟨t,s,a,k,e⟩

#print axioms crossPairs
#print axioms atMostTwo
#print axioms rotations
end E628.Turn
