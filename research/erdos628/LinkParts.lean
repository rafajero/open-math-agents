import LinkTouch
/- Erdős 628 P59. Rafael Jerônimo (@rafajero) with Codex. Auxiliary. -/
namespace E628.Link
open Finset E628.Block E628.Partners E628.Escape E628.ShortSide E628.PinnedEdge
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {R T A B H : Finset V} {u v z x y : V}

omit [DecidableEq V] in
theorem absent (h : Rich G R 6) (ar : A ⊆ R) (big : 1 < A.card)
    (sub : ∀ x ∈ A, nb G R x ⊆ B) (xa : x ∈ A) : ∃ t ∈ B, ¬ G.Adj x t := by
  obtain ⟨y,ya,ne⟩ := exists_mem_ne big x
  obtain ⟨t,ht,nt⟩ := (h y (ar ya)).2 x (ar xa) ne.symm
  exact ⟨t,sub y ya ht,nt⟩

theorem spread (h : Rich G R 6) (ar : A ⊆ R) (size : A.card = 6)
    (sub : ∀ x ∈ A, nb G R x ⊆ B) (zb : z ∈ B) (all : ∀ x ∈ A, G.Adj x z) :
    7 ≤ B.card := by
  by_contra! sm
  choose! g gm gn using fun x hx => absent G h ar (by omega : 1 < A.card) sub (x:=x) hx
  have go (x) (hx : x ∈ A) : nb G R x ⊆ B.erase (g x) := by
    intro t ht
    exact mem_erase.mpr ⟨fun e => gn x hx (e ▸ ((nbMem G).mp ht).2),sub x hx ht⟩
  have count : A.card ≤ (B.erase z).card := by
    apply card_le_card_of_injOn g
    · exact fun x hx => mem_erase.mpr ⟨fun e => gn x hx (e.symm ▸ all x hx),gm x hx⟩
    intro x hx y hy e
    exact ShortSide.unique G h (ar hx) (ar hy) (go x hx)
      (by rw [e];exact go y hy) (by rw [card_erase_of_mem (gm x hx)];omega)
  rw [card_erase_of_mem zb] at count
  omega

/-- A degree-six vertex and the pressure condition force balanced bipartiteness. -/
theorem parts (h : Rich G R 6) (thin : Thin G R) (pr : Pressure G R)
    (size : R.card = 14) (zr : z ∈ R) (deg : (nb G R z).card = 6) :
    ∃ M Q : Finset V, M ∪ Q = R ∧ M.card = 7 ∧ Q.card = 7 ∧
      (∀ u ∈ M, nb G R u ⊆ Q) ∧ (∀ u ∈ Q, nb G R u ⊆ M) := by
  classical
  let A := nb G R z
  have ar : A ⊆ R := included G
  have sizeA : A.card = 6 := deg
  let M := R.filter fun u => (nb G R u ∩ A).Nonempty
  let Q := R \ M
  have mr : M ⊆ R := filter_subset _ _
  have small : (R \ A).card = 8 := by rw [card_sdiff_of_subset ar,sizeA,size]
  have ma : ∀ x ∈ A, nb G R x ⊆ M := by
    intro x xa u hu
    exact mem_filter.mpr ⟨included G hu,⟨x,mem_inter.mpr
      ⟨(nbMem G).mpr ⟨ar xa,((nbMem G).mp hu).2.symm⟩,xa⟩⟩⟩
  have zm : z ∈ M := mem_filter.mpr ⟨zr,by
    change (A ∩ A).Nonempty
    rw [inter_self];exact card_pos.mp (by omega)⟩
  have ms := spread G h ar sizeA ma zm (fun _ i => ((nbMem G).mp i).2.symm)
  have mq : ∀ u ∈ M, nb G R u ⊆ Q := by
    intro u um v hv
    exact mem_sdiff.mpr ⟨included G hv,fun vm =>
      stable G h thin pr zr deg small (mr um) (mem_filter.mp um).2 (mr vm)
        (mem_filter.mp vm).2 ((nbMem G).mp hv).2⟩
  have aq : A ⊆ Q := mq z zm
  have qs : 7 ≤ Q.card := by
    by_contra! bad
    have eq := eq_of_subset_of_card_le aq (by omega)
    obtain ⟨u,um,n⟩ := exists_mem_ne (by omega : 1 < M.card) z
    exact n (anti G h (mr um) zr (show nb G R u ⊆ A by rw [eq];exact mq u um))
  have sum : Q.card + M.card = R.card := card_sdiff_add_card_eq_card mr
  have rem : (Q \ A).card ≤ 1 := by rw [card_sdiff_of_subset aq];omega
  refine ⟨M,Q,union_sdiff_of_subset mr,by omega,by omega,mq,?_⟩
  intro u uq v hv
  by_contra vm
  have vq : v ∈ Q := mem_sdiff.mpr ⟨included G hv,vm⟩
  have ua : u ∉ A := fun i => vm (ma u i hv)
  have va : v ∉ A := fun i => (mem_sdiff.mp uq).2 (ma v i ((nbMem G).mpr
    ⟨(mem_sdiff.mp uq).1,((nbMem G).mp hv).2.symm⟩))
  exact ((nbMem G).mp hv).2.ne (card_le_one.mp rem u (mem_sdiff.mpr ⟨uq,ua⟩)
    v (mem_sdiff.mpr ⟨vq,va⟩))

#print axioms absent
#print axioms spread
#print axioms parts
end E628.Link
