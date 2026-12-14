import FreeExit
namespace BurrP1.Twin.Spine.Exit
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {c d : ℕ}

theorem one (A : V → V → Prop) [DecidableRel A] (u : Fin d → Fin c)
    (i : Fin c) (p : Fin c → V) (ok : Ready A p d 1)
    (free : ∃ w, A (p i) w ∧ w ∉ univ.image p) :
    Realized A u (fun _ : Fin 1 => i) := by
  obtain ⟨w,hw,n⟩ := free
  apply place A p u _ ok
  intro z
  exact card_pos.mpr ⟨w,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,n⟩⟩

/-- If a stocked path closes, a single outgoing edge across its cut suffices
    at every prescribed position. -/
theorem cycle (A : V → V → Prop) [DecidableRel A] (u : Fin d → Fin c)
    (i : Fin c) (p : Fin c → V) (ok : Ready A p d 1)
    (wrap : ∀ j l : Fin c, j.val+1=c → l.val=0 → A (p l) (p j))
    (cross : ∃ j w, A (p j) w ∧ w ∉ univ.image p) :
    Realized A u (fun _ : Fin 1 => i) := by
  obtain ⟨j,w,jw,wn⟩ := cross
  let a : Fin c := ⟨if j.val ≤ i.val then i.val-j.val else c+i.val-j.val,by
    have := i.isLt;have := j.isLt;split <;> omega⟩
  let q := p ∘ turn a
  have qi : q i = p j := by
    apply congrArg p
    apply Fin.ext
    simp only [turn]
    dsimp only [a]
    have := i.isLt
    have := j.isLt
    split_ifs <;> omega
  have sub : univ.image q ⊆ univ.image p := by
    intro v h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem p (mem_univ (turn a k))
  refine one A u i q ⟨ok.1.comp (turnInj a),?_,?_⟩ ⟨w,qi ▸ jw,fun h => wn (sub h)⟩
  · intro k l e
    rcases turnEdge a k l e with e|⟨r,t⟩
    · exact ok.2.1 _ _ e
    exact wrap _ _ r t
  intro k
  exact (ok.2.2 (turn a k)).trans (card_le_card (sdiff_subset_sdiff Subset.rfl sub))

/-- Exchange at the specified index. The displaced vertex becomes the outgoing leaf.
    The new vertex only needs as many outside predecessors as its own requests. -/
theorem swapAt (A : V → V → Prop) [DecidableRel A] (u : Fin d → Fin c)
    (i : Fin c) (p : Fin c → V) (ok : Ready A p d 1) (w : V)
    (fresh : w ∉ univ.image p) (exit : A w (p i))
    (left : ∀ j : Fin c, j.val+1=i.val → A w (p j))
    (right : ∀ j : Fin c, i.val+1=j.val → A (p j) w)
    (slots : (univ.filter fun z => u z=i).card ≤
      (inc A univ w \ insert w (univ.image p)).card) :
    Realized A u (fun _ : Fin 1 => i) := by
  let q := fun j => if j=i then w else p j
  let g : Fin 1 → V := fun _ => p i
  let B := insert w (univ.image p)
  have qi : q i=w := if_pos rfl
  have eq (j) (h : j ≠ i) : q j=p j := if_neg h
  have inj : Function.Injective q := by
    intro j k e
    by_cases a : j=i <;> by_cases b : k=i
    · exact a.trans b.symm
    · rw [a,qi,eq _ b] at e
      exact (fresh (mem_image.mpr ⟨k,mem_univ _,e.symm⟩)).elim
    · rw [b,qi,eq _ a] at e
      exact (fresh (mem_image.mpr ⟨j,mem_univ _,e⟩)).elim
    rw [eq _ a,eq _ b] at e
    exact ok.1 e
  have path (j k : Fin c) (e : j.val+1=k.val) : A (q k) (q j) := by
    by_cases a : k=i
    · subst k
      rw [qi,eq _ (Fin.ne_of_val_ne (by omega))]
      exact left _ e
    by_cases b : j=i
    · subst j
      rw [qi,eq _ a]
      exact right _ e
    rw [eq _ a,eq _ b]
    exact ok.2.1 _ _ e
  have qb (j) : q j ∈ B := by
    by_cases a : j=i
    · rw [a,qi]
      exact mem_insert_self _ _
    rw [eq _ a]
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  let L := fun z => inc A univ (q (u z)) \ B
  have full (z) (h : u z ≠ i) : d ≤ (L z).card := by
    unfold L
    rw [eq _ h]
    have sub : inc A univ (p (u z)) \ univ.image p ⊆ insert w (inc A univ (p (u z)) \ B) := by
      intro x a
      obtain ⟨b,n⟩ := mem_sdiff.mp a
      by_cases c : x=w
      · exact mem_insert.mpr (.inl c)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨b,fun h => n ((mem_insert.mp h).resolve_left c)⟩)
    have a := (card_le_card sub).trans (card_insert_le _ _)
    have := ok.2.2 (u z)
    omega
  have hall (J : Finset (Fin d)) : J.card ≤ (J.biUnion L).card := by
    by_cases h : ∃ z ∈ J, u z ≠ i
    · obtain ⟨z,hz,e⟩ := h
      have m : J.card ≤ d := by simpa using card_le_univ J
      exact (m.trans (full z e)).trans (card_le_card (fun _ a => mem_biUnion.mpr ⟨z,hz,a⟩))
    push Not at h
    by_cases n : J.Nonempty
    · obtain ⟨z,hz⟩ := n
      have b := card_le_card (show J ⊆ univ.filter (fun z => u z=i) from
        fun j hj => mem_filter.mpr ⟨mem_univ _,h j hj⟩)
      have t : J.card ≤ (L z).card := by simpa only [L,h z hz,qi] using b.trans slots
      exact t.trans (card_le_card (fun _ a => mem_biUnion.mpr ⟨z,hz,a⟩))
    simp [not_nonempty_iff_eq_empty.mp n]
  obtain ⟨l,li,le⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have sep (j : Fin c) (z : Fin 1) : q j ≠ g z := by
    by_cases a : j=i
    · rw [a,qi]
      exact fun h => fresh (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    rw [eq _ a]
    exact ok.1.ne a
  refine ⟨q,g,l,Thirteen.joinInj (Thirteen.joinInj inj (fun _ _ _ => Subsingleton.elim _ _) sep)
    li ?_,path,fun _ => by rw [qi];exact exit,
    fun z => (mem_filter.mp (mem_sdiff.mp (le z)).1).2⟩
  rintro (j|j) z e
  · exact (mem_sdiff.mp (le z)).2 (e ▸ qb j)
  exact (mem_sdiff.mp (le z)).2 (e ▸ mem_insert_of_mem (mem_image_of_mem p (mem_univ i)))

/-- No long upward arc from the chosen position is needed if its outgoing
    degree exceeds the number of vertices below it. -/
theorem localDegree (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (u : Fin d → Fin c) (i : Fin c) (p : Fin c → V) (ok : Ready A p d 1)
    (deg : i.val < (out A univ (p i)).card)
    (thin : ∀ j : Fin c, i.val+1 < j.val → ¬ A (p i) (p j)) :
    Realized A u (fun _ : Fin 1 => i) := by
  by_contra no
  obtain ⟨_,_,_,_,h⟩ := obstruction A ori u (fun _ : Fin 1 => i) p ok no
  obtain ⟨j,jh,e⟩ := h (by omega)
  exact thin j jh e
/-- At the sink the extra arc simply continues the stocked path. -/
theorem sink (A : V → V → Prop) [DecidableRel A] (ori : ∀ x y, A x y → ¬ A y x)
    (u : Fin d → Fin c) (i : Fin c) (isSink : i.val=0)
    (chi : ((2*(c+d+1)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Realized A u (fun _ : Fin 1 => i) := by
  have cc : 0 < c := by have := i.isLt;omega
  have ch : ((2*(c+d-1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber := by
    rw [show 2*(c+d-1)+2 = 2*(c+d+1)-2 by omega]
    exact chi
  obtain ⟨q,qi,path,slots⟩ := stocked A ori (c:=c+1) (by omega) (by omega) ch
  let up (j : Fin c) : Fin (c+1) := ⟨j.val+1,by have := j.isLt;omega⟩
  let p := q ∘ up
  let g := fun _ : Fin 1 => q (0 : Fin (c+1))
  have ui : Function.Injective up := fun j k e => Fin.ext (by have := congrArg Fin.val e;dsimp [up] at this;omega)
  let L := fun j => inc A univ (p (u j)) \ univ.image q
  obtain ⟨l,li,le⟩ := choose L (fun j => by have := slots (up (u j));dsimp [L,p];omega)
  have sep (j : Fin c) (z : Fin 1) : p j ≠ g z := by
    intro e
    have a := congrArg Fin.val (qi e)
    dsimp [up] at a
    omega
  refine ⟨p,g,l,Thirteen.joinInj (Thirteen.joinInj (qi.comp ui)
    (fun _ _ _ => Subsingleton.elim _ _) sep) li ?_,?_,?_,?_⟩
  · rintro (j|j) z e
    · exact (mem_sdiff.mp (le z)).2 (mem_image.mpr ⟨up j,mem_univ _,e⟩)
    exact (mem_sdiff.mp (le z)).2 (mem_image.mpr ⟨0,mem_univ _,e⟩)
  · intro j k e
    exact path _ _ (by dsimp [up];omega)
  · intro _
    exact path _ _ (by simp [up,isSink])
  intro j
  exact (mem_filter.mp (mem_sdiff.mp (le j)).1).2
#print axioms sink
#print axioms one
#print axioms cycle
#print axioms swapAt
#print axioms localDegree
end BurrP1.Twin.Spine.Exit
