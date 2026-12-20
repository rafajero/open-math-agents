import Reserve84
/- Loebl partial result at 22 edges. Lean 4.33.1.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, 19 Dec 2026.
   Imports local previous research through Reserve84, including the
   deletion method credited to @PhantasticUniverse and Mathlib Hall.
   The public target is LKS.Round85.eleven85 at the end of the file.
   The tree must have a bipartition 11+12 with every degree on the
   larger side at most two, and at least eight leaves overall.
   This is a special case, with no claim for the full conjecture. -/
/-!
Rotations of a five-anchor path, three double requests, threshold 22.
Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
Finite consequence of the cut and rigidity properties of LKS-83.
This module does not assume an embedding or formalize the graph interface.
-/
namespace PathVH05

abbrev V := Fin 5
abbrev Edge := V → V → Prop

abbrev Perm (p : List V) := p.Nodup ∧ p.length = 5
abbrev Mark (p : List V) (s : List V) (x y z : V) : Prop :=
  let q := s.map fun i => p[i.val]?.getD 0
  x ∈ q ∧ y ∈ q ∧ z ∈ q ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
abbrev At (p : List V) (i : Fin 4) (u v : V) : Prop :=
  let a := p[i.val]?.getD 0
  let b := p[i.val + 1]?.getD 0
  (a = u ∧ b = v) ∨ (b = u ∧ a = v)
def Hit (r : Edge) (p : List V) (i : Fin 4) : Prop :=
  ∃ a b, At p i a b ∧ r a b
def Adj (b : Edge) (p : List V) : Prop :=
  ∀ i : Fin 4, Hit b p i

/-- Rich pairs have at least ten common low neighbours.
Usable pairs are links from the initial path or have at least four choices.
For the central pattern, the initial path may itself be a new ordering. -/
structure Rules (s : List V) (x : V) (b r : Edge) (mate : V → V) : Prop where
  grow : ∀ a d, r a d → b a d
  force : ∀ p y z, Perm p → Mark p s x y z → Adj b p → r y z
  price : ∀ p y z, Perm p → Mark p s x y z → Adj b p →
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Hit r p i → Hit r p j → Hit r p k → False
  lock : ∀ p y z, Perm p → Mark p s x y z → Adj b p →
    ∀ i j, i ≠ j → Hit r p i → Hit r p j → mate y = z

theorem overlap (d t u m w : Nat)
    (zero : d = 0) (a : t + d = 13) (b : u + d = 13)
    (c : d + 4 + m + 1 ≤ 2 * 11) (e : t + u ≤ m + w) : 4 ≤ w := by
  omega

theorem adjacent (u v h t : Nat) (a : 14 ≤ u) (b : 14 ≤ v)
    (c : h ≤ 16) (d : u + v ≤ h + t) : 10 ≤ t := by
  omega

variable {b r : Edge} {m : V → V}

private theorem allFour {p : List V} (a : Hit b p 0) (d : Hit b p 1)
    (e : Hit b p 2) (f : Hit b p 3) : Adj b p := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with h | h | h | h <;> subst i <;> assumption

theorem case014 (h : Rules [0,1,4] 0 b r m)
    (e01 : b 0 1) (e12 : b 1 2) (e23 : b 2 3) (e34 : b 3 4)
    : False := by
  have p0 : Adj b [0,1,2,3,4] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩ ⟨2,3,by decide,e23⟩ ⟨3,4,by decide,e34⟩
  have r14 := h.force [0,1,2,3,4] 1 4 (by decide) (by decide) p0
  have p1 : Adj b [0,1,4,3,2] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,4,by decide,(h.grow _ _ r14)⟩ ⟨3,4,by decide,e34⟩ ⟨2,3,by decide,e23⟩
  have r12 := h.force [0,1,4,3,2] 1 2 (by decide) (by decide) p1
  have p2 : Adj b [2,3,4,1,0] := allFour
    ⟨2,3,by decide,e23⟩ ⟨3,4,by decide,e34⟩ ⟨1,4,by decide,(h.grow _ _ r14)⟩ ⟨0,1,by decide,e01⟩
  have r23 := h.force [2,3,4,1,0] 2 3 (by decide) (by decide) p2
  have p3 : Adj b [4,3,2,1,0] := allFour
    ⟨3,4,by decide,e34⟩ ⟨2,3,by decide,e23⟩ ⟨1,2,by decide,e12⟩ ⟨0,1,by decide,e01⟩
  have r34 := h.force [4,3,2,1,0] 3 4 (by decide) (by decide) p3
  exact h.price [4,3,2,1,0] 3 4 (by decide) (by decide) p3 0 1 2 (by decide) (by decide) (by decide)
    ⟨3,4,by decide,r34⟩ ⟨2,3,by decide,r23⟩ ⟨1,2,by decide,r12⟩

theorem case023 (h : Rules [0,2,3] 2 b r m)
    (e01 : b 0 1) (e12 : b 1 2) (e23 : b 2 3) (e34 : b 3 4)
    : False := by
  have p0 : Adj b [0,1,2,3,4] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩ ⟨2,3,by decide,e23⟩ ⟨3,4,by decide,e34⟩
  have r03 := h.force [0,1,2,3,4] 0 3 (by decide) (by decide) p0
  have p1 : Adj b [4,3,2,1,0] := allFour
    ⟨3,4,by decide,e34⟩ ⟨2,3,by decide,e23⟩ ⟨1,2,by decide,e12⟩ ⟨0,1,by decide,e01⟩
  have r14 := h.force [4,3,2,1,0] 1 4 (by decide) (by decide) p1
  have p2 : Adj b [0,3,2,1,4] := allFour
    ⟨0,3,by decide,(h.grow _ _ r03)⟩ ⟨2,3,by decide,e23⟩ ⟨1,2,by decide,e12⟩ ⟨1,4,by decide,(h.grow _ _ r14)⟩
  have r01 := h.force [0,3,2,1,4] 0 1 (by decide) (by decide) p2
  have p3 : Adj b [2,1,4,3,0] := allFour
    ⟨1,2,by decide,e12⟩ ⟨1,4,by decide,(h.grow _ _ r14)⟩ ⟨3,4,by decide,e34⟩ ⟨0,3,by decide,(h.grow _ _ r03)⟩
  have r34 := h.force [2,1,4,3,0] 3 4 (by decide) (by decide) p3
  have p4 : Adj b [2,3,4,1,0] := allFour
    ⟨2,3,by decide,e23⟩ ⟨3,4,by decide,e34⟩ ⟨1,4,by decide,(h.grow _ _ r14)⟩ ⟨0,1,by decide,e01⟩
  exact h.price [2,3,4,1,0] 1 4 (by decide) (by decide) p4 1 2 3 (by decide) (by decide) (by decide)
    ⟨3,4,by decide,r34⟩ ⟨1,4,by decide,r14⟩ ⟨0,1,by decide,r01⟩

theorem case024 (h : Rules [0,2,4] 2 b r m)
    (e01 : b 0 1) (e12 : b 1 2) (e23 : b 2 3) (e34 : b 3 4)
    : False := by
  have p0 : Adj b [0,1,2,3,4] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩ ⟨2,3,by decide,e23⟩ ⟨3,4,by decide,e34⟩
  have r04 := h.force [0,1,2,3,4] 0 4 (by decide) (by decide) p0
  have p1 : Adj b [1,0,4,3,2] := allFour
    ⟨0,1,by decide,e01⟩ ⟨0,4,by decide,(h.grow _ _ r04)⟩ ⟨3,4,by decide,e34⟩ ⟨2,3,by decide,e23⟩
  have r14 := h.force [1,0,4,3,2] 1 4 (by decide) (by decide) p1
  have p2 : Adj b [2,1,0,4,3] := allFour
    ⟨1,2,by decide,e12⟩ ⟨0,1,by decide,e01⟩ ⟨0,4,by decide,(h.grow _ _ r04)⟩ ⟨3,4,by decide,e34⟩
  have r03 := h.force [2,1,0,4,3] 0 3 (by decide) (by decide) p2
  have p3 : Adj b [2,1,4,0,3] := allFour
    ⟨1,2,by decide,e12⟩ ⟨1,4,by decide,(h.grow _ _ r14)⟩ ⟨0,4,by decide,(h.grow _ _ r04)⟩ ⟨0,3,by decide,(h.grow _ _ r03)⟩
  have r34 := h.force [2,1,4,0,3] 3 4 (by decide) (by decide) p3
  have p4 : Adj b [2,3,0,4,1] := allFour
    ⟨2,3,by decide,e23⟩ ⟨0,3,by decide,(h.grow _ _ r03)⟩ ⟨0,4,by decide,(h.grow _ _ r04)⟩ ⟨1,4,by decide,(h.grow _ _ r14)⟩
  have r01 := h.force [2,3,0,4,1] 0 1 (by decide) (by decide) p4
  have p5 : Adj b [4,3,0,1,2] := allFour
    ⟨3,4,by decide,e34⟩ ⟨0,3,by decide,(h.grow _ _ r03)⟩ ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩
  exact h.price [4,3,0,1,2] 0 4 (by decide) (by decide) p5 0 1 2 (by decide) (by decide) (by decide)
    ⟨3,4,by decide,r34⟩ ⟨0,3,by decide,r03⟩ ⟨0,1,by decide,r01⟩

theorem case013 (h : Rules [0,1,3] 1 b r m)
    (e01 : b 0 1) (e12 : b 1 2) (e23 : b 2 3) (e34 : b 3 4)
    : False := by
  have p0 : Adj b [0,1,2,3,4] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩ ⟨2,3,by decide,e23⟩ ⟨3,4,by decide,e34⟩
  have r03 := h.force [0,1,2,3,4] 0 3 (by decide) (by decide) p0
  have p1 : Adj b [2,1,0,3,4] := allFour
    ⟨1,2,by decide,e12⟩ ⟨0,1,by decide,e01⟩ ⟨0,3,by decide,(h.grow _ _ r03)⟩ ⟨3,4,by decide,e34⟩
  have r23 := h.force [2,1,0,3,4] 2 3 (by decide) (by decide) p1
  have p2 : Adj b [4,3,0,1,2] := allFour
    ⟨3,4,by decide,e34⟩ ⟨0,3,by decide,(h.grow _ _ r03)⟩ ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩
  have r34 := h.force [4,3,0,1,2] 3 4 (by decide) (by decide) p2
  have k0 := h.lock [0,1,2,3,4] 3 0 (by decide) (by decide) p0 2 3 (by decide)
    ⟨2,3,by decide,r23⟩ ⟨3,4,by decide,r34⟩
  have k1 := h.lock [2,1,0,3,4] 3 2 (by decide) (by decide) p1 2 3 (by decide)
    ⟨0,3,by decide,r03⟩ ⟨3,4,by decide,r34⟩
  have eq := k0.symm.trans k1
  contradiction

theorem case012 (h : Rules [0,1,2] 2 b r m)
    (e01 : b 0 1) (e12 : b 1 2) (e23 : b 2 3) (e34 : b 3 4)
    (cross : m 0 = 1 → m 3 = 4 → b 0 3 ∧ b 1 4)
    : False := by
  have p0 : Adj b [0,1,2,3,4] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩ ⟨2,3,by decide,e23⟩ ⟨3,4,by decide,e34⟩
  have r01 := h.force [0,1,2,3,4] 0 1 (by decide) (by decide) p0
  have p1 : Adj b [4,3,2,1,0] := allFour
    ⟨3,4,by decide,e34⟩ ⟨2,3,by decide,e23⟩ ⟨1,2,by decide,e12⟩ ⟨0,1,by decide,e01⟩
  have r34 := h.force [4,3,2,1,0] 3 4 (by decide) (by decide) p1
  have k0 := h.lock [0,1,2,3,4] 0 1 (by decide) (by decide) p0 0 3 (by decide)
    ⟨0,1,by decide,r01⟩ ⟨3,4,by decide,r34⟩
  have k1 := h.lock [4,3,2,1,0] 3 4 (by decide) (by decide) p1 0 3 (by decide)
    ⟨3,4,by decide,r34⟩ ⟨0,1,by decide,r01⟩
  obtain ⟨e03,e14⟩ := cross k0 k1
  have p2 : Adj b [0,3,2,1,4] := allFour
    ⟨0,3,by decide,e03⟩ ⟨2,3,by decide,e23⟩ ⟨1,2,by decide,e12⟩ ⟨1,4,by decide,e14⟩
  have r03 := h.force [0,3,2,1,4] 0 3 (by decide) (by decide) p2
  have p3 : Adj b [4,1,2,3,0] := allFour
    ⟨1,4,by decide,e14⟩ ⟨1,2,by decide,e12⟩ ⟨2,3,by decide,e23⟩ ⟨0,3,by decide,e03⟩
  have r14 := h.force [4,1,2,3,0] 1 4 (by decide) (by decide) p3
  have k2 := h.lock [0,3,2,1,4] 0 3 (by decide) (by decide) p2 0 3 (by decide)
    ⟨0,3,by decide,r03⟩ ⟨1,4,by decide,r14⟩
  have eq := k0.symm.trans k2
  contradiction

theorem case123 (h : Rules [1,2,3] 1 b r m)
    (e01 : b 0 1) (e12 : b 1 2)
    (r23 : r 2 3) (r24 : r 2 4) (r34 : r 3 4)
    : False := by
  have p0 : Adj b [0,1,2,3,4] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩ ⟨2,3,by decide,(h.grow _ _ r23)⟩ ⟨3,4,by decide,(h.grow _ _ r34)⟩
  have k0 := h.lock [0,1,2,3,4] 2 3 (by decide) (by decide) p0 2 3 (by decide)
    ⟨2,3,by decide,r23⟩ ⟨3,4,by decide,r34⟩
  have p1 : Adj b [0,1,2,4,3] := allFour
    ⟨0,1,by decide,e01⟩ ⟨1,2,by decide,e12⟩ ⟨2,4,by decide,(h.grow _ _ r24)⟩ ⟨3,4,by decide,(h.grow _ _ r34)⟩
  have k1 := h.lock [0,1,2,4,3] 2 4 (by decide) (by decide) p1 2 3 (by decide)
    ⟨2,4,by decide,r24⟩ ⟨3,4,by decide,r34⟩
  have eq := k0.symm.trans k1
  contradiction

end PathVH05



open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
abbrev low (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x : Fin n) := zone62 G Hᶜ x
abbrev pool (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (x y : Fin n) := low G H x ∩ low G H y
set_option maxHeartbeats 2600000 in
theorem lists (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (f : V → Fin n) (i : I) :
    links71 G H f i = pool G H (f i.castSucc) (f i.succ) := by
  ext u
  constructor
  · intro m
    obtain ⟨l,h⟩ := extract82 m
    exact mem_inter.mpr ⟨zone69.mpr ⟨(h _ (.inl rfl)).symm,l⟩,zone69.mpr ⟨(h _ (.inr rfl)).symm,l⟩⟩
  intro m
  obtain ⟨a1,b1⟩ := mem_inter.mp m
  refine edgeList83 ⟨(zone69.mp a1).2,?_⟩
  rintro l (rfl|rfl)
  · exact (zone69.mp a1).1.symm
  · exact (zone69.mp b1).1.symm

structure Seal (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q : Finset (Fin n)) (y z : Fin n) : Prop where
  data : ∃ R ⊆ H, R.card=8 ∧ Q ⊆ R ∧ insert y (zone62 G H y)=R ∧
    shut70 G H R={y,z} ∧ (trap70 G H R).card=13 ∧ trap70 G H R ⊆ pool G H y z

structure Cost (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q : Finset (Fin n)) (y z : Fin n) (s : ℕ) : Prop where
  bound : 2 ≤ s
  rich : 13 ≤ (pool G H y z).card
  next : s ≤ 3 → 14 ≤ (pool G H y z).card ∧ (low G H y).card ≤ 16
  rigid : s ≤ 2 → Seal G H Q y z

set_option maxHeartbeats 2600000 in
theorem account (mi : Reduced75 T G) (eq : H=high G k) (ka : k=22)
    (qh : Q ⊆ H) (qc : Q.card=5) {r : Fin 6 → Fin n}
    (qr : ∀ i, r i ∈ Q) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (im : univ.image r={x,y,z}) (cap : ∀ D : Finset (Fin 6), D.card ≤ 2*(D.image r).card)
    {M : I → Finset (Fin n)} (ml : ∀ i, M i ⊆ Hᶜ)
    (gift : Joint70 G H Q (fun _ : Fin 6 => x) M)
    (no : ¬Joint70 G H Q r M) :
    Cost G H Q y z (univ.filter fun i => (M i).card < 10).card := by
  let E := univ.filter fun i => r i ≠ x
  have ei : E.image r={y,z} := by
    have h : E.image r=(univ.image r).erase x := by ext; simp [E]; grind
    rw [h,im,erase_insert (by simp [xy,xz])]
  have ec : E.card=4 := by
    have h := cap E
    rw [ei,card_pair yz] at h
    have s : Eᶜ.image r ⊆ {x} := image_subset_iff.mpr fun i h => by simpa [E] using h
    have t := cap Eᶜ
    have u := card_le_card s
    have w := card_add_card_compl E
    rw [Fintype.card_fin] at w
    rw [card_singleton] at u
    omega
  let S := univ.filter fun i => (M i).card < 10
  obtain ⟨b,bi,bm,g⟩ := gift
  let B := S.image b
  have bl : B ⊆ Hᶜ := image_subset_iff.mpr fun i _ => ml i (bm i)
  have bc : B.card=S.card := card_image_of_injective S bi
  have sc : S.card ≤ 4 := card_le_univ _
  have sub : B ⊆ univ.image b := image_subset_image (subset_univ _)
  have gift' : Pack69 G H (Q ∪ B) (fun _ : Fin 6 => x) := by
    obtain ⟨f,t,fi,ti,u⟩ := g
    have ss : Q ∪ B ⊆ Q ∪ univ.image b := union_subset_union_right sub
    refine ⟨f,t,fi,ti,fun i => ?_⟩
    obtain ⟨h1,h2,h3,h4,h5⟩ := u i
    exact ⟨h1,fun e => h2 (ss e),h3,fun e => h4 (ss e),h5⟩
  have bad : ¬Pack69 G H (Q ∪ B) r := by
    intro pack
    apply no
    apply fill80 ml b bi _ pack
    intro i
    by_cases h : i ∈ S
    · exact .inl ⟨mem_image_of_mem _ h,bm i⟩
    exact .inr (le_of_not_gt fun l => h (mem_filter.mpr ⟨mem_univ _,l⟩))
  have owners : (E.image r).card=2 := ei ▸ card_pair yz
  obtain ⟨C,Z,s,dz,_,cases,rich⟩ := six83 mi eq ka qh qc bl (bc.le.trans sc) qr gift' (E:=E)
    rfl ec owners (fun D _ => cap D) bad
  have ym : y ∈ E.image r := by simp [ei]
  have zm : z ∈ E.image r := by simp [ei]
  have rr := rich y ym z zm
  change Cost G H Q y z S.card
  refine ⟨by omega,le_trans (Nat.le_add_right ..) rr,?_,?_⟩
  · intro h
    have box := cage80 qh bl qr s
    have hh := minHigh75 mi eq
    have rc := card_union_le Q Z
    have cc := card_union_le B C
    have t := box.bound mi eq (by omega) ⟨_,ym⟩
    have u := (box.degree eq ym).2
    have v := box.common eq ym zm
    unfold pool low
    constructor <;> omega
  intro h
  have ce : C=∅ := card_eq_zero.mp (by omega)
  have box := cage80 qh bl qr s
  rw [ce,union_empty] at box
  have rc : (Q ∪ Z).card=8 := by rw [card_union_of_disjoint dz.symm]; omega
  have hh := minHigh75 mi eq
  obtain ⟨sh,tc,_,each⟩ := box.sharp mi eq (by omega) ⟨_,ym⟩ (by omega)
  obtain ⟨_,yr,yn⟩ := each y ym
  obtain ⟨_,_,zn⟩ := each z zm
  exact ⟨_,box.subHigh,rc,subset_union_left,yr,sh.trans ei,by omega,
    subset_inter (by unfold low; rw [yn]; exact subset_union_right) (by unfold low; rw [zn]; exact subset_union_right)⟩
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
open PathVH05 (Perm Mark Hit Adj Rules)
variable {s : Finset V} {p t : List V} {o u l : V}

noncomputable def toll (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (f : V → Fin n) :=
  (univ.filter fun i => (links71 G H f i).card < 10).card

def Loss (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (x : Fin n) (s : Finset V) :=
  ∀ (P : Rail69 G H W) (y z : Fin n), P.a '' (s : Set V) = ({x,y,z} : Set (Fin n)) →
    x ≠ y → x ≠ z → y ≠ z → Cost G H P.q y z (toll G H P.a)

set_option maxHeartbeats 2600000 in
theorem reverse (h : Loss G H W x s) : Loss G H W x (s.image Fin.rev) := by
  intro P y z im xy xz yz
  have rev : ∀ (i : I) (j : V), near67 i j → near67 i.rev j.rev := by unfold near67; decide
  let R : Rail69 G H W := ⟨P.a ∘ Fin.rev,P.c ∘ Fin.rev,P.ai.comp Fin.revPerm.injective,
    P.ci.comp Fin.revPerm.injective,fun _ => P.ah _,fun _ => P.cl _,fun i j m => P.ed _ _ (rev i j m)⟩
  have im' : R.a '' (s : Set V) = ({x,y,z} : Set (Fin n)) := by
    rw [← im,coe_image,Set.image_image];rfl
  have q : R.q=P.q := flip82 P.a Fin.revPerm
  have e (i : I) : links71 G H R.a i = links71 G H P.a i.rev := by
    rw [lists,lists]
    have d : ∀ i : I, i.castSucc.rev=i.rev.succ ∧ i.succ.rev=i.rev.castSucc := by decide
    change pool G H (P.a i.castSucc.rev) (P.a i.succ.rev) = _
    rw [(d i).1,(d i).2, pool,inter_comm]
  have a := h R y z im' xy xz yz
  have b : toll G H R.a = toll G H P.a := by
    unfold toll
    apply card_bij (fun i _ => i.rev)
    · intro i hi;simpa [e] using hi
    · exact fun _ _ _ _ d => Fin.revPerm.injective d
    · intro i hi; exact ⟨i.rev,by simpa [e] using hi,Fin.rev_rev _⟩
  rwa [q,b] at a

def idx (p : List V) (i : V) : V := p[i.val]?.getD 0
set_option maxHeartbeats 2600000 in
theorem idxInj (h : Perm p) : Injective (idx p) := by
  intro i j a
  have l := h.2
  simp only [idx,List.getElem?_eq_getElem (show i.val < p.length by omega),
    List.getElem?_eq_getElem (show j.val < p.length by omega),Option.getD_some] at a
  exact Fin.ext (h.1.getElem_inj_iff.mp a)

def richPair (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (f : V → Fin n) (u v : V) :=
  10 ≤ (pool G H (f u) (f v)).card
def usable (P : Rail69 G H W) (u v : V) :=
  (∃ i : I, u=i.castSucc ∧ v=i.succ) ∨ 4 ≤ (pool G H (P.a u) (P.a v)).card

set_option maxHeartbeats 2600000 in
theorem link (P : Rail69 G H W) {i : I} (h : Hit (usable P) p i) :
    (∃ j : I, ((idx p i.castSucc=j.castSucc ∧ idx p i.succ=j.succ) ∨
      (idx p i.succ=j.castSucc ∧ idx p i.castSucc=j.succ)) ∧
      P.c j ∈ links71 G H (P.a ∘ idx p) i) ∨ 4 ≤ (links71 G H (P.a ∘ idx p) i).card := by
  obtain ⟨u,v,atp,h⟩ := h
  change (idx p i.castSucc=u ∧ idx p i.succ=v) ∨ (idx p i.succ=u ∧ idx p i.castSucc=v) at atp
  rcases h with ⟨j,rfl,rfl⟩ | h
  · refine .inl ⟨j,atp,?_⟩
    have l := link71 P j
    rw [lists] at l ⊢
    simp only [comp_apply]
    rcases atp with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact l
    rwa [pool,inter_comm]
  right
  rw [lists];simp only [comp_apply]
  rcases atp with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact h
  rwa [pool,inter_comm]

set_option maxHeartbeats 2600000 in
theorem realise (P : Rail69 G H W) (pp : Perm p) (adj : Adj (usable P) p) :
    ∃ R : Rail69 G H W, R.a=P.a ∘ idx p ∧ R.q=P.q := by
  have pi := idxInj pp
  let M := links71 G H (P.a ∘ idx p)
  have hall : ∀ S : Finset I, S.card ≤ (S.biUnion M).card := by
    intro S
    by_cases ex : ∃ i ∈ S, 4 ≤ (M i).card
    · obtain ⟨i,m,l⟩ := ex
      exact (show S.card ≤ 4 from card_le_univ _).trans (l.trans (card_le_card (subset_biUnion_of_mem M m)))
    have one (i) (m : i ∈ S) := (link P (adj i)).resolve_right (fun l => ex ⟨i,m,l⟩)
    choose! g hg using one
    apply card_le_card_of_injOn (fun i => P.c (g i))
    · exact fun i m => mem_biUnion.mpr ⟨i,m,(hg i m).2⟩
    intro i im j jm e
    have a := (hg i im).1
    have b := (hg j jm).1
    rw [P.ci e] at a
    rcases a with ⟨a,b'⟩|⟨a,b'⟩ <;> rcases b with ⟨c,d⟩|⟨c,d⟩ <;>
      have l := pi (a.trans c.symm) <;> have u := pi (b'.trans d.symm) <;> simp only [V,I,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at l u ⊢ <;> omega
  obtain ⟨b,bi,bm⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  exact ⟨⟨_,b,P.ai.comp pi,bi,fun _ => P.ah _,fun i => mem_compl.mp (extract82 (bm i)).1,
    fun i => (extract82 (bm i)).2⟩,rfl,flip82 P.a (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp pi))⟩
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
open PathVH05 (Perm Mark Hit Adj Rules)
variable {s : Finset V} {p t : List V} {o u l : V}
def Pair (P : Rail69 G H W) (u l : V) := u ≠ l ∧ Seal G H P.q (P.a u) (P.a l)
noncomputable def mate (P : Rail69 G H W) (u : V) : V := by
  classical
  exact if h : ∃ l, Pair P u l then h.choose else u

set_option maxHeartbeats 2600000 in
theorem getPair (P : Rail69 G H W) (ne : u ≠ l) (h : mate P u=l) : Pair P u l := by
  unfold mate at h
  split at h
  · next ex => exact h ▸ ex.choose_spec
  contradiction

set_option maxHeartbeats 2600000 in
theorem unique (P : Rail69 G H W) (h : Pair P u l) : mate P u=l := by
  have ex : ∃ v, Pair P u v := ⟨l,h⟩
  rw [mate,dif_pos ex]
  obtain ⟨R,_,_,_,e,sh,_⟩ := h.2.data
  obtain ⟨S,_,_,_,e',sh',_⟩ := ex.choose_spec.2.data
  rw [← e',e,sh] at sh'
  have m : P.a ex.choose ∈ ({P.a u,P.a l} : Finset _) := sh'.symm ▸ (by simp : P.a ex.choose ∈ ({P.a u,P.a ex.choose} : Finset _))
  simpa [P.ai.eq_iff, Ne.symm ex.choose_spec.1] using m

set_option maxHeartbeats 2600000 in
theorem hit (P : Rail69 G H W) {i : I} (m : Hit (richPair G H P.a) p i) :
    10 ≤ (links71 G H (P.a ∘ idx p) i).card := by
  obtain ⟨u,v,atp,h⟩ := m
  change (idx p i.castSucc=u ∧ idx p i.succ=v) ∨ (idx p i.succ=u ∧ idx p i.castSucc=v) at atp
  rw [lists];simp only [comp_apply]
  rcases atp with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  · exact h
  rw [pool,inter_comm];exact h

set_option maxHeartbeats 2600000 in
theorem paid {U : Finset I} (h : ∀ i ∈ U, 10 ≤ (links71 G H f i).card) :
    toll G H f + U.card ≤ 4 := by
  unfold toll
  rw [← card_union_of_disjoint (disjoint_left.mpr (fun i m n => (mem_filter.mp m).2.not_ge (h i n)))]
  exact card_le_univ _

set_option maxHeartbeats 2600000 in
theorem laws (P : Rail69 G H W) (h : Loss G H W (P.a o) t.toFinset) (tc : t.toFinset.card=3) :
    Rules t o (usable P) (richPair G H P.a) (mate P) := by
  have rule (p : List V) (y z : V) (pp : Perm p) (m : Mark p t o y z) (ad : Adj (usable P) p) :
      Cost G H P.q (P.a y) (P.a z) (toll G H (P.a ∘ idx p)) := by
    obtain ⟨R,r,q⟩ := realise P pp ad
    have e : t.toFinset.image (idx p) = {o,y,z} := by
      symm
      apply eq_of_subset_of_card_le
      · change o ∈ t.map (idx p) ∧ y ∈ t.map (idx p) ∧ z ∈ t.map (idx p) ∧ _ at m
        simp [insert_subset_iff];exact ⟨by simpa using m.1,by simpa using m.2.1,by simpa using m.2.2.1⟩
      rw [card_image_of_injective _ (idxInj pp),tc,card_insert_of_notMem (by simp [m.2.2.2.1,m.2.2.2.2.1]),
        card_pair m.2.2.2.2.2]
    have l : R.a '' (t.toFinset : Set V) = ({P.a o,P.a y,P.a z} : Set (Fin n)) := by
      have eq1 := congrArg (fun t : Finset V => (t : Set V)) e
      rw [coe_image] at eq1
      rw [r,Function.comp_def,← Set.image_image P.a (idx p),eq1]; simp [Set.image_insert_eq]
    have a := h R _ _ l (P.ai.ne m.2.2.2.1) (P.ai.ne m.2.2.2.2.1) (P.ai.ne m.2.2.2.2.2)
    rwa [q,r] at a
  refine ⟨fun _ _ r => .inr (le_trans (by decide : 4 ≤ 10) r),?_,?_,?_⟩
  · intro p y z pp m ad
    exact le_trans (by decide : 10 ≤ 13) (rule p y z pp m ad).rich
  · intro p y z pp m ad i j k ij ik jk a b c
    have l := (rule p y z pp m ad).bound
    have r := paid (G:=G) (H:=H) (f:=P.a ∘ idx p) (U:={i,j,k}) (by
      intro v vm
      simp only [mem_insert,mem_singleton] at vm
      rcases vm with rfl|rfl|rfl
      · exact hit P a
      · exact hit P b
      exact hit P c)
    rw [card_insert_of_notMem (by simp [ij,ik]),card_pair jk] at r
    omega
  intro p y z pp m ad i j ij a b
  apply unique P
  refine ⟨m.2.2.2.2.2,(rule p y z pp m ad).rigid ?_⟩
  have r := paid (G:=G) (H:=H) (f:=P.a ∘ idx p) (U:={i,j}) (by
    intro v vm
    simp only [mem_insert,mem_singleton] at vm
    rcases vm with rfl|rfl
    · exact hit P a
    exact hit P b)
  rw [card_pair ij] at r
  omega

set_option maxHeartbeats 2600000 in
theorem crossing (mi : Reduced75 T G) (eq : H=high G k) (ka : k=22)
    (P : Rail69 G H W) (a : mate P 0=1) (b : mate P 3=4) :
    usable P 0 3 ∧ usable P 1 4 := by
  obtain ⟨R,rh,rc,qr,_,sh,tc,tr⟩ := (getPair P (by decide) a).2.data
  obtain ⟨S,ss,sc,qs,_,sh',uc,us⟩ := (getPair P (by decide) b).2.data
  have l := card_le_card (subset_inter qr qs)
  have q := P.sz.1
  have j := card_union_add_card_inter R S
  have hh := minHigh75 mi eq
  have mono {U : Finset (Fin n)} (sub : U ⊆ R ∪ S) :
      shut70 G H U ⊆ shut70 G H (R ∪ S) ∧ trap70 G H U ⊆ trap70 G H (R ∪ S) := by
    constructor <;> intro i m <;> obtain ⟨u,v⟩ := mem_filter.mp m
    · exact mem_filter.mpr ⟨sub u,v.trans sub⟩
    exact mem_filter.mpr ⟨u,v.trans sub⟩
  obtain ⟨s1,t1⟩ := mono (U:=R) subset_union_left
  obtain ⟨s2,t2⟩ := mono (U:=S) subset_union_right
  rw [sh] at s1
  rw [sh'] at s2
  have u : ({0,1,3,4} : Finset V).image P.a ⊆ shut70 G H (R ∪ S) := by
    simp only [image_insert,image_singleton,insert_subset_iff,singleton_subset_iff] at s1 s2 ⊢
    tauto
  have v := card_le_card u
  rw [card_image_of_injective _ P.ai,show ({0,1,3,4} : Finset V).card=4 by decide] at v
  have bound := bound75 mi eq (union_subset rh ss) (by omega) (card_pos.mp (by omega))
  have z := card_union_add_card_inter (trap70 G H R) (trap70 G H S)
  have p := card_le_card (union_subset t1 t2)
  have e : 4 ≤ (trap70 G H R ∩ trap70 G H S).card := by omega
  exact ⟨.inr (e.trans (card_le_card (inter_subset_inter (tr.trans inter_subset_left) (us.trans inter_subset_left)))),
    .inr (e.trans (card_le_card (inter_subset_inter (tr.trans inter_subset_right) (us.trans inter_subset_right))))⟩
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}

set_option maxHeartbeats 2600000 in
theorem joinRow (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y) : a ∈ pool G H x y :=
  mem_inter.mpr ⟨zone69.mpr ⟨(incident77 xa).1.symm,(mem_filter.mp (incident77 xa).2.1).1⟩,
    zone69.mpr ⟨(incident77 ya).1.symm,(mem_filter.mp (incident77 ya).2.1).1⟩⟩
set_option maxHeartbeats 2600000 in
theorem plant85 (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W) (mv : v ∈ W) (mw : w ∈ W)
    (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (yb : b ∈ row G Hᶜ W y) (zb : b ∈ row G Hᶜ W z)
    (zc : c ∈ pool G H z v) (vd : d ∈ pool G H v w)
    (h : x ≠ y ∧ x ≠ z ∧ x ≠ v ∧ x ≠ w ∧ y ≠ z ∧ y ≠ v ∧ y ≠ w ∧ z ≠ v ∧ z ≠ w ∧ v ≠ w)
    (t : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ∃ P : Rail69 G H W, P.a 0=x ∧ P.a 1=y ∧ P.a 2=z ∧ P.a 3=v ∧ P.a 4=w := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨t1,t2,t3,t4,t5,t6⟩ := t
  let q : Fin 5 → Fin n := fun i => if i.val=0 then x else if i.val=1 then y else if i.val=2 then z else if i.val=3 then v else w
  let e : Fin 4 → Fin n := fun i => if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d
  have qi : Function.Injective q := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,
        Ne.symm h5,Ne.symm h6,Ne.symm h7,Ne.symm h8,Ne.symm h9,Ne.symm h10]
  have ei : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [e,t1,t2,t3,t4,t5,t6,Ne.symm t1,Ne.symm t2,Ne.symm t3,Ne.symm t4,Ne.symm t5,Ne.symm t6]
  have ah : ∀ i, q i ∈ W := by intro i;fin_cases i <;> simp [q,mx,my,mz,mv,mw]
  have la := mem_compl.mp (mem_filter.mp (incident77 xa).2.1).1
  have lb := mem_compl.mp (mem_filter.mp (incident77 yb).2.1).1
  obtain ⟨zc',vc'⟩ := mem_inter.mp zc
  obtain ⟨vd',wd'⟩ := mem_inter.mp vd
  have lc := mem_compl.mp (zone69.mp zc').2
  have ld := mem_compl.mp (zone69.mp vd').2
  have el : ∀ i, e i ∉ H := by intro i; fin_cases i <;> simp [e,la,lb,lc,ld]
  have ed : ∀ i j, near67 i j → G.Adj (e i) (q j) := by
    intro i j hj
    fin_cases i <;> rcases hj with rfl|rfl
    exact (incident77 xa).1
    exact (incident77 ya).1
    exact (incident77 yb).1
    exact (incident77 zb).1
    exact (zone69.mp zc').1.symm
    exact (zone69.mp vc').1.symm
    exact (zone69.mp vd').1.symm
    exact (zone69.mp wd').1.symm
  exact ⟨⟨q,e,qi,ei,ah,el,ed⟩,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 2600000 in
theorem closePair (ok : tight G Hᶜ W) (mx : x ∈ W) (my : y ∈ W)
    (ne : x ≠ y) (xa : a ∈ row G Hᶜ W x) (ya : a ∈ row G Hᶜ W y)
    (yb : b ∈ row G Hᶜ W y) (ba : b ≠ a) (endx : ∀ c, ¬row G Hᶜ W x ⊆ {a,b,c})
    (no : Loss G H W x {1,2,3}) (mz : z ∈ col G W b) (zo : z ∉ ({x,y} : Finset _)) :
    14 ≤ (pool G H y z).card ∧ (low G H y).card ≤ 16 := by
  have zw : z ∈ W := (mem_inter.mp mz).2
  have zb := back77 (incident77 yb).2.1 mz
  obtain ⟨c,zc,co⟩ := avoid77 (show ({a,b} : Finset _).card < (row G Hᶜ W z).card by
    have := rows77 ok zw
    have := card_insert_le a ({b} : Finset _)
    simp only [card_singleton] at *
    omega)
  obtain ⟨v,mv,vo⟩ := avoid77 (show ({x,y,z} : Finset _).card < (col G W c).card by
    have := (incident77 zc).2.2
    have := card_insert_le x ({y,z} : Finset _)
    have := card_insert_le y ({z} : Finset _)
    simp only [card_singleton] at *
    omega)
  have vw : v ∈ W := (mem_inter.mp mv).2
  have vc := back77 (incident77 zc).2.1 mv
  obtain ⟨d,xd,dout,w,mw,wo⟩ := last77 (endx c) y z v
  have ww : w ∈ W := (mem_inter.mp mw).2
  have wd := back77 (incident77 xd).2.1 mw
  simp only [mem_insert,mem_singleton,not_or] at zo co vo dout wo
  obtain ⟨P,_,p1,p2,p3,_⟩ := plant85 ww mx my zw vw wd xd xa ya
    (joinRow yb zb) (joinRow zc vc) (by grind) (by grind)
  have cc := no P y z (by simp [Set.image_insert_eq,p1,p2,p3]) ne (Ne.symm zo.1) (Ne.symm zo.2)
  apply cc.next
  have e : 10 ≤ (links71 G H P.a 2).card := by
    rw [lists]
    change 10 ≤ (pool G H (P.a 2) (P.a 3)).card
    rw [p2,p3]; exact le_trans (by decide : 10 ≤ 13) cc.rich
  have l := paid (G:=G) (H:=H) (f:=P.a) (U:={2}) (by simpa using e)
  rw [card_singleton] at l
  omega

set_option maxHeartbeats 2600000 in
theorem middle (ok : tight G Hᶜ W) (mx : x ∈ W) (no : Loss G H W x {1,2,3}) : False := by
  obtain ⟨a,xa,y,my,yx,u⟩ := pair77 ok mx
  have yw : y ∈ W := (mem_inter.mp my).2
  have ya := back77 (incident77 xa).2.1 my
  rw [union_comm] at u
  obtain ⟨b,yb,ba,endx⟩ := pick77 (rows77 ok yw) (rows77 ok mx) u xa
  have big := (incident77 yb).2.2
  obtain ⟨z,mz,zo⟩ := avoid77 (show ({x,y} : Finset _).card < (col G W b).card by
    have := card_le_two (a:=x) (b:=y); omega)
  obtain ⟨v,mv,vo⟩ := avoid77 (show ({z,x,y} : Finset _).card < (col G W b).card by
    have := card_le_two (a:=x) (b:=y); have := card_insert_le z ({x,y} : Finset _); omega)
  have step {t : Fin n} := closePair (z:=t) ok mx yw yx.symm xa ya yb ba endx no
  obtain ⟨r1,ly⟩ := step mz zo
  have r2 := (step mv (fun h => vo (mem_insert_of_mem h))).1
  have r3 : 10 ≤ (pool G H z v).card := by
    apply PathVH05.adjacent _ _ _ _ r1 r2 ly
    rw [← card_union_add_card_inter (pool G H y z) (pool G H y v)]
    exact Nat.add_le_add (card_le_card (union_subset inter_subset_left inter_subset_left))
      (card_le_card (inter_subset_inter inter_subset_right inter_subset_right))
  obtain ⟨d,xd,dout,w,mw,wo⟩ := last77 (endx b) y z v
  have ww : w ∈ W := (mem_inter.mp mw).2
  have wd := back77 (incident77 xd).2.1 mw
  obtain ⟨i,im,io⟩ := avoid77 (show ({d,a} : Finset _).card < (pool G H y z).card by
    have := card_le_two (a:=d) (b:=a); omega)
  obtain ⟨l,lm,lo⟩ := avoid77 (show ({i,d,a} : Finset _).card < (pool G H z v).card by
    have := card_le_two (a:=d) (b:=a); have := card_insert_le i ({d,a} : Finset _);omega)
  simp only [mem_insert,mem_singleton,not_or] at zo vo dout wo io lo
  obtain ⟨P,_,p1,p2,p3,p4⟩ := plant85 ww mx yw (mem_inter.mp mz).2 (mem_inter.mp mv).2
    wd xd xa ya im lm (by grind) (by grind)
  rw [← p1] at no
  apply PathVH05.case123 (laws (t:=[1,2,3]) P no (by decide))
  · exact .inl ⟨0,rfl,rfl⟩
  · exact .inl ⟨1,rfl,rfl⟩
  · unfold richPair;rw [p2,p3];omega
  · unfold richPair;rw [p2,p4];omega
  unfold richPair;rw [p3,p4];exact r3
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}

set_option maxHeartbeats 2600000 in
theorem tenPatterns (mi : Reduced75 T G) (eq : H=high G k) (ka : k=22)
    (ok : tight G Hᶜ W) (mx : x ∈ W) (pose : ∀ i, PathAt G H W x i)
    (s : Finset V) (sc : s.card=3) (h : Loss G H W x s) : False := by
  have stop014 (no : Loss G H W x {0,1,4}) : False := by
    obtain ⟨P,e⟩ := pose 0
    rw [← e] at no
    exact PathVH05.case014 (laws (t:=[0,1,4]) (o:=0) P no (by decide))
      (.inl ⟨0,rfl,rfl⟩) (.inl ⟨1,rfl,rfl⟩) (.inl ⟨2,rfl,rfl⟩) (.inl ⟨3,rfl,rfl⟩)
  have stop023 (no : Loss G H W x {0,2,3}) : False := by
    obtain ⟨P,e⟩ := pose 2
    rw [← e] at no
    exact PathVH05.case023 (laws (t:=[0,2,3]) (o:=2) P no (by decide))
      (.inl ⟨0,rfl,rfl⟩) (.inl ⟨1,rfl,rfl⟩) (.inl ⟨2,rfl,rfl⟩) (.inl ⟨3,rfl,rfl⟩)
  have stop024 (no : Loss G H W x {0,2,4}) : False := by
    obtain ⟨P,e⟩ := pose 2
    rw [← e] at no
    exact PathVH05.case024 (laws (t:=[0,2,4]) (o:=2) P no (by decide))
      (.inl ⟨0,rfl,rfl⟩) (.inl ⟨1,rfl,rfl⟩) (.inl ⟨2,rfl,rfl⟩) (.inl ⟨3,rfl,rfl⟩)
  have stop013 (no : Loss G H W x {0,1,3}) : False := by
    obtain ⟨P,e⟩ := pose 1
    rw [← e] at no
    exact PathVH05.case013 (laws (t:=[0,1,3]) (o:=1) P no (by decide))
      (.inl ⟨0,rfl,rfl⟩) (.inl ⟨1,rfl,rfl⟩) (.inl ⟨2,rfl,rfl⟩) (.inl ⟨3,rfl,rfl⟩)
  have stop012 (no : Loss G H W x {0,1,2}) : False := by
    obtain ⟨P,e⟩ := pose 2
    rw [← e] at no
    exact PathVH05.case012 (laws (t:=[0,1,2]) (o:=2) P no (by decide))
      (.inl ⟨0,rfl,rfl⟩) (.inl ⟨1,rfl,rfl⟩) (.inl ⟨2,rfl,rfl⟩) (.inl ⟨3,rfl,rfl⟩) (crossing mi eq ka P)
  have classify : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
      let U : Finset V := {i,j,k}
      U={0,1,4} ∨
      U={0,2,3} ∨
      U={0,2,4} ∨
      U={0,1,3} ∨
      U={0,1,2} ∨
      U={1,2,3} ∨
      U.image Fin.rev={0,1,4} ∨
      U.image Fin.rev={0,2,3} ∨
      U.image Fin.rev={0,1,3} ∨
      U.image Fin.rev={0,1,2} := by
    decide
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp sc
  have r := reverse h
  rcases classify i j k ij ik jk with e|e|e|e|e|e|e|e|e|e
  · rw [e] at h; exact stop014 h
  · rw [e] at h; exact stop023 h
  · rw [e] at h; exact stop024 h
  · rw [e] at h; exact stop013 h
  · rw [e] at h; exact stop012 h
  · rw [e] at h; exact middle ok mx h
  · rw [e] at r; exact stop014 r
  · rw [e] at r; exact stop023 r
  · rw [e] at r; exact stop013 r
  · rw [e] at r; exact stop012 r

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

set_option maxHeartbeats 2600000 in
theorem path222 (hn : 0<n) (med : n ≤ 2*(high G k).card) (ka : k=22) (ac : A.card=11)
    (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : 8 ≤ (univ.filter fun i => T.degree i=1).card)
    {p D} (h : DataParam79 11 T Fin.castSucc p j D)
    (few : ∀ y, (univ.filter fun i => j i=y).card ≤ 2)
    (three : (univ.image j).card=3) : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  let H := high F k
  obtain ⟨W,ws,ok,x,mx,pose,reserve⟩ := selectTight84 (α:=Fin 6) (by decide : Fintype.card (Fin 6)+5 ≤ 11)
    (by decide) (by decide) (by omega) ac mi.1 ht rfl part (by omega)
  apply tenPatterns mi rfl ka ok mx pose _ three
  intro P y z im xy xz yz
  have r : univ.image (P.a ∘ j) = {x,y,z} := by
    apply coe_injective
    rw [← image_image,coe_image,im];simp
  have xm : x ∈ P.q := by
    have l : x ∈ univ.image (P.a ∘ j) := by simp [r]
    obtain ⟨i,_,e⟩ := mem_image.mp l
    exact e ▸ P.mem (j i)
  have ah (i) := ws (P.ah i)
  apply account mi rfl ka (Q:=P.q) (r:=P.a ∘ j)
    (image_subset_iff.mpr fun i _ => ah i) P.sz.1 (fun i => P.mem _)
    xy xz yz r _ (fun i => low71 P i) (reserve P xm)
  · rintro ⟨b,bi,bm,gift⟩
    exact mi.1.2.2 (graftParam79 ht rfl Fin.castSucc (fun _ => le_rfl) p h.pi h.edges j D
      h.arms h.apart h.sep h.cover P.a b P.ai bi ah
      (fun i => mem_compl.mp (extract82 (bm i)).1) (fun i => (extract82 (bm i)).2) gift)
  intro U
  rw [← image_image,card_image_of_injective _ P.ai]
  exact fibers83 j few U
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
variable {A L X F : Finset (Fin n)}
def charge85 (d e : ℕ) := min 10 d - (4-e)
def bill85 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L X W : Finset (Fin n)) :=
  ∑ y ∈ L, charge85 (degIn G X y) (degIn G W y)

set_option maxHeartbeats 2600000 in
theorem chain85 (s : A ⊆ W) (d : Disjoint X W) :
    bill85 G L (X ∪ A) (W \ A) ≤ bill85 G L X W + bill85 G L A (W \ A) := by
  unfold bill85
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [degIn_union_of_disjoint G (d.mono_right s)]
  have := degIn_sdiff_add G s y
  unfold charge85
  omega

set_option maxHeartbeats 2600000 in
theorem shave85 (ne : H.Nonempty)
    (ok : 3*H.card ≤ bill85 G L H ∅) :
    ∃ X ⊂ H, bill85 G L X (H \ X) ≤ 3*X.card ∧
    3*(H \ X).card ≤ bill85 G L (H \ X) ∅ ∧
    ∀ A ⊂ H \ X, A.Nonempty → 3*A.card < bill85 G L A ((H \ X) \ A) := by
  let P := H.powerset.filter fun X => X ⊂ H ∧ bill85 G L X (H \ X) ≤ 3*X.card
  have nil : (∅ : Finset (Fin n)) ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_ssubset.mpr ne,?_⟩
    simp [bill85,charge85,degIn]
  obtain ⟨X,h,mx⟩ := exists_max_image P card ⟨_,nil⟩
  obtain ⟨_,sub,b⟩ := mem_filter.mp h
  have add (A : Finset (Fin n)) (asub : A ⊆ H \ X) :
      bill85 G L (X ∪ A) (H \ (X ∪ A)) ≤ 3*X.card + bill85 G L A ((H \ X) \ A) := by
    rw [show H \ (X ∪ A)=(H \ X) \ A by ext; simp; tauto]
    exact (chain85 asub sdiff_disjoint.symm).trans (Nat.add_le_add_right b _)
  refine ⟨X,sub,b,?_,?_⟩
  · have e := add _ Subset.rfl
    rw [union_comm,sdiff_union_of_subset sub.1,sdiff_self,sdiff_self] at e
    change bill85 G L H ∅ ≤ 3*X.card + bill85 G L (H \ X) ∅ at e
    have := card_sdiff_add_card_eq_card sub.1
    omega
  intro A s live
  have dis : Disjoint X A := sdiff_disjoint.symm.mono_right s.1
  have u : X ∪ A ⊂ H := by
    refine ⟨union_subset sub.1 (s.1.trans sdiff_subset),fun hyp => s.2 ?_⟩
    intro i hi
    exact (mem_union.mp (hyp (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  by_contra! bad
  have c := add A s.1
  have h := mx (X ∪ A) (mem_filter.mpr ⟨mem_powerset.mpr u.1,u,by
    rw [card_union_of_disjoint dis];omega⟩)
  rw [card_union_of_disjoint dis] at h
  have := card_pos.mpr live
  omega


set_option maxHeartbeats 2600000 in
theorem rowFour (pay : ∀ A ⊂ W, A.Nonempty → 3*A.card < bill85 G L A (W \ A))
    (m : x ∈ W) (ne : 3*W.card ≤ bill85 G L W ∅) : 4 ≤ (row G L W x).card := by
  have sub := singleton_subset_iff.mpr m
  have p : ({x} : Finset _) ⊂ W := by
    refine ⟨sub,fun h => ?_⟩
    have e := Subset.antisymm h sub
    rw [e,card_singleton] at ne
    have z : bill85 G L {x} ∅ = 0 := by
      apply sum_eq_zero
      intro y _
      have l : degIn G {x} y ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      unfold charge85
      rw [show degIn G ∅ y=0 by simp [degIn]]
      omega
    omega
  have b := pay _ p (singleton_nonempty _)
  have e : bill85 G L {x} (W \ {x}) ≤ (row G L W x).card := by
    unfold bill85 row
    rw [show G.neighborFinset x ∩ heavy G L W =
      L.filter fun y => G.Adj y x ∧ 5 ≤ degIn G W y by
        ext; simp [heavy,G.adj_comm];tauto,card_filter]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G sub y
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter, filter_singleton];split <;> simp
    unfold charge85
    by_cases e : G.Adj y x
    · rw [if_pos e] at u
      simp only [e,true_and]; split <;> omega
    · rw [if_neg e] at u
      omega
  rw [card_singleton] at b
  omega


def Cheap (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H W : Finset (Fin n)) (x : Fin n) :=
  price G Hᶜ W x ≤ (420+82*degIn G (H \ W) x)*(n+1)
set_option maxHeartbeats 2600000 in
theorem cheap85 (ne : W.Nonempty)
    (bound : 9*(∑ y ∈ L, min 4 (degIn G W y)) ≤ 36*W.card + 7*∑ x ∈ W, degIn G X x) :
    ∃ x ∈ W, price G L W x ≤ (420+82*degIn G X x)*(n+1) := by
  have e : (∑ x ∈ W, price G L W x) ≤ (105*(n+1))*(∑ y ∈ L, min 4 (degIn G W y)) := by
    unfold price
    simp_rw [shares77]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro y _
    rw [← sum_filter,sum_const,smul_eq_mul,degIn_eq_filter]
    rw [show (W.filter fun x => G.Adj x y)=(W.filter fun x => G.Adj y x) by ext; simp [G.adj_comm]]
    generalize (W.filter fun x => G.Adj y x).card = d
    by_cases lo : d ≤ 4
    · rw [min_eq_right lo,mul_comm (105*(n+1))]
      exact Nat.mul_le_mul_left _ (min_le_right _ _)
    rw [min_eq_left (by omega : 4 ≤ d)]
    rw [show 105*(n+1)*4=420*(n+1) by omega]
    exact (Nat.mul_le_mul_left d (min_le_left _ _)).trans (Nat.mul_div_le (420*(n+1)) d)

  by_contra! bad
  have u := sum_lt_sum_of_nonempty ne bad
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at u
  have h := u.trans_le e
  rw [mul_right_comm 105] at h
  have t : W.card * 420 + 82 * (∑ x ∈ W, degIn G X x) < 105 * (∑ y ∈ L, min 4 (degIn G W y)) :=
    lt_of_mul_lt_mul_right h (Nat.zero_le _)
  omega

variable [DecidableRel T.Adj] {U : Finset (Fin (k+1))}
set_option maxHeartbeats 2600000 in
theorem select85 (ka : k=22) (au : U.card=11)
    (mi : IsCounterexample T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ U ↔ j ∉ U))
    (many : 8 ≤ (univ.filter fun i => T.degree i = 1).card) :
    ∃ W ⊆ H, (∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card) ∧ ∃ x ∈ W, Cheap G H W x := by
  obtain ⟨hn,med,fail⟩ := mi
  rw [← eq] at med
  have e := card_add_card_compl U
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 2*11 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      9*X.card ≤ (∑ y ∈ Hᶜ, min 10 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clipAll77 (by decide : 8 ≤ 11) hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) (by omega) fail s ys
    rwa [au,show Uᶜ.card=11+1 by omega] at z
  have c := cap H Subset.rfl
  simp [degIn] at c
  have base : 3*H.card ≤ bill85 G Hᶜ H ∅ := by
    have e' : (∑ y ∈ Hᶜ, min 10 (degIn G H y)) ≤ bill85 G Hᶜ H ∅ + 4*Hᶜ.card := by
      unfold bill85
      rw [show 4*Hᶜ.card = ∑ _ ∈ Hᶜ,4 by simp [mul_comm],← sum_add_distrib]
      apply sum_le_sum
      intro y _
      unfold charge85
      omega
    unfold degIn at e'
    omega
  obtain ⟨X,xs,pay,f,g⟩ := shave85 (card_pos.mp (by omega)) base

  have h : 7*(∑ y ∈ Hᶜ, min 10 (degIn G X y)) + 9*(∑ y ∈ Hᶜ, min 4 (degIn G (H \ X) y)) ≤
      9*bill85 G Hᶜ X (H \ X) + 36*Hᶜ.card := by
    unfold bill85
    rw [show 36*Hᶜ.card=∑ _ ∈ Hᶜ,(36:ℕ) by simp [mul_comm],mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    unfold charge85
    omega
  have d := cap X xs.1
  rw [sum_degIn_comm G X] at d
  have := card_sdiff_add_card_eq_card xs.1
  refine ⟨_,sdiff_subset,fun i m => rowFour g m f,?_⟩
  unfold Cheap
  rw [Finset.sdiff_sdiff_eq_self xs.1]
  exact cheap85 (sdiff_nonempty.mpr xs.2) (by omega)
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
variable {F : Finset (Fin n)}
set_option maxHeartbeats 2600000 in
theorem priceTable85 (a r c : ℕ) (a8 : 11 ≤ a) (a11 : a ≤ 11) (hr : r ≤ 4) (hc : c ≤ a-6) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 105 ∧ (a-1-c-(if r=4 then 2 else if r=0 then 0 else 1))*p ≤ 420 ∧
    (420+82*c) ≤ (a+2-r)*p ∧ ((420+82*c) < (a+2-r)*p ∨ 3 ≤ r) := by
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  have h : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
  have t : a=11 := by omega
  rcases t with rfl; rcases e with rfl|rfl|rfl|rfl|rfl <;>
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨105,by decide⟩ | omega |
      exact ⟨84,by decide⟩ | exact ⟨70,by decide⟩ | exact ⟨60,by decide⟩ |
      exact ⟨52,by decide⟩ | exact ⟨46,by decide⟩ | exact ⟨42,by decide⟩

set_option maxHeartbeats 2600000 in
theorem later85 (a r c : ℕ) (a8 : 11 ≤ a) (a11 : a ≤ 11) (hr : r ≤ 4) (hc : c ≤ a-6)
    (cheap : price G Hᶜ W x ≤ (420+82*c)*(n+1))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : a+2 ≤ F.card+r)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c+(if r=4 then 2 else if r=0 then 0 else 1) ≤ a-1)
    (xc : x ∈ W) (total : a+2 ≤ degIn G Hᶜ x) : False := by
  obtain ⟨p,hp,p1,p2,p4,p3⟩ := priceTable85 a r c a8 a11 hr hc
  let val := fun y => min (420*(n+1)/degIn G W y) (105*(n+1))
  have b : F.card*(p*(n+1)) ≤ ∑ y ∈ F, val y := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y hy
    refine le_min ((Nat.le_div_iff_mul_le (pos y hy)).mpr ?_) (Nat.mul_le_mul_right _ p1)
    have h := cap y hy
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right p
      (show degIn G W y ≤ a-1-c-(if r=4 then 2 else if r=0 then 0 else 1) by omega)).trans p2)
  have base := p4.trans (Nat.mul_le_mul_right p (show a+2-r ≤ F.card by omega))
  have lo : (420+82*c)*(n+1) ≤ ∑ y ∈ F, val y := by
    exact (Nat.mul_le_mul_right (n+1) base).trans (by rw [mul_assoc]; exact b)
  have inc : (∑ y ∈ F, val y) ≤ price G Hᶜ W x := sum_le_sum_of_subset sub
  rcases p3 with k|rr
  · have g := Nat.mul_le_mul_right p (show a+2-r ≤ F.card by omega)
    have z := Nat.mul_lt_mul_of_pos_right (k.trans_le g) (show 0 < n+1 by omega)
    rw [mul_assoc F.card] at z
    exact z.not_ge (b.trans (inc.trans cheap))
  obtain ⟨y,ym,no⟩ : ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F := by
    by_contra! cover
    have lb := total.trans (card_le_card cover)
    have strict := Nat.mul_lt_mul_of_pos_right (show a+2-r < F.card by omega) (show 0<p by omega)
    have z := Nat.mul_lt_mul_of_pos_right (p4.trans_lt strict) (show 0<n+1 by omega)
    rw [mul_assoc F.card] at z
    exact z.not_ge (b.trans (inc.trans cheap))
  have s : insert y F ⊆ G.neighborFinset x ∩ Hᶜ := insert_subset ym sub
  have h : ∑ i ∈ insert y F, val i ≤ price G Hᶜ W x := sum_le_sum_of_subset s
  rw [sum_insert no] at h
  have u : degIn G W y ≤ n := by
    simpa [degIn] using card_le_univ (G.neighborFinset y ∩ W)
  have present : 0 < degIn G W y := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm,xc⟩⟩
  have p0 : 1 ≤ val y := le_min ((Nat.le_div_iff_mul_le (by omega : 0 < degIn G W y)).mpr
    (by omega)) (by omega)
  omega
set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 2600000 in
theorem forkDonor85 {a : ℕ} (a8 : 11 ≤ a) (a11 : a ≤ 11) {α : Type} [Fintype α] (sz : Fintype.card α+5 ≤ a)
    (P : Fork78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 2*a ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ (420+82*degIn G (H \ W) x)*(n+1))
     :
    Joint70 G H P.q (fun _ : α => x) (links78 G H P.a) := by
  let M := links78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun _ _ a => linkLow78 a
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',link78 P i⟩)
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+Fintype.card α at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+(a-6) := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ a-6 := by omega
  have out (u v : Fin n) (t : Offer57 G H P.q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ P.q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ P.q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [P.sz.1] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (P.sub l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : a+2 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have xc : x ∈ W := P.sub mx
  have total : a+2 ≤ degIn G Hᶜ x := by
    have := LKS.Nine.splitDegree G H x
    omega
  refine later85 (G := G) (H := H) (W := W) (x := x) a J.card A.card a8 a11
    (by simpa using card_le_univ J) (by omega) cheap fsub fc ?_ ?_ xc total
  · intro u hu
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fsub hu)).1).symm,xc⟩⟩
  intro u hu
  obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
  have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
  have o := omit78 P J m (fun t => ub (mem_union_left _ t))
  have inc : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ P.q) ∪ (E ∩ W) := by
    intro v h
    obtain ⟨vu,vw⟩ := mem_inter.mp h
    by_cases vq : v ∈ P.q
    · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
    refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
    by_contra vz
    exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
      fun z => mem_compl.mp m (ws (P.sub z)),ws vw,vq,.inr
      ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
  have a : degIn G W u ≤ degIn G P.q u+(E ∩ W).card :=
    (card_le_card inc).trans (card_union_le _ _)
  have := card_sdiff_add_card_inter E W
  have := card_le_card ax
  omega
set_option maxHeartbeats 2600000 in
theorem fourCheap85 (c : ℕ) (hc : c ≤ 5)
    (cheap : price G Hᶜ W x ≤ (420+82*c)*(n+1))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : 9 ≤ F.card)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c ≤ 9)
    (outside : ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F ∧ 1 ≤ degIn G W y) :

    4 ≤ (F.filter fun y => 9 ≤ degIn G W y+c).card := by
  let val := fun y => min (420*(n+1)/degIn G W y) (105*(n+1))
  obtain ⟨y,m,o,h⟩ := outside
  have u : degIn G W y ≤ n := by
    simpa [degIn] using card_le_univ (G.neighborFinset y ∩ W)
  have p0 : 1 ≤ val y := le_min ((Nat.le_div_iff_mul_le h).mpr (by omega)) (by omega)
  have le : ∑ i ∈ insert y F, val i ≤ price G Hᶜ W x :=
    sum_le_sum_of_subset (insert_subset m sub)
  rw [sum_insert o] at le
  have bound (A : Finset (Fin n)) (sa : A ⊆ F) (p : ℕ) (pc : p ≤ 105)
      (ok : ∀ i ∈ A, degIn G W i*p ≤ 420) : A.card*(p*(n+1)) ≤ ∑ i ∈ A, val i := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i mi
    refine le_min ((Nat.le_div_iff_mul_le (pos i (sa mi))).mpr ?_) (Nat.mul_le_mul_right _ pc)
    rw [mul_comm,← mul_assoc]
    exact Nat.mul_le_mul_right _ (ok i mi)

  let U := F.filter fun y => 9 ≤ degIn G W y+c
  by_contra! bad
  change U.card < 4 at bad
  have us : U ⊆ F := filter_subset _ _
  have r : 6 ≤ (F \ U).card := by rw [card_sdiff_of_subset us]; omega
  have strict (i) (m : i ∈ F \ U) : degIn G W i+c < 9 :=
    lt_of_not_ge fun t => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,t⟩)
  have extra (p q : ℕ) (h : p ≤ 105) (l : p+q ≤ 105)
      (t : ∀ i ∈ F, degIn G W i*p ≤ 420)
      (v : ∀ i ∈ F \ U, degIn G W i*(p+q) ≤ 420) :
      (9*p+6*q)*(n+1) ≤ ∑ i ∈ F, val i := by
    have b := Nat.add_le_add (bound _ sdiff_subset (p+q) l v) (bound _ us p h (fun i m => t i (us m)))
    rw [sum_sdiff us,← mul_assoc,← mul_assoc,← add_mul] at b
    apply le_trans _ b
    apply Nat.mul_le_mul_right
    rw [mul_add,add_right_comm,←add_mul,card_sdiff_add_card_eq_card us]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ large) (Nat.mul_le_mul_right _ r)
  rcases (by omega : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5) with rfl|rfl|rfl|rfl|rfl|rfl
  · have := extra 46 6 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  · have := extra 52 8 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  · have := extra 60 10 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  · have := extra 70 14 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  · have := extra 84 21 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
  · have := extra 105 0 (by decide) (by decide) (fun i m => by have := cap i m;omega) (fun i m => by have := strict i m;omega)
    omega
variable (P : Hub78 G H W)
set_option maxHeartbeats 5000000 in
set_option maxHeartbeats 2600000 in
theorem hubFail85 (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 22 ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ (420+82*degIn G (H \ W) x)*(n+1))
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 6 => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 4 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H P.q x v)
  by_contra! bad
  change Z.card+B.card < J.card+6 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+5 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 5 := by omega
  have out (u v : Fin n) (t : Offer57 G H P.q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ P.q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ P.q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [P.sz] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (P.sub l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 13 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have xc : x ∈ W := P.sub mx
  have pos (u) (hu : u ∈ F) : 1 ≤ degIn G W u :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (fsub hu)).1).symm,xc⟩⟩
  have per (u) (hu : u ∈ F) : degIn G W u ≤ degIn G P.q u+(E ∩ W).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ P.q) ∪ (E ∩ W) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ P.q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (P.sub z)),ws vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have cap (u) (hu : u ∈ F) : degIn G W u+A.card+(if J.card=0 then 0 else 1) ≤ 10 := by
    obtain ⟨l,t⟩ := per u hu
    have := hubMiss78 P (mem_inter.mp (fsub hu)).2 J t
    omega
  have full (h : J.card=4) : J=univ := eq_univ_of_card J (by rw [h];decide)
  have outside (h : J.card=4) : ∃ u ∈ G.neighborFinset x ∩ Hᶜ, u ∉ F ∧ 1 ≤ degIn G W u := by
    obtain ⟨i,_,e⟩ := mem_image.mp mx
    obtain ⟨j,ad⟩ : ∃ j, G.Adj (P.c j) x := by
      rw [←e]
      cases i using Fin.cases with
      | zero => exact ⟨0,(P.ed 0).1⟩
      | succ j => exact ⟨j,(P.ed j).2⟩
    have oc : P.c j ∉ F := fun t => (per _ t).2 (mem_biUnion.mpr
      ⟨j,by rw [full h];exact mem_univ _,ray78 P j⟩)
    exact ⟨P.c j,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad.symm,mem_compl.mpr (P.cl _)⟩,
      oc,card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad,xc⟩⟩⟩

  have jc : J.card=4 := by
    have sz : J.card ≤ 4 := by simpa using card_le_univ J
    by_contra no
    exact later85 (G:=G) (H:=H) (W:=W) (x:=x) 11 J.card A.card (by decide) (by decide)
      sz (by omega) cheap fsub fc pos (fun u m => by have := cap u m; rw [if_neg no];omega) xc (by have := LKS.Nine.splitDegree G H x;omega)
  have rigid := fourCheap85 A.card (by omega) cheap fsub (by omega) pos
    (fun u m => by have := cap u m; rw [jc] at this;norm_num at this;omega) (outside jc)
  let U := F.filter fun y => 9 ≤ degIn G W y + A.card
  have us : U ⊆ F := filter_subset _ _
  have all := full jc
  have see (u) (um : u ∈ U) : 4 ≤ degIn G P.q u ∧ 5 ≤ E.card := by
    have l := (per u (us um)).1
    have g := (mem_filter.mp um).2
    have := hubMiss78 P (mem_inter.mp (fsub (us um))).2 J (per u (us um)).2
    rw [jc] at this
    norm_num at this
    omega
  apply goal
  refine ⟨U,us.trans (fsub.trans inter_subset_right),rigid,?_,?_⟩
  · intro u um
    have hu := us um
    have no := (per u hu).2
    have high4 : 4 ≤ (G.neighborFinset u ∩ P.q).card := (see u um).1
    have m := (mem_inter.mp (fsub hu)).2
    have n0 : ¬G.Adj u (P.a 0) := by
      intro ad
      have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
        intro v vm
        obtain ⟨va,vq⟩ := mem_inter.mp vm
        obtain ⟨i,_,rfl⟩ := mem_image.mp vq
        cases i using Fin.cases with
        | zero => simp
        | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,by simp [all],
            mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
      have := card_le_card ss
      rw [card_singleton] at this
      omega
    have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
      mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
    have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
    have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
    refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
    apply inter_subset_left (s₂ := P.q)
    rw [same]
    exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
  have sub : univ.biUnion (rays78 G H P.a) ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < U.card from lt_of_lt_of_le (by decide : 0 < 4) rigid)
  have := (see u m).2
  exact (card_le_card sub).trans (by omega)

set_option maxHeartbeats 2600000 in
theorem starDonor85 (P : Hub78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (hi : 22 ≤ G.degree x) (cheap : price G Hᶜ W x ≤ (420+82*degIn G (H \ W) x)*(n+1))
    :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      Joint70 G H R.q (fun _ : Fin 6 => x) (rays78 G H R.a) := by
  by_cases old : Joint70 G H P.q (fun _ : Fin 6 => x) (rays78 G H P.a)
  · exact ⟨P,rfl,away,old⟩
  obtain ⟨F,l,c,t,_⟩ := hubFail85 P ws mx hi cheap old
  obtain ⟨R,e,d,b⟩ := turnTen82 P l c t x
  refine ⟨R,e,d,?_⟩
  by_contra bad
  obtain ⟨_,_,_,_,small⟩ := hubFail85 R ws (e.symm ▸ mx) hi cheap bad
  omega
end LKS.Round85


namespace LKS.Round85

def rate (h m : ℕ) : ℕ :=
  if h ≤ 8 then (7*(10000+1590*min 5 (8-m))+59)/60
  else if h=9 then (10000+1590*min 5 (9-m)+9)/10
  else if h=10 then (10000+1590*min 5 (10-m)+12)/13
  else 0

def tax (m : ℕ) := (10000+1590*(8-m)+10)/11

def quota (h b : ℕ) := if h < 8 then b else if h=8 then min b 3 else 0

set_option maxHeartbeats 12000000 in
theorem prices (h m c : ℕ) (hc : c ≤ 5) (mh : m ≤ h) :
    (h ≤ 8 → m+c ≤ 8 → 7*(10000+1590*c) ≤ 60*rate h m) ∧
    (h ≤ 9 → m+c ≤ 9 → 10000+1590*c ≤ 10*rate h m) ∧
    (h ≤ 10 → m+c ≤ 10 → 10000+1590*c ≤ 13*rate h m) := by
  unfold rate
  split_ifs <;> omega

set_option maxHeartbeats 12000000 in
theorem ticket (w b i : ℕ) :
    let m := w+b
    let h := m+i
    w*rate h m + quota h b*tax m + 1590*min 10 i + 1490*min 10 h ≤
      9925+1490*9+1435*charge85 i w := by
  dsimp only
  by_cases h : 10 < w+b+i
  · have e : rate (w+b+i) (w+b)=0 := by unfold rate;split_ifs <;> omega
    have q : quota (w+b+i) b=0 := by unfold quota;split_ifs <;> omega
    rw [e,q,mul_zero,zero_mul]
    unfold charge85
    omega
  have all : ∀ x y z : Fin 11,
      x.val *rate (x.val+y.val+z.val) (x.val+y.val) +
      quota (x.val+y.val+z.val) y.val*tax (x.val+y.val) + 1590*min 10 z.val +
      1490*min 10 (x.val+y.val+z.val) ≤ 9925+1490*9+1435*charge85 z.val x.val := by
    set_option maxRecDepth 8000 in decide +kernel
  exact all ⟨w,by omega⟩ ⟨b,by omega⟩ ⟨i,by omega⟩
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
abbrev Label (n : ℕ) := Fin n → Finset (Fin n)
variable {g : Label n}
def mark (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (g : Label n) (u y : Fin n) :=
  G.Adj u y ∧ zone62 G H y ⊆ g u
noncomputable def debits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) (y : Fin n) :=
  B.filter (fun u => mark G H g u y)
structure Book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (g : Label n) : Prop where
  sub : B ⊆ H
  labels : ∀ u ∈ B, u ∈ shut70 G H (g u) ∧ (g u).card ≤ 8 ∧
    11 ≤ (Hᶜ.filter (mark G H g u)).card
  lim : ∀ y ∈ Hᶜ, degIn G H y=8 → (debits G H B g y).card ≤ 3

set_option maxHeartbeats 3800000 in
theorem book (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) :
    ∃ B g, Book G H B g ∧
      ∀ R ⊆ H, R.card ≤ 8 → (shut70 G H R).card ≤ 4 →
        ∀ u ∈ shut70 G H R \ B, 11 ≤ (low G H u ∩ trap70 G H R).card →
          R.card=8 ∧ (shut70 G H R \ B).card ≤ 1 := by
  let S := H.powerset.filter fun B => ∃ g, Book G H B g
  have nil : ∅ ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => ∅,empty_subset _,by simp,?_⟩
    simp [debits]
  obtain ⟨B,m,maxi⟩ := exists_max_image S card ⟨_,nil⟩
  obtain ⟨_,g,bk⟩ := mem_filter.mp m
  refine ⟨B,g,bk,?_⟩
  intro R rh rc sc u um many
  obtain ⟨ur,out⟩ := mem_sdiff.mp um
  by_contra bad
  let g' := update g u R
  have sub : insert u B ⊆ H := insert_subset (rh (mem_filter.mp ur).1) bk.sub
  have nb : Book G H (insert u B) g' := by
    refine ⟨sub,?_,?_⟩
    · intro v vm
      by_cases e : v=u
      · subst v
        have e : g' u=R := update_self ..
        rw [e]
        refine ⟨ur,rc,many.trans (card_le_card ?_)⟩
        intro y ym
        obtain ⟨l,t⟩ := mem_inter.mp ym
        exact mem_filter.mpr ⟨(zone69.mp l).2,(zone69.mp l).1,e.symm ▸ (mem_filter.mp t).2⟩
      have o := bk.labels v ((mem_insert.mp vm).resolve_left e)
      have ee : mark G H g' v=mark G H g v := by ext; simp [mark,g',e]
      rw [ee,show g' v=g v from update_of_ne e ..]
      exact o
    intro y yl size
    have s : debits G H (insert u B) g' y ⊆ insert u (debits G H B g y) := by
      intro i h
      obtain ⟨im,aa⟩ := mem_filter.mp h
      by_cases ne : i=u
      · exact mem_insert.mpr (.inl ne)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp im).resolve_left ne,aa.1,
        by simpa [g',ne] using aa.2⟩)
    by_cases mu : u ∈ debits G H (insert u B) g' y
    · have a := (mem_filter.mp mu).2.2
      rw [show g' u=R from update_self ..] at a
      change (zone62 G H y).card=8 at size
      have eq := eq_of_subset_of_card_le a (by omega)
      have few : debits G H B g y ⊆ shut70 G H R ∩ B := by
        intro i h
        obtain ⟨im,_,ih⟩ := mem_filter.mp h
        obtain ⟨l,k,_⟩ := bk.labels i im
        have t := eq_of_subset_of_card_le ih (by omega)
        rw [←t,eq] at l
        exact mem_inter.mpr ⟨l,im⟩
      have t := card_sdiff_add_card_inter (shut70 G H R) B
      have l := card_le_card few
      have j := (card_le_card s).trans (card_insert_le ..)
      rw [eq] at size
      omega
    exact (card_le_card (show debits G H (insert u B) g' y ⊆ debits G H B g y from
      fun i im => (mem_insert.mp (s im)).resolve_left (fun e => mu (e ▸ im)))).trans (bk.lim y yl size)
  have l := maxi (insert u B) (mem_filter.mpr ⟨mem_powerset.mpr sub,g',nb⟩)
  rw [card_insert_of_notMem out] at l
  omega
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
variable {g : Label n}
def Pay (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H U : Finset (Fin n)) (x : Fin n) :=
  (∑ y ∈ G.neighborFinset x ∩ Hᶜ, rate (degIn G H y) (degIn G U y)) <
    10000+1590*degIn G (H \ U) x

set_option maxHeartbeats 3800000 in
theorem budgetB (bk : Book G H B g) (xx : X ⊆ H) :
    10000*B.card+1590*(∑ u ∈ B, degIn G X u) ≤
      ∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y) := by
  let A (u : Fin n) := Hᶜ.filter (mark G H g u)
  let t (y : Fin n) := tax (degIn G (H \ X) y)
  have each (u) (m : u ∈ B) : 10000+1590*degIn G X u ≤ ∑ y ∈ A u, t y := by
    obtain ⟨sh,sz,l⟩ := bk.labels u m
    have count : (A u).card*(10000+1590*degIn G X u) ≤ (∑ y ∈ A u, 11*t y) := by
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro y ym
      have q := (mem_filter.mp ym).2.2
      have s : zone62 G (H \ X) y ⊆ g u := (inter_subset_inter (Subset.refl _) sdiff_subset).trans q
      have r : zone62 G X u ⊆ g u := (inter_subset_inter (Subset.refl _) xx).trans (mem_filter.mp sh).2
      have d : Disjoint (zone62 G (H \ X) y) (zone62 G X u) :=
        sdiff_disjoint.mono inter_subset_right inter_subset_right
      have p := card_le_card (union_subset s r)
      rw [card_union_of_disjoint d] at p
      change degIn G (H \ X) y + degIn G X u ≤ _ at p
      unfold t tax
      omega
    rw [← mul_sum] at count
    have b := (Nat.mul_le_mul_right _ l).trans count
    exact Nat.le_of_mul_le_mul_left b (by decide)
  have e := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm B.card,← mul_sum] at e
  apply e.trans
  unfold A
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y yl
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  change (debits G H B g y).card ≤ _
  have q : debits G H B g y ⊆ G.neighborFinset y ∩ B := by
    intro u um
    obtain ⟨m,h,_⟩ := mem_filter.mp um
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,m⟩
  have l : (debits G H B g y).card ≤ degIn G B y := card_le_card q
  unfold quota
  split
  · exact l
  split
  · next h => exact le_min l (bk.lim y yl h)
  apply le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u um
  obtain ⟨m,_,p⟩ := mem_filter.mp um
  have h : degIn G H y ≤ 8 := (card_le_card p).trans (bk.labels u m).2.1
  omega

set_option maxHeartbeats 3800000 in
theorem pay85 (bk : Book G H B g) (xs : X ⊆ H \ B) (wh : W=(H \ B) \ X)
    (hp : 0<H.card) (med : Hᶜ.card ≤ H.card) (bill : bill85 G Hᶜ X W ≤ 3*X.card)
    (cap : 9*X.card ≤ (∑ y ∈ Hᶜ, min 10 (degIn G X y)) + ∑ u ∈ X, degIn G (H \ X) u)
    (full : 9*H.card ≤ ∑ y ∈ Hᶜ, min 10 (degIn G H y)) :
    ∃ x ∈ W, Pay G H (H \ X) x := by
  have xx := xs.trans sdiff_subset
  have base := budgetB bk xx
  have wb : W ∪ B=H \ X := by
    ext i
    rw [wh]
    simp only [mem_union,mem_sdiff]
    have p := @xs i
    have b := @bk.sub i
    simp only [mem_sdiff] at p
    tauto
  have dw : Disjoint W B := wh.symm ▸ sdiff_disjoint.mono_left sdiff_subset
  have e (y) : degIn G W y+degIn G B y=degIn G (H \ X) y := by
    rw [← degIn_union_of_disjoint G dw,wb]
  have colsum :
      (∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y)) +
      (∑ y ∈ Hᶜ, quota (degIn G H y) (degIn G B y) * tax (degIn G (H \ X) y)) +
      1590*(∑ y ∈ Hᶜ, min 10 (degIn G X y)) + 1490*(∑ y ∈ Hᶜ, min 10 (degIn G H y)) ≤
      (9925+1490*9)*Hᶜ.card+1435*bill85 G Hᶜ X W := by
    unfold bill85
    rw [show (9925+1490*9)*Hᶜ.card=∑ _ ∈ Hᶜ,(9925+1490*9:ℕ) by simp [mul_comm],
      mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have z := ticket (degIn G W y) (degIn G B y) (degIn G X y)
    dsimp only at z
    rwa [e,degIn_sdiff_add G xx] at z
  by_contra! no
  have score : 10000*W.card+1590*(∑ u ∈ W, degIn G X u) ≤
      ∑ y ∈ Hᶜ, degIn G W y * rate (degIn G H y) (degIn G (H \ X) y) := by
    unfold Pay at no
    rw [Finset.sdiff_sdiff_eq_self xx] at no
    push Not at no
    have l := sum_le_sum no
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm W.card,← mul_sum] at l
    apply l.trans
    have a (u) : G.neighborFinset u ∩ Hᶜ=Hᶜ.filter fun y => G.Adj y u := by
      ext; simp [G.adj_comm,and_comm]
    simp_rw [a,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    simp only [← sum_filter,sum_const,smul_eq_mul,degIn_eq_filter,le_refl]
  have q := card_sdiff_add_card_eq_card xx
  rw [← wb,card_union_of_disjoint dw] at q
  rw [sum_degIn_comm G X,← wb,sum_union dw] at cap
  omega

end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}

set_option maxHeartbeats 3800000 in
theorem failGift (ws : W ⊆ H) (qs : Q ⊆ W) (qc : Q.card=5) (mx : x ∈ Q) (hi : 22 ≤ G.degree x)
    (cheap : Pay G H W x) (M : I → Finset (Fin n)) (mh : ∀ i, M i ⊆ Hᶜ)
    (hall : ∀ J : Finset I, J.card ≤ (J.biUnion M).card)
    (miss : ∀ u ∈ Hᶜ, ∀ J : Finset I, u ∉ J.biUnion M → degIn G Q u + (if J.card=0 then 0 else 1) ≤ 5)
    (bad0 : ¬Joint70 G H Q (fun _ : Fin 6 => x) M) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, y ∈ G.neighborFinset x ∧ y ∉ univ.biUnion M ∧ 4 ≤ degIn G Q y) ∧
      (univ.biUnion M).card ≤ 4 := by
  by_contra goal
  apply bad0
  refine (single70 M mh).mpr ⟨hall,?_⟩
  intro J Z
  let B := J.biUnion M ∪ ((univ \ Z).biUnion fun v => first70 G H Q x v)
  by_contra! bad
  change Z.card+B.card < J.card+6 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+5 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 5 := by omega
  have out (u v : Fin n) (t : Offer57 G H Q x u v) (m : v ∉ Z) : u ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  have box : zone62 G H x ⊆ Q ∪ E := by
    intro u hu
    obtain ⟨ad,h⟩ := zone69.mp hu
    by_cases o : u ∈ Q
    · exact mem_union_left _ o
    refine mem_union_right _ (mem_union.mpr (or_iff_not_imp_left.mpr fun no => ?_))
    exact mem_inter.mpr ⟨out u u ⟨ad,o,h,o,.inl rfl⟩ no,h⟩
  have q := (grp69 _ (mem_union_left E mx) box).trans (card_union_le _ _)
  rw [qc] at q
  let A := G.neighborFinset x ∩ (H \ W)
  have ax : A ⊆ E \ W := by
    intro u h
    obtain ⟨t,d⟩ := mem_inter.mp h
    obtain ⟨hh,o⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨(mem_union.mp (box (mem_inter.mpr ⟨t,hh⟩))).resolve_left
      (fun l => o (qs l)),o⟩
  have ext := (card_le_card ax).trans (card_le_card sdiff_subset)
  let F := (G.neighborFinset x ∩ Hᶜ) \ D
  have fsub : F ⊆ G.neighborFinset x ∩ Hᶜ := sdiff_subset
  have fc : 13 ≤ F.card+J.card := by
    have h : F.card+D.card ≥ degIn G Hᶜ x := by
      unfold F degIn
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have := LKS.Nine.splitDegree G H x
    omega
  have per (U : Finset (Fin n)) (us : U ⊆ H) (u) (hu : u ∈ F) : degIn G U u ≤ degIn G Q u+(E ∩ U).card ∧
      u ∉ J.biUnion M := by
    obtain ⟨l,m⟩ := mem_inter.mp (fsub hu)
    have ub : u ∉ B := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨h,m⟩)
    have inc : G.neighborFinset u ∩ U ⊆ (G.neighborFinset u ∩ Q) ∪ (E ∩ U) := by
      intro v h
      obtain ⟨vu,vw⟩ := mem_inter.mp h
      by_cases vq : v ∈ Q
      · exact mem_union_left _ (mem_inter.mpr ⟨vu,vq⟩)
      refine mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_,vw⟩)
      by_contra vz
      exact ub (out u v ⟨(G.mem_neighborFinset _ _).mp l,
        fun z => mem_compl.mp m (ws (qs z)),us vw,vq,.inr
        ⟨mem_compl.mp m,(G.mem_neighborFinset _ _).mp vu⟩⟩ vz)
    exact ⟨(card_le_card inc).trans (card_union_le _ _),fun t => ub (mem_union_left _ t)⟩

  let K := 10000+1590*A.card
  let t (y : Fin n) := rate (degIn G H y) (degIn G W y)
  have spent : (∑ y ∈ F, t y) < K := lt_of_le_of_lt (sum_le_sum_of_subset fsub) cheap
  have ew := card_sdiff_add_card_inter E W
  have aw := card_le_card ax
  have sm : J.card ≤ 4 := card_le_univ _
  have both (y) (ym : y ∈ F) :
      degIn G H y ≤ degIn G Q y+E.card ∧ degIn G W y+A.card ≤ degIn G Q y+E.card ∧
      y ∉ J.biUnion M ∧ degIn G Q y + (if J.card=0 then 0 else 1) ≤ 5 := by
    obtain ⟨l,u⟩ := per W ws y ym
    have p := (per H Subset.rfl y ym).1
    have e := card_le_card (inter_subset_left (s₁:=E) (s₂:=H))
    exact ⟨by omega,by omega,u,miss y (mem_inter.mp (fsub ym)).2 J u⟩
  have cost (y : Fin n) := prices (degIn G H y) (degIn G W y) A.card (by omega)
    (card_le_card (inter_subset_inter (Subset.refl _) ws))
  have kp : 0<K := by unfold K;omega
  have stop (d : ℕ) (dc : d ≤ F.card) (ok : ∀ y ∈ F, K ≤ d*t y) : False := by
    have z := sum_le_sum ok
    rw [sum_const,smul_eq_mul,← mul_sum] at z
    exact spent.not_ge (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ dc).trans z)
      (by by_contra! e; obtain ⟨y,ym⟩ := card_pos.mp (show 0<F.card by omega);have := ok y ym;rw [show d=0 by omega,zero_mul] at this;omega))
  have nz : J.card ≠ 0 := by
    intro e
    apply stop 13 (by omega)
    intro y m
    obtain ⟨a,b,_,u⟩ := both y m
    exact (cost y).2.2 (by split_ifs at u; omega) (by split_ifs at u; omega)
  have ten (y) (m : y ∈ F) : K ≤ 10*t y := by
    obtain ⟨a,b,_,u⟩ := both y m
    rw [if_neg nz] at u
    exact (cost y).2.1 (by omega) (by omega)
  have jc : J.card=4 := by by_contra e;exact stop 10 (by omega) ten
  have all : J=univ := eq_univ_of_card J (by rw [jc];decide)
  let V := F.filter fun y => 9 ≤ degIn G H y ∨ 9 ≤ degIn G W y+A.card
  have vs : V ⊆ F := filter_subset _ _
  have big : 4 ≤ V.card := by
    by_contra! small
    have a : ∀ y ∈ F \ V, 7*K ≤ 60*t y := by
      intro y ym
      have g : ¬(9 ≤ degIn G H y ∨ 9 ≤ degIn G W y+A.card) :=
        fun e => (mem_sdiff.mp ym).2 (mem_filter.mpr ⟨(mem_sdiff.mp ym).1,e⟩)
      exact (cost y).1 (by omega) (by omega)
    have b := sum_le_sum a
    have c := sum_le_sum (s:=V) (fun y m => ten y (vs m))
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm] at b
    rw [sum_const,smul_eq_mul,← mul_sum] at c
    have d := sum_sdiff (f:=t) vs
    have l := Nat.mul_le_mul_right K (show 60 ≤ 7*(F \ V).card+6*V.card by
      rw [card_sdiff_of_subset vs];omega)
    rw [add_mul,mul_assoc,mul_assoc] at l
    omega
  have see (u) (m : u ∈ V) : 4 ≤ degIn G Q u ∧ 5 ≤ E.card := by
    obtain ⟨a,b,_,l⟩ := both u (vs m)
    rw [if_neg nz] at l
    have := (mem_filter.mp m).2
    omega
  apply goal
  refine ⟨V,vs.trans (fsub.trans inter_subset_right),big,?_,?_⟩
  · intro u m
    exact ⟨(mem_inter.mp (fsub (vs m))).1,all ▸ (both u (vs m)).2.2.1,(see u m).1⟩
  have sub : univ.biUnion M ⊆ D := by
    intro u m
    obtain ⟨i,t,l⟩ := mem_biUnion.mp m
    exact mem_inter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,all.symm ▸ t,l⟩),mh i l⟩
  obtain ⟨u,m⟩ := card_pos.mp (show 0 < V.card by omega)
  have := (see u m).2
  exact (card_le_card sub).trans (by omega)
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
variable {L : I → V}

set_option maxHeartbeats 3800000 in
theorem fringe (s : shape79 L) (S : Finset V) (ne : S.Nonempty) (small : S.card ≤ 4) :
    ∃ i : I, ∃ u ∈ S, ∃ v ∉ S, (u=L i ∧ v=i.succ) ∨ (v=L i ∧ u=i.succ) := by
  by_contra! no
  have step (i : I) : L i ∈ S ↔ i.succ ∈ S := by
    exact ⟨fun h => by_contra fun o => (no i _ h _ o).1 rfl rfl,
      fun h => by_contra fun o => (no i _ h _ o).2 rfl rfl⟩
  have same (x : V) : x ∈ S ↔ (0 : V) ∈ S := by
    induction x using WellFounded.induction (measure (fun i : V => i.val)).wf with
    | h u ih =>
      cases u using Fin.cases with
      | zero => rfl
      | succ i => exact (step i).symm.trans (ih (L i) (depth79 s i))
  obtain ⟨u,m⟩ := ne
  have e := eq_univ_of_forall (s:=S) (fun v => (same v).mpr ((same u).mp m))
  rw [e] at small
  exact (by decide : ¬ (univ : Finset V).card ≤ 4) small

set_option maxHeartbeats 3800000 in
theorem place (s : shape79 L) (rows : ∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card)
    (xm : x ∈ W) (o : V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ W) ∧ a o=x ∧
      ∃ b : I → Fin n, Injective b ∧ ∀ i, b i ∈ lists80 G H a L i := by
  have go (d : ℕ) (dc : d ≤ 4) :
      ∃ (S : Finset V) (J : Finset I) (a : V → Fin n) (b : I → Fin n),
      S.card=d+1 ∧ J.card=d ∧ o ∈ S ∧ a o=x ∧ Set.InjOn a S ∧ Set.InjOn b J ∧
      (∀ i ∈ S, a i ∈ W) ∧ ∀ i ∈ J, L i ∈ S ∧ i.succ ∈ S ∧ b i ∈ lists80 G H a L i := by
    induction d with
    | zero =>
      refine ⟨{o},∅,fun _ => x,fun _ => x,?_⟩
      simp [xm]
    | succ d ih =>
      obtain ⟨S,J,a,b,sc,jc,om,ax,ai,bi,am,bm⟩ := ih (by omega)
      obtain ⟨i,u,um,v,vo,uv⟩ := fringe s S ⟨o,om⟩ (by omega)
      have io : i ∉ J := by
        intro m
        rcases uv with ⟨_,rfl⟩|⟨rfl,_⟩
        · exact vo (bm i m).2.1
        exact vo (bm i m).1
      obtain ⟨p,pm,po⟩ := avoid77 (show (J.image b).card < (row G Hᶜ W (a u)).card from
        lt_of_le_of_lt card_image_le (lt_of_lt_of_le (by omega) (rows _ (am _ um))))
      obtain ⟨q,qm,pq,qo⟩ := fresh78 pm (show (S.image a).card ≤ 4 from card_image_le.trans (by omega))
      let f := update a v q
      let g := update b i p
      have fe (l) (m : l ∈ S) : f l=a l := update_of_ne (fun h : l=v => vo (h ▸ m)) ..
      have ge (l) (m : l ∈ J) : g l=b l := update_of_ne (fun h : l=i => io (h ▸ m)) ..
      have fi : f v=q := update_self ..
      have gi : g i=p := update_self ..
      refine ⟨insert v S,insert i J,f,g,by rw [card_insert_of_notMem vo,sc],by rw [card_insert_of_notMem io,jc],
        mem_insert_of_mem om,(fe o om).trans ax,?_,?_,?_,?_⟩
      · intro l lm r rm e
        rcases mem_insert.mp lm with h|h <;> rcases mem_insert.mp rm with t|t
        · exact h.trans t.symm
        · rw [h,fi,fe _ t] at e; exact (qo (e.symm ▸ mem_image_of_mem a t)).elim
        · rw [t,fi,fe _ h] at e; exact (qo (e ▸ mem_image_of_mem a h)).elim
        rw [fe _ h,fe _ t] at e;exact ai h t e
      · intro l lm r rm e
        rcases mem_insert.mp lm with h|h <;> rcases mem_insert.mp rm with t|t
        · exact h.trans t.symm
        · rw [h,gi,ge _ t] at e; exact (po (e.symm ▸ mem_image_of_mem b t)).elim
        · rw [t,gi,ge _ h] at e; exact (po (e ▸ mem_image_of_mem b h)).elim
        rw [ge _ h,ge _ t] at e;exact bi h t e
      · intro l lm
        rcases mem_insert.mp lm with rfl|h
        · rwa [fi]
        rw [fe _ h]; exact am _ h
      intro j jm
      rcases mem_insert.mp jm with h|h
      · rw [h,gi]
        have t : u ∈ insert v S := mem_insert_of_mem um
        have l : v ∈ insert v S := mem_insert_self ..
        refine ⟨by grind,by grind,list80.mpr ⟨(mem_filter.mp (incident77 pm).2.1).1,?_⟩⟩
        intro r rr
        have e : r=u ∨ r=v := by grind
        rcases e with rfl|rfl
        · rw [fe _ um]; exact (incident77 pm).1
        rw [fi];exact (incident77 pq).1
      obtain ⟨m1,m2,m3⟩ := bm j h
      rw [ge _ h]
      refine ⟨mem_insert_of_mem m1,mem_insert_of_mem m2,list80.mpr ⟨(list80.mp m3).1,?_⟩⟩
      intro r rr
      rw [fe _ (by rcases rr with rfl|rfl <;> assumption)]
      exact (list80.mp m3).2 r rr
  obtain ⟨S,J,a,b,sc,jc,_,ax,ai,bi,am,bm⟩ := go 4 le_rfl
  have hs := eq_univ_of_card (s:=S) (by exact sc)
  have hj := eq_univ_of_card (s:=J) (by exact jc)
  subst S J
  exact ⟨a,fun _ _ => ai (mem_univ _) (mem_univ _),fun i => am _ (mem_univ i),ax,b,
    fun _ _ => bi (mem_univ _) (mem_univ _),fun i => (bm _ (mem_univ i)).2.2⟩
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}
set_option maxHeartbeats 3800000 in
theorem moveHub85 (P : Hub78 G H W) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (old : Joint70 G H P.q (fun _ : Fin 6 => x) (rays78 G H P.a)) (i : Fin 5) (ne : i ≠ 0) :
    ∃ R : Hub78 G H W, R.a i=x ∧ Joint70 G H R.q (fun _ : Fin 6 => x) (rays78 G H R.a) := by
  obtain ⟨j,_,e⟩ := mem_image.mp mx
  have nz : j ≠ 0 := fun g => away (e.symm.trans (congrArg P.a g))
  let σ := Equiv.swap i j
  have f : σ 0=0 := Equiv.swap_apply_of_ne_of_ne ne.symm nz.symm
  have step (l : Fin 4) : ∃ t : Fin 4, σ l.succ=t.succ := by
    have o : σ l.succ ≠ 0 := fun h => Fin.succ_ne_zero l (σ.injective (h.trans f.symm))
    revert o
    generalize σ l.succ=m
    cases m using Fin.cases with
    | zero => simp
    | succ t => exact fun _ => ⟨t,rfl⟩
  choose π ep using step
  have pi : Injective π := fun l m z => Fin.succ_injective _ (σ.injective (by rw [ep,ep,z]))
  obtain ⟨b,bi,bl,pack⟩ := old
  have ed (l) : G.Adj ((b ∘ π) l) ((P.a ∘ σ) 0) ∧ G.Adj ((b ∘ π) l) ((P.a ∘ σ) l.succ) := by
    simp only [comp_apply,f,ep]
    exact (mem_filter.mp (bl (π l))).2
  let R : Hub78 G H W := ⟨P.a ∘ σ,b ∘ π,P.ai.comp σ.injective,bi.comp pi,fun l => P.ah _,
    fun l => mem_compl.mp (mem_filter.mp (bl (π l))).1,ed⟩
  refine ⟨R,?_,R.c,R.ci,ray78 R,?_⟩
  · change P.a (σ i)=x
    rw [Equiv.swap_apply_left,e]
  change Pack69 G H (univ.image (P.a ∘ σ) ∪ univ.image (b ∘ π)) _
  rwa [←image_image,←image_image,image_univ_of_surjective σ.surjective,
    image_univ_of_surjective (Finite.surjective_of_injective pi)]


set_option maxHeartbeats 3800000 in
theorem hubException (P : Hub78 G H W) (ws : W ⊆ U) (us : U ⊆ H) (mx : x ∈ P.q)
    (hi : 22 ≤ G.degree x) (cheap : Pay G H U x)
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 6 => x) (rays78 G H P.a)) :
    ∃ F ⊆ Hᶜ, 4 ≤ F.card ∧ (∀ y ∈ F, G.Adj x y ∧ ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ)) ∧
      (univ.biUnion (rays78 G H P.a)).card ≤ 4 := by
  let M := rays78 G H P.a
  have mh : ∀ i, M i ⊆ Hᶜ := fun i => filter_subset _ _
  have hall (J : Finset (Fin 4)) : J.card ≤ (J.biUnion M).card := by
    rw [← card_image_of_injective J P.ci]
    exact card_le_card (image_subset_iff.mpr fun i hi' => mem_biUnion.mpr
      ⟨i,hi',ray78 P i⟩)

  obtain ⟨F,fl,fc,see,sm⟩ := failGift us (P.sub.trans ws) P.sz mx hi cheap M mh hall
    (fun _ h => hubMiss78 P h) bad0
  refine ⟨F,fl,fc,?_,sm⟩
  intro u um
  obtain ⟨ux,no,high4⟩ := see u um
  have m := fl um
  refine ⟨(G.mem_neighborFinset _ _).mp ux,?_⟩
  change 4 ≤ (G.neighborFinset u ∩ P.q).card at high4
  have n0 : ¬G.Adj u (P.a 0) := by
    intro ad
    have ss : G.neighborFinset u ∩ P.q ⊆ {P.a 0} := by
      intro v vm
      obtain ⟨va,vq⟩ := mem_inter.mp vm
      obtain ⟨i,_,rfl⟩ := mem_image.mp vq
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact False.elim (no (mem_biUnion.mpr ⟨j,mem_univ _,
          mem_filter.mpr ⟨m,ad,(G.mem_neighborFinset _ _).mp va⟩⟩))
    have := card_le_card ss
    rw [card_singleton] at this
    omega
  have ss : G.neighborFinset u ∩ P.q ⊆ P.q.erase (P.a 0) := fun v vm =>
    mem_erase.mpr ⟨fun e => n0 (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1),(mem_inter.mp vm).2⟩
  have l0 : P.a 0 ∈ P.q := mem_image_of_mem _ (mem_univ _)
  have same := eq_of_subset_of_card_le ss (by rw [card_erase_of_mem l0,P.sz];exact high4)
  refine ⟨n0,fun i => (G.mem_neighborFinset _ _).mp ?_⟩
  apply inter_subset_left (s₂ := P.q)
  rw [same]
  exact mem_erase.mpr ⟨P.ai.ne (Fin.succ_ne_zero _),mem_image_of_mem _ (mem_univ _)⟩
variable {L : I → V}
set_option maxHeartbeats 3800000 in
theorem reserve (shape : shape79 L) (rows : ∀ v ∈ W, 4 ≤ (row G Hᶜ W v).card)
    (ws : W ⊆ U) (us : U ⊆ H) (xm : x ∈ W) (hi : 22 ≤ G.degree x) (cheap : Pay G H U x)
    (o : V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ W) ∧ a o=x ∧
      Joint70 G H (univ.image a) (fun _ : Fin 6 => x) (lists80 G H a L) := by
  obtain ⟨a,ai,aw,ax,b,bi,bm⟩ := place shape rows xm o
  have q : univ.image a ⊆ U := image_subset_iff.mpr fun i _ => ws (aw i)
  have qc : (univ.image a).card=5 := by rw [card_image_of_injective _ ai];rfl
  have mx : x ∈ univ.image a := ax ▸ mem_image_of_mem a (mem_univ o)
  have hall (J : Finset I) : J.card ≤ (J.biUnion (lists80 G H a L)).card := by
    rw [← card_image_of_injective J bi]
    exact card_le_card (image_subset_iff.mpr fun i m => mem_biUnion.mpr ⟨i,m,bm i⟩)
  have low (i) : lists80 G H a L i ⊆ Hᶜ := fun _ h => (list80.mp h).1
  have bl (i) := mem_compl.mp (list80.mp (bm i)).1
  rcases shape with rfl|rfl|rfl

  · let P : Rail69 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a prev79)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).1] at h
      have t := omit77 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).1] at no
    have z := omit77 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    omega

  · let P : Fork78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (list80.mp (bm i)).2⟩
    refine ⟨a,ai,aw,ax,?_⟩
    by_contra bad
    have miss (u) (l : u ∈ Hᶜ) (J : Finset I) (h : u ∉ J.biUnion (lists80 G H a left78)) :
        degIn G (univ.image a) u + (if J.card=0 then 0 else 1) ≤ 5 := by
      rw [(leq80 ..).2] at h
      have t := omit78 P J l h
      change degIn G P.q u + _ ≤ 5
      split_ifs at * <;> omega
    obtain ⟨F,fl,fc,t,_⟩ := failGift us q qc mx hi cheap _ low hall miss bad
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    obtain ⟨_,no,four⟩ := t u m
    rw [(leq80 ..).2] at no
    have z := omit78 P univ (fl m) no
    rw [show (univ : Finset I).card=4 by decide] at z
    change 4 ≤ degIn G P.q u at four
    norm_num at z
    omega

  rw [hubLists80] at bm
  let P : Hub78 G H W := ⟨a,b,ai,bi,aw,bl,fun i => (mem_filter.mp (bm i)).2⟩
  by_cases ok : Joint70 G H P.q (fun _ : Fin 6 => x) (rays78 G H P.a)
  · exact ⟨a,ai,aw,ax,by rw [hubLists80];exact ok⟩
  obtain ⟨F,fl,fc,t,_⟩ := hubException P ws us mx hi cheap ok
  have nz : o ≠ 0 := by
    obtain ⟨u,m⟩ := card_pos.mp (show 0<F.card by omega)
    intro e
    have h : P.a 0=x := e ▸ ax
    exact (t u m).2.1 (h.symm ▸ (t u m).1.symm)
  obtain ⟨R,eq,away,big⟩ := turnTen82 P fl fc (fun y m => (t y m).2) x
  have rm : x ∈ R.q := eq.symm ▸ (show x ∈ P.q from mx)
  have yes : Joint70 G H R.q (fun _ : Fin 6 => x) (rays78 G H R.a) := by
    by_contra no
    obtain ⟨_,_,_,_,sm⟩ := hubException R ws us rm hi cheap no
    omega
  obtain ⟨S,so,gift⟩ := moveHub85 R rm away yes o nz
  exact ⟨S.a,S.ai,S.ah,so,by rw [hubLists80];exact gift⟩
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}

def Clear (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) :=
  ∀ R ⊆ H, R.card ≤ 8 → (shut70 G H R).card ≤ 4 →
    ∀ u ∈ shut70 G H R \ B, 11 ≤ (low G H u ∩ trap70 G H R).card →
      R.card=8 ∧ (shut70 G H R \ B).card ≤ 1

set_option maxHeartbeats 3800000 in
theorem openCut (mi : Reduced75 T G) (eq : H=high G k) (ka : k=22)
    (clear : Clear G H B) (qh : Q ⊆ H \ B) (qc : Q.card=5)
    (fl : F ⊆ Hᶜ) (fc : F.card=4) {r : Fin 6 → Fin n} (qr : ∀ i, r i ∈ Q)
    (gift : Pack69 G H (Q ∪ F) (fun _ : Fin 6 => x))
    (many : 2 ≤ (univ.filter fun i => r i=x).card)
    (maxi : ∀ y, (univ.filter fun i => r i=y).card ≤ (univ.filter fun i => r i=x).card) :
    Pack69 G H (Q ∪ F) r := by
  by_contra no
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp no
  have h := clean80 s
  have bd := h.2.2.1
  have de := card_le_card (avoid80 h gift)
  have co := card_filter_add_card_filter_not (s:=(univ : Finset (Fin 6))) (fun i => r i=x)
  rw [show (univ : Finset (Fin 6)).card=6 by decide] at co
  change D.card ≤ (univ.filter fun i => ¬r i=x).card at de
  let R := Q ∪ (Z \ Q)
  have box := cage80 (qh.trans sdiff_subset) fl qr h
  have rc : R.card ≤ Q.card+(Z \ Q).card := card_union_le _ _
  have hh := minHigh75 mi eq
  obtain ⟨i,di⟩ := card_pos.mp (show 0<D.card by omega)
  have im := mem_image_of_mem r di
  have all : D.image r ⊆ shut70 G H R \ B := by
    intro u m
    obtain ⟨v,dv,rfl⟩ := mem_image.mp m
    exact mem_sdiff.mpr ⟨box.shut m,(mem_sdiff.mp (qh (qr v))).2⟩
  have t := bound75 mi eq box.subHigh (show R.card < H.card by omega) ⟨_,box.shut im⟩
  have deg : k+1 ≤ R.card + (low G H (r i)).card := (box.degree eq im).1
  have up : low G H (r i) ⊆ (F ∪ (C \ F)) ∪ (low G H (r i) ∩ trap70 G H R) := by
    intro y ym
    rcases mem_union.mp (box.near _ im ym) with l|l
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_inter.mpr ⟨ym,l⟩)
  have c := (card_le_card up).trans (card_union_le ..)
  have a := card_union_le F (C \ F)
  have b := card_le_card (inter_subset_right (s₁:=low G H (r i)) (s₂:=trap70 G H R))
  change 2*H.card-n+(shut70 G H R).card+(trap70 G H R).card+1 ≤ 2*R.card at t
  obtain ⟨eight,one⟩ := clear R box.subHigh (by omega) (by omega) _ (all im) (by omega)
  have same : D.image r={r i} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr im)
      ((card_le_card all).trans (by simpa using one))
  have sub : D ⊆ univ.filter fun j => r j=r i := fun j m =>
    mem_filter.mpr ⟨mem_univ _,mem_singleton.mp (same ▸ mem_image_of_mem r m : r j ∈ ({r i} : Finset _))⟩
  have := (card_le_card sub).trans (maxi _)
  omega

set_option maxHeartbeats 3800000 in
theorem pivot (j : Fin 6 → V) :
    ∃ o : V, 2 ≤ (univ.filter fun i => j i=o).card ∧
      ∀ y, (univ.filter fun i => j i=y).card ≤ (univ.filter fun i => j i=o).card := by
  let p (y : V) := (univ.filter fun i => j i=y).card
  obtain ⟨o,_,m⟩ := exists_max_image univ p univ_nonempty
  refine ⟨o,?_,fun y => m y (mem_univ _)⟩
  by_contra! small
  have l := sum_le_sum (s:=(univ : Finset V)) (f:=p) (g:=fun _ => 1)
    (fun y ym => (m y ym).trans (Nat.le_of_lt_succ small))
  have sub : (univ : Finset (Fin 6)) ⊆ univ.biUnion (fun y : V => univ.filter fun i => j i=y) :=
    fun i h => mem_biUnion.mpr ⟨j i,mem_univ _,mem_filter.mpr ⟨h,rfl⟩⟩
  have bad := (card_le_card sub).trans (card_biUnion_le.trans l)
  simp [V] at bad

variable [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
set_option maxHeartbeats 3800000 in
theorem supply (ka : k=22) (au : A.card=11)
    (red : Reduced75 T G) (ht : T.IsTree) (eq : H=high G k)
    (part : ∀ i j, T.Adj i j → (i ∈ A ↔ j ∉ A))
    (many : 8 ≤ (univ.filter fun i => T.degree i = 1).card)
    {L : I → V} (shape : shape79 L) (j : Fin 6 → V) :
    ∃ a : V → Fin n, Injective a ∧ (∀ i, a i ∈ H) ∧
      Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a L) := by
  obtain ⟨hn,med,fail⟩ := red.1
  rw [← eq] at med
  have e := card_add_card_compl A
  rw [Fintype.card_fin] at e
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at host
  have hi : ∀ i ∈ H, 2*11 ≤ G.degree i := by
    intro i h
    have := (mem_filter.mp (eq ▸ h : i ∈ high G k)).2
    omega
  have cap (X : Finset (Fin n)) (s : X ⊆ H) :
      9*X.card ≤ (∑ y ∈ Hᶜ, min 10 (degIn G X y)) + ∑ x ∈ X, degIn G (H \ X) x := by
    apply clipAll77 (by decide : 8 ≤ 11) hi _ s
    intro Y ys
    have z := rectangle69 hn ht eq med part (by omega) (by omega) (by omega) fail s ys
    rwa [au,show Aᶜ.card=11+1 by omega] at z
  have full : 9*H.card ≤ ∑ y ∈ Hᶜ, min 10 (degIn G H y) := by
    simpa [degIn] using cap H Subset.rfl
  obtain ⟨B,g,bk,clear⟩ := book G H
  have hp : 0 < H.card := by omega
  have hm : Hᶜ.card ≤ H.card := by omega
  have base : 3*(H \ B).card < bill85 G Hᶜ (H \ B) ∅ := by
    by_contra! small
    obtain ⟨_,m,_⟩ := pay85 bk Subset.rfl (Finset.sdiff_self _).symm hp hm small (cap _ sdiff_subset) full
    exact notMem_empty _ m
  obtain ⟨X,xs,pay,f,g1⟩ := shave85 (show (H \ B).Nonempty by
    by_contra! z
    rw [z] at base
    simp [bill85,charge85,degIn] at base) base.le
  let W := (H \ B) \ X
  obtain ⟨x,xm,cheap⟩ := pay85 bk xs.1 rfl hp hm pay (cap _ (xs.1.trans sdiff_subset)) full
  have rows (u) (m : u ∈ W) := rowFour g1 m f
  have ws : W ⊆ H \ X := sdiff_subset_sdiff sdiff_subset Subset.rfl
  obtain ⟨o,many',maxi⟩ := pivot j
  obtain ⟨a,ai,aw,ax,b,bi,bm,gift⟩ := reserve shape rows ws sdiff_subset xm (hi x (mem_sdiff.mp (ws xm)).1) cheap o
  have ah (i) : a i ∈ H \ B := (mem_sdiff.mp (aw i)).1
  refine ⟨a,ai,fun i => (mem_sdiff.mp (ah i)).1,b,bi,bm,?_⟩
  have eqo : (univ.filter fun i => a (j i)=x) = (univ.filter fun i => j i=o) := by
    simp only [←ax,ai.eq_iff]
  apply openCut red eq ka clear (image_subset_iff.mpr (fun i _ => ah i))
    (by rw [card_image_of_injective _ ai]; rfl)
    (image_subset_iff.mpr fun i _ => (list80.mp (bm i)).1)
    (by rw [card_image_of_injective _ bi];rfl) (fun i => mem_image_of_mem a (mem_univ _)) gift
    (by rw [eqo];exact many')
  intro y
  rw [eqo]
  by_cases m : ∃ i, a i=y
  · obtain ⟨i,rfl⟩ := m
    simp only [ai.eq_iff];exact maxi i
  push Not at m
  simp [m]
end LKS.Round85


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77 LKS.Round82 LKS.Round83 LKS.Round84
namespace LKS.Round85
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} {H Q W X B R F U Y : Finset (Fin n)}
variable {x y z w v a b c d : Fin n} {f : V → Fin n} {j : Fin 6 → V}

/- P248 at eleven, in the original host. -/
set_option maxHeartbeats 3800000 in
theorem eleven85 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin 23)) [DecidableRel T.Adj] (A : Finset (Fin 23))
    (hn : 0<n) (med : n ≤ 2*(high G 22).card)
    (ac : A.card=11) (ht : T.IsTree)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 8 ≤ (univ.filter fun i => T.degree i=1).card) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (k:=22) (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨_,L,p,j,D,shape,_,no⟩ := missing79 (by decide : 6 ≤ 11) (by decide : 22=2*11)
    mi.1.1 mi.1.2.1 ht part ac two many mi.1.2.2
  obtain ⟨a,ai,ah,b,bi,bm,gift⟩ := supply rfl ac mi ht rfl part many shape j
  exact no a b ai bi ah (fun i => mem_compl.mp (list80.mp (bm i)).1)
    (fun i => (list80.mp (bm i)).2) gift
end LKS.Round85

