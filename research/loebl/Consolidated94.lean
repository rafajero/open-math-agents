import Large93
/- Loebl–Komlós–Sós. Partial results by Rafael Jerônimo de Lima e Silva
(@rafajero) with Codex, building on the minimum-host deletion by
@PhantasticUniverse. Requires Large93 and its imports, Lean 4.33.1.
All statements are local to their displayed hypotheses. -/

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
def legal94 (G : SimpleGraph (Fin n)) (H Q V S Z : Finset (Fin n)) :=
  S ⊆ V ∧ Z ⊆ H \ Q ∧ directOut G H Q S Z

def value94 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q F : Finset (Fin n))
    (j : Fin d → Fin n) (P : Finset (Fin d)) (S Z : Finset (Fin n)) : ℤ :=
  ((P.filter fun i => j i ∈ S).card : ℤ) - (Z \ F).card - (exits G H Q S Z \ F).card

omit [DecidableRel G.Adj] in
theorem lattice94 (a : legal94 G H Q V S Z) (b : legal94 G H Q V X Y) :
    legal94 G H Q V (S ∩ X) (Z ∩ Y) ∧ legal94 G H Q V (S ∪ X) (Z ∪ Y) := by
  refine ⟨⟨inter_subset_left.trans a.1,inter_subset_left.trans a.2.1,?_⟩,
    union_subset a.1 b.1,union_subset a.2.1 b.2.1,?_⟩
  · intro i m w h l
    exact mem_inter.mpr ⟨a.2.2 _ (mem_inter.mp m).1 w h l,b.2.2 _ (mem_inter.mp m).2 w h l⟩
  intro i m w h l
  rcases mem_union.mp m with u|u
  · exact mem_union_left _ (a.2.2 _ u w h l)
  exact mem_union_right _ (b.2.2 _ u w h l)

set_option maxHeartbeats 1800000 in
theorem super94 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H Q F : Finset (Fin n)) (j : Fin d → Fin n) (P : Finset (Fin d)) (S Z X Y : Finset (Fin n)) :
    value94 G H Q F j P S Z + value94 G H Q F j P X Y ≤
    value94 G H Q F j P (S ∩ X) (Z ∩ Y) + value94 G H Q F j P (S ∪ X) (Z ∪ Y) := by
  let A := fun s z => exits G H Q s z \ F
  let L := fun s : Finset (Fin n) => P.filter fun i => j i ∈ s
  have eu : A (S ∩ X) (Z ∩ Y) ∪ A (S ∪ X) (Z ∪ Y) ⊆ A S Z ∪ A X Y := by
    intro v
    simp only [A,exits,mem_union,mem_inter,mem_sdiff,mem_filter]
    grind
  have ei : A (S ∩ X) (Z ∩ Y) ∩ A (S ∪ X) (Z ∪ Y) ⊆ A S Z ∩ A X Y := by
    intro v
    simp only [A,exits,mem_union,mem_inter,mem_sdiff,mem_filter]
    grind
  have e := Nat.add_le_add (card_le_card eu) (card_le_card ei)
  rw [card_union_add_card_inter,card_union_add_card_inter] at e
  have l := card_union_add_card_inter (L S) (L X)
  rw [show L S ∪ L X = L (S ∪ X) by ext; simp [L];tauto,
      show L S ∩ L X = L (S ∩ X) by ext; simp [L];tauto] at l
  have z := card_union_add_card_inter (Z \ F) (Y \ F)
  rw [show (Z \ F) ∪ (Y \ F) = (Z ∪ Y) \ F by ext; simp;tauto,
      show (Z \ F) ∩ (Y \ F) = (Z ∩ Y) \ F by ext; simp;tauto] at z
  unfold value94
  unfold L at l
  unfold A at e
  omega

def Peak94 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q V F : Finset (Fin n))
    (j : Fin d → Fin n) (P : Finset (Fin d)) (h : ℤ) :=
  (∀ S Z, legal94 G H Q V S Z → value94 G H Q F j P S Z ≤ h) ∧
    ∃ S Z, legal94 G H Q V S Z ∧ value94 G H Q F j P S Z = h

theorem peakExists94 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H Q V F : Finset (Fin n))
    (j : Fin d → Fin n) (P : Finset (Fin d)) : ∃ h, Peak94 G H Q V F j P h := by
  let C := (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter fun p => legal94 G H Q V p.1 p.2
  have ne : (∅,∅) ∈ C := by simp [C,legal94,directOut]
  obtain ⟨⟨S,Z⟩,m,mx⟩ := exists_max_image C (fun p => value94 G H Q F j P p.1 p.2) ⟨_,ne⟩
  exact ⟨_,fun s z l => mx (s,z) (mem_filter.mpr ⟨mem_univ _,l⟩),S,Z,(mem_filter.mp m).2,rfl⟩
end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}

theorem partialDual94 (qh : Q ⊆ H) (sup : ∀ i, j i ∈ V) :
    Pack69 G H (Q ∪ F) (fun i : P => j i.val) ↔
    ∀ S Z, legal94 G H Q V S Z → value94 G H Q F j P S Z ≤ 0 := by
  have cnt (S : Finset (Fin n)) :
      (P.filter fun i => j i ∈ S).card = (univ.filter fun i : P => j i.val ∈ S).card := by
    rw [← card_image_of_injective _ (Subtype.val_injective (p:=fun i => i ∈ P))]
    congr 1
    ext i
    constructor
    · intro h
      obtain ⟨m,l⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨i,m⟩,mem_filter.mpr ⟨mem_univ _,l⟩,rfl⟩
    intro m
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨i.property,(mem_filter.mp h).2⟩
  have alt (S Z) : value94 G H Q F j P S Z ≤ 0 ↔
      (univ.filter fun i : P => j i.val ∈ S).card ≤ (exits G H Q S Z \ F).card + (Z \ F).card := by
    unfold value94
    rw [cnt]
    omega
  simp_rw [alt]
  rw [pack69]
  constructor
  · rintro pack S Z ⟨_,_,out⟩
    apply pack
    intro i m y w h
    obtain ⟨adj,o,hw,u,e⟩ := h
    have v := (mem_filter.mp m).2
    have a := mem_sdiff.mpr ⟨hw,fun b => u (mem_union_left _ b)⟩
    rcases e with rfl|⟨l,b⟩
    · exact Or.inr (mem_sdiff.mpr ⟨out _ v _ a adj,fun f => u (mem_union_right _ f)⟩)
    by_cases z : w ∈ Z
    · exact Or.inr (mem_sdiff.mpr ⟨z,fun f => u (mem_union_right _ f)⟩)
    exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr l,⟨_,v,adj⟩,w,a,z,b⟩,
      fun g => o (mem_union_right _ g)⟩)
  intro all D C B cov
  by_cases emp : D.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp emp,card_empty];omega
  let S := D.image (fun i => j i.val)
  let Z := (B ∪ (C ∩ H) ∪ F) ∩ (H \ Q)
  have ss : S ⊆ V := image_subset_iff.mpr fun i _ => sup i.val
  have dl : D.card ≤ (univ.filter fun i : P => j i.val ∈ S).card := card_le_card fun i m =>
    mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ m⟩
  have free (w) (h : w ∈ H \ Q) (nf : w ∉ F) : w ∉ Q ∪ F := by
    obtain ⟨l,o⟩ := mem_sdiff.mp h
    exact fun m => (mem_union.mp m).elim o nf
  have out : directOut G H Q S Z := by
    intro v vm w wm h
    obtain ⟨i,m,rfl⟩ := mem_image.mp vm
    refine mem_inter.mpr ⟨?_,wm⟩
    by_cases nf : w ∈ F
    · exact mem_union_right _ nf
    apply mem_union_left
    have l := free w wm nf
    have hw := (mem_sdiff.mp wm).1
    rcases cov i m w w ⟨h,l,hw,l,.inl rfl⟩ with c|c
    · exact mem_union_right _ (mem_inter.mpr ⟨c,hw⟩)
    exact mem_union_left _ c
  have ub : (Z \ F).card ≤ B.card + (C ∩ H).card :=
    (card_le_card (show Z \ F ⊆ B ∪ (C ∩ H) from fun _ m =>
      (mem_union.mp (mem_inter.mp (mem_sdiff.mp m).1).1).resolve_right (mem_sdiff.mp m).2)).trans (card_union_le ..)
  have de := card_sdiff_add_card_inter C H
  by_cases lo : (Z \ F).card < (univ.filter fun i : P => j i.val ∈ S).card
  case neg => omega
  have t := all S Z ⟨ss,inter_subset_right,out⟩
  have sub : exits G H Q S Z \ F ⊆ C \ H := by
    intro y m
    obtain ⟨a,f⟩ := mem_sdiff.mp m
    obtain ⟨l,⟨v,vm,h⟩,w,wm,z,b⟩ := mem_filter.mp a
    obtain ⟨i,im,rfl⟩ := mem_image.mp vm
    have no := mem_compl.mp l
    have q : y ∉ Q := fun p => no (qh p)
    have yy : y ∉ Q ∪ F := fun p => (mem_union.mp p).elim q f
    have g := cov i im y w ⟨h,yy,(mem_sdiff.mp wm).1,free w wm (fun f => z (mem_inter.mpr ⟨mem_union_right _ f,wm⟩)),.inr ⟨no,b⟩⟩
    exact mem_sdiff.mpr ⟨g.resolve_right (fun p => z (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ p),wm⟩)),no⟩
  have := card_le_card sub
  omega


end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
variable {h : ℤ}
theorem extremes94 (e : Peak94 G H Q V F j P h) :
    ∃ S Z X Y, legal94 G H Q V S Z ∧ value94 G H Q F j P S Z = h ∧
      legal94 G H Q V X Y ∧ value94 G H Q F j P X Y = h ∧
      ∀ s z, legal94 G H Q V s z → value94 G H Q F j P s z = h →
        S ⊆ s ∧ Z ⊆ z ∧ s ⊆ X ∧ z ⊆ Y := by
  let C := (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter fun p =>
    legal94 G H Q V p.1 p.2 ∧ value94 G H Q F j P p.1 p.2 = h
  obtain ⟨i,l,il⟩ := e.2
  have ne : C.Nonempty := ⟨(i,l),mem_filter.mpr ⟨mem_univ _,il⟩⟩
  obtain ⟨⟨S,Z⟩,m,mn⟩ := exists_min_image C (fun p => p.1.card+p.2.card) ne
  obtain ⟨⟨X,Y⟩,u,mx⟩ := exists_max_image C (fun p => p.1.card+p.2.card) ne
  have a : legal94 G H Q V S Z ∧ value94 G H Q F j P S Z = h := (mem_filter.mp m).2
  have b : legal94 G H Q V X Y ∧ value94 G H Q F j P X Y = h := (mem_filter.mp u).2
  refine ⟨S,Z,X,Y,a.1,a.2,b.1,b.2,?_⟩
  intro s z t w
  have lo := lattice94 a.1 t
  have hi := lattice94 b.1 t
  have f := super94 G H Q F j P S Z s z
  have g := super94 G H Q F j P X Y s z
  rw [a.2,w] at f
  rw [b.2,w] at g
  have p := e.1 _ _ lo.2
  have q := e.1 _ _ lo.1
  have r := e.1 _ _ hi.1
  have v := e.1 _ _ hi.2
  have le : S.card+Z.card ≤ (S ∩ s).card+(Z ∩ z).card :=
    mn (S ∩ s,Z ∩ z) (mem_filter.mpr ⟨mem_univ _,lo.1,show value94 G H Q F j P (S ∩ s) (Z ∩ z)=h by omega⟩)
  have ge : (X ∪ s).card+(Y ∪ z).card ≤ X.card+Y.card :=
    mx (X ∪ s,Y ∪ z) (mem_filter.mpr ⟨mem_univ _,hi.2,show value94 G H Q F j P (X ∪ s) (Y ∪ z)=h by omega⟩)
  have sub (A B : Finset (Fin n)) : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  have add (A B : Finset (Fin n)) : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
  have := sub S s
  have := sub Z z
  have := add X s
  have := add Y z
  have lft (A B : Finset (Fin n)) (c : A.card ≤ (A ∩ B).card) : A ⊆ B :=
    (eq_of_subset_of_card_le inter_subset_left c) ▸ (show A ∩ B ⊆ B from inter_subset_right)
  have rgt (A B : Finset (Fin n)) (c : (A ∪ B).card ≤ A.card) : B ⊆ A := by
    have k := eq_of_subset_of_card_le subset_union_left c
    exact k.symm ▸ (show B ⊆ A ∪ B from subset_union_right)
  exact ⟨lft _ _ (by omega),lft _ _ (by omega),rgt _ _ (by omega),rgt _ _ (by omega)⟩
end LKS.Round94



open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
variable {h : ℤ}
theorem drop94 (e : Peak94 G H Q V F j P h) (pos : 0 < h) :
    ∃ i ∈ P, Peak94 G H Q V F j (P.erase i) (h-1) := by
  obtain ⟨S,Z,_,_,l,eq,_,_,mn⟩ := extremes94 e
  have ne : 0 < (P.filter fun i => j i ∈ S).card := by unfold value94 at eq;omega
  obtain ⟨i,m⟩ := card_pos.mp ne
  have ip := (mem_filter.mp m).1
  have rem (s z) (b : j i ∈ s) :
      value94 G H Q F j (P.erase i) s z = value94 G H Q F j P s z - 1 := by
    have c : i ∈ P.filter (fun k => j k ∈ s) := mem_filter.mpr ⟨ip,b⟩
    have := card_pos.mpr (show (P.filter fun k => j k ∈ s).Nonempty from ⟨i,c⟩)
    unfold value94
    rw [filter_erase,card_erase_of_mem c]
    omega
  refine ⟨i,ip,?_,S,Z,l,(rem S Z (mem_filter.mp m).2).trans (by rw [eq])⟩
  intro s z a
  have b := e.1 s z a
  by_cases y : value94 G H Q F j P s z = h
  · rw [rem s z ((mn s z a y).1 (mem_filter.mp m).2),y]
  have := card_le_card (show ((P.erase i).filter fun k => j k ∈ s) ⊆ (P.filter fun k => j k ∈ s) from
    filter_subset_filter _ (erase_subset _ _))
  unfold value94 at *
  omega

theorem exact94 (qh : Q ⊆ H) (sup : ∀ i, j i ∈ V) (e : Peak94 G H Q V F j P h) :
    ∃ U ⊆ P, Pack69 G H (Q ∪ F) (fun i : U => j i.val) ∧ (U.card : ℤ)+h=P.card := by
  induction P using Finset.strongInductionOn generalizing h with
  | _ P ih =>
    have nonneg : 0 ≤ h := by
      have := e.1 ∅ ∅ (by simp [legal94,directOut])
      simpa [value94,exits] using this
    by_cases zero : h=0
    · exact ⟨P,Subset.rfl,(partialDual94 qh sup).mpr (zero ▸ e.1),by omega⟩
    obtain ⟨i,m,p⟩ := drop94 e (by omega)
    obtain ⟨U,u,ok,eq⟩ := ih (P.erase i) (erase_ssubset m) p
    have := card_pos.mpr (show P.Nonempty from ⟨i,m⟩)
    rw [card_erase_of_mem m] at eq
    exact ⟨U,u.trans (erase_subset _ _),ok,by omega⟩

theorem omissions94 (qh : Q ⊆ H) (sup : ∀ i, j i ∈ V) 
    {U : Finset (Fin d)} (u : U ⊆ P) (ok : Pack69 G H (Q ∪ F) (fun i : U => j i.val))
    (l : legal94 G H Q V S Z) (v : value94 G H Q F j P S Z=h) :
    (U.card : ℤ) + h ≤ P.card ∧ ((U.card : ℤ)+h=P.card → ∀ i ∈ P \ U, j i ∈ S) := by
  have le := (partialDual94 qh sup).mp ok S Z l
  have de : P.filter (fun i => j i ∈ S) \ U = (P \ U).filter (fun i => j i ∈ S) := by ext;simp;tauto
  have c := card_sdiff_add_card_inter (P.filter fun i => j i ∈ S) U
  rw [de,show (P.filter fun i => j i ∈ S) ∩ U = U.filter (fun i => j i ∈ S) by
    ext i; simp only [mem_inter,mem_filter];have := @u i;tauto] at c
  have s := filter_subset (fun i => j i ∈ S) (P \ U)
  have := card_le_card s
  have := card_sdiff_of_subset u
  have := card_le_card u
  unfold value94 at le v
  refine ⟨by omega,?_⟩
  intro a i m
  exact (mem_filter.mp ((eq_of_subset_of_card_le s (by omega)).symm ▸ m : i ∈ (P \ U).filter fun k => j k ∈ S)).2
end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
theorem cell94 (qh : Q ⊆ H) (vq : V ⊆ Q) (l : legal94 G H Q V S Z)
    (j : Fin d → Fin n) (P : Finset (Fin d)) (F : Finset (Fin n)) :
    ∃ R E, R ⊆ H ∧ E ⊆ Hᶜ ∧ Q ⊆ R ∧ S ⊆ shut70 G H R ∧
      (∀ x ∈ S, low G H x ⊆ E ∪ trap70 G H R) ∧
      (R.card : ℤ)+E.card+value94 G H Q F j P S Z ≤
        (Q.card : ℤ)+F.card+(P.filter fun i => j i ∈ S).card := by
  let R := Q ∪ (F ∩ H) ∪ Z
  let E := (F \ H) ∪ exits G H Q S Z
  have qr : Q ⊆ R := subset_union_left.trans subset_union_left
  have zr : Z ⊆ R := subset_union_right
  have sub : R ⊆ H := union_subset (union_subset qh inter_subset_right) (l.2.1.trans sdiff_subset)
  refine ⟨R,E,sub,union_subset (fun _ m => mem_compl.mpr (mem_sdiff.mp m).2) (filter_subset ..),qr,?_,?_,?_⟩
  · intro i m
    refine mem_filter.mpr ⟨qr (vq (l.1 m)),?_⟩
    intro w a
    obtain ⟨t,h⟩ := mem_inter.mp a
    by_cases q : w ∈ Q
    · exact qr q
    exact zr (l.2.2 _ m _ (mem_sdiff.mpr ⟨h,q⟩) ((G.mem_neighborFinset _ _).mp t))
  · intro i m y a
    obtain ⟨b,c⟩ := mem_inter.mp a
    by_cases e : y ∈ exits G H Q S Z
    · exact mem_union_left _ (mem_union_right _ e)
    refine mem_union_right _ (mem_filter.mpr ⟨c,?_⟩)
    intro w p
    obtain ⟨t,h⟩ := mem_inter.mp p
    by_cases q : w ∈ Q
    · exact qr q
    by_cases z : w ∈ Z
    · exact zr z
    exact (e (mem_filter.mpr ⟨c,⟨i,m,(G.mem_neighborFinset _ _).mp b⟩,w,
      mem_sdiff.mpr ⟨h,q⟩,z,(G.mem_neighborFinset _ _).mp t⟩)).elim
  have s : R ⊆ (Q ∪ (F ∩ H)) ∪ (Z \ F) := by
    intro i m
    rcases mem_union.mp m with u|u
    · exact mem_union_left _ u
    by_cases f : i ∈ F
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨f,(mem_sdiff.mp (l.2.1 u)).1⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨u,f⟩)
  have z : E ⊆ (F \ H) ∪ (exits G H Q S Z \ F) := by
    intro i m
    rcases mem_union.mp m with u|u
    · exact mem_union_left _ u
    by_cases f : i ∈ F
    · exact mem_union_left _ (mem_sdiff.mpr ⟨f,mem_compl.mp (mem_filter.mp u).1⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨u,f⟩)
  have := (card_le_card s).trans (card_union_le ..)
  have := (card_le_card z).trans (card_union_le ..)
  have := card_union_le Q (F ∩ H)
  have := card_sdiff_add_card_inter F H
  unfold value94
  omega
end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
variable {h : ℤ}
theorem insertCost94 (l : legal94 G H Q V S Z) (j : Fin d → Fin n) (P : Finset (Fin d))
    (out : x ∉ F) :
    value94 G H Q (insert x F) j P S Z = value94 G H Q F j P S Z +
      if x ∈ Z ∪ exits G H Q S Z then 1 else 0 := by
  have e (A : Finset (Fin n)) : A \ insert x F = (A \ F).erase x := by
    ext; simp only [mem_sdiff,mem_insert,mem_erase];tauto
  unfold value94
  rw [e,e]
  have hit (A : Finset (Fin n)) (m : x ∈ A) : ((A \ F).erase x).card + 1 = (A \ F).card := by
    have b := mem_sdiff.mpr ⟨m,out⟩
    have := card_pos.mpr (show (A \ F).Nonempty from ⟨_,b⟩)
    rw [card_erase_of_mem b]
    omega
  have miss (A : Finset (Fin n)) (m : x ∉ A) : (A \ F).erase x = A \ F :=
    erase_eq_of_notMem (fun a => m (mem_sdiff.mp a).1)
  by_cases z : x ∈ Z
  · have ne : x ∉ exits G H Q S Z :=
      fun a => mem_compl.mp (mem_filter.mp a).1 (mem_sdiff.mp (l.2.1 z)).1
    rw [miss _ ne,if_pos (mem_union_left _ z)]
    have := hit _ z
    omega
  rw [miss _ z]
  by_cases a : x ∈ exits G H Q S Z
  · rw [if_pos (mem_union_right _ a)]
    have := hit _ a
    omega
  rw [miss _ a,if_neg (fun p => (mem_union.mp p).elim z a),add_zero]

theorem exchange94 (a : x ∉ F) (b : y ∉ F) (e : Peak94 G H Q V (insert x F) j P h) :
    (∀ S Z, legal94 G H Q V S Z → value94 G H Q (insert y F) j P S Z < h) ↔
    (∀ S Z, legal94 G H Q V S Z → value94 G H Q (insert x F) j P S Z = h →
       x ∈ Z ∪ exits G H Q S Z) ∧
    (∀ S Z, legal94 G H Q V S Z → value94 G H Q F j P S Z = h-1 →
       y ∉ Z ∪ exits G H Q S Z) := by
  constructor
  · intro g
    constructor
    · intro s z l eq
      have t := g s z l
      rw [insertCost94 l j P a] at eq
      rw [insertCost94 l j P b] at t
      split at eq <;> split at t <;> first | assumption | omega
    intro s z l eq m
    have t := g s z l
    rw [insertCost94 l j P b,if_pos m] at t
    omega
  rintro ⟨p,q⟩ s z l
  have t := e.1 s z l
  have f := p s z l
  have g := q s z l
  rw [insertCost94 l j P a] at t f
  rw [insertCost94 l j P b]
  have lt : value94 G H Q F j P s z < h := by
    by_cases hit : x ∈ z ∪ exits G H Q s z
    · rw [if_pos hit] at t
      omega
    rw [if_neg hit] at t f
    exact lt_of_le_of_ne (by omega) (fun eq => hit (f (by omega)))
  split
  · rename_i hit
    have u : value94 G H Q F j P s z ≠ h-1 := fun v => g v hit
    omega
  omega
end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
set_option maxHeartbeats 2200000 in
theorem peel94 {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (ne : H.Nonempty)
    (mass : (p+q)*H.card ≤ ∑ y ∈ Hᶜ, degIn G H y) (med : Hᶜ.card ≤ H.card) :
    ∃ W ⊆ H, W.Nonempty ∧ ∃ Y ⊆ Hᶜ, (∀ x ∈ W, p+1 ≤ degIn G Y x) ∧
      ∀ y ∈ Y, q+1 ≤ degIn G W y := by
  let f (X : Finset (Fin n)) := ∑ y ∈ Hᶜ, (degIn G X y - q)
  let C := H.powerset.filter fun X => X.Nonempty ∧ p*X.card ≤ f X
  have a : H ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,?_⟩
    have b : (∑ y ∈ Hᶜ, degIn G H y) ≤ ∑ y ∈ Hᶜ, ((degIn G H y - q)+q) :=
      sum_le_sum fun _ _ => by omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm Hᶜ.card] at b
    rw [add_mul] at mass
    have := Nat.mul_le_mul_left q med
    unfold f
    omega
  obtain ⟨W,m,mn⟩ := exists_min_image C card ⟨_,a⟩
  obtain ⟨s,w,e⟩ := mem_filter.mp m
  have wh := mem_powerset.mp s
  let Y := Hᶜ.filter fun y => q+1 ≤ degIn G W y
  refine ⟨W,wh,w,Y,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  intro x xm
  have xw := singleton_subset_iff.mpr xm
  have nd : W ≠ {x} := by
    intro eq
    rw [eq,card_singleton,mul_one] at e
    have nil : f {x}=0 := sum_eq_zero fun y _ => by
      have u : degIn G {x} y ≤ 1 := (card_le_card inter_subset_right).trans (card_singleton x).le
      omega
    omega
  have wc := card_pos.mpr w
  have sz : 1 < W.card := by
    by_contra! no
    exact nd (eq_of_subset_of_card_le xw (by rw [card_singleton];omega)).symm
  have pay : f (W.erase x) < p*(W.erase x).card := by
    by_contra! h
    have b := mn (W.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans wh),
      card_pos.mp (by rw [card_erase_of_mem xm];omega),h⟩)
    rw [card_erase_of_mem xm] at b
    omega
  have b : f W ≤ f (W.erase x) + degIn G Y x := by
    unfold f degIn
    rw [show G.neighborFinset x ∩ Y = Hᶜ.filter fun y => G.Adj y x ∧ q+1 ≤ degIn G W y by
      ext;simp [Y,G.adj_comm];tauto,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have t := degIn_sdiff_add G xw y
    rw [sdiff_singleton_eq_erase] at t
    have u : degIn G {x} y = if G.Adj y x then 1 else 0 := by
      rw [degIn_eq_filter,filter_singleton];split <;> simp
    rw [u] at t
    change degIn G W y - q ≤ degIn G (W.erase x) y - q + (if G.Adj y x ∧ q+1 ≤ degIn G W y then 1 else 0)
    split at t <;> split <;> rename_i ha hb <;> simp [ha] at hb <;> omega
  have c : (W.erase x).card+1=W.card := by rw [card_erase_of_mem xm];omega
  rw [←c,mul_add,mul_one] at e
  omega

set_option maxHeartbeats 2000000 in
theorem start94 {p : ℕ} (ka : k=2*a) (ac : A.card=a) (hn : 0 < n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬Nonempty (T.Copy G)) (b : Frame T A z a r d) (large : 10+2*r+2*p ≤ a) :
    ∃ W ⊆ H, ∃ Y ⊆ Hᶜ, (∀ x ∈ W, b.C.card+p ≤ degIn G Y x) ∧
      (∀ y ∈ Y, b.J.card+p ≤ degIn G W y) ∧
      ∃ f : PartEmb T G (b.J ∪ b.C), (∀ u ∈ b.J, f.toFun u ∈ W) ∧ ∀ u ∈ b.C, f.toFun u ∈ Y := by
  have e := card_add_card_compl A
  have host := card_add_card_compl H
  rw [Fintype.card_fin] at e host
  have hi : ∀ i ∈ H, 2*a ≤ G.degree i := by
    intro i m
    rw [←ka]
    exact (mem_filter.mp (eq ▸ m : i ∈ high G k)).2
  have cap : (a-2)*H.card ≤ (∑ y ∈ Hᶜ, min (a-1) (degIn G H y)) + ∑ u ∈ H, degIn G (H \ H) u := by
    apply clipAll77 (by omega : 8 ≤ a) hi _ Subset.rfl
    intro Y ys
    have v := rectangle69 hn ht eq med part (by omega) (by omega) (by omega) fail Subset.rfl ys
    rwa [ac,show Aᶜ.card=a+1 by omega] at v
  have full : (a-2)*H.card ≤ ∑ y ∈ Hᶜ, min (a-1) (degIn G H y) := by simpa [degIn] using cap
  have mass : ((3+r+p)+(5+r+p))*H.card ≤ ∑ y ∈ Hᶜ, degIn G H y :=
    (Nat.mul_le_mul_right _ (show (3+r+p)+(5+r+p) ≤ a-2 by omega)).trans
      (full.trans (sum_le_sum fun _ _ => min_le_right ..))
  obtain ⟨W,wh,ne,Y,yl,dx,dy⟩ := peel94 (by omega) (by omega) (card_pos.mp (by omega)) mass (by omega)
  have c := b.cc
  have j := b.jc
  obtain ⟨x,m⟩ := ne
  obtain ⟨i,l⟩ := card_pos.mp (show 0 < b.J.card by omega)
  have dis : Disjoint W Y := disjoint_left.mpr fun _ u v => mem_compl.mp (yl v) (wh u)
  obtain ⟨_,_,_,f,_,u,v⟩ := grow ht part b dis (fun i h => le_trans (by omega) (dx i h))
    (fun i h => le_trans (by omega) (dy i h)) (.inl ⟨l,m⟩)
  exact ⟨W,wh,Y,yl,fun i h => le_trans (by omega) (dx i h),
    fun i h => le_trans (by omega) (dy i h),f,u,v⟩
end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
variable {ι : Type} [Fintype ι] {M : ι → Finset (Fin n)}
def Feas94 (G : SimpleGraph (Fin n)) (H Q : Finset (Fin n)) (M : ι → Finset (Fin n))
    (j : Fin d → Fin n) (P : Finset (Fin d)) :=
  ∃ u w : Fin d → Fin n, Set.InjOn u P ∧ Set.InjOn w P ∧
    (∀ i ∈ P, Offer57 G H Q (j i) (u i) (w i)) ∧
    ∀ S : Finset ι, S.card ≤ (S.biUnion M \ (P.image u ∪ P.image w)).card

omit [DecidableRel G.Adj] in
omit [Fintype ι] in
theorem step94 {u w : Fin d → Fin n} (ui : Set.InjOn u P) (wi : Set.InjOn w P)
    (off : ∀ i ∈ P, Offer57 G H Q (j i) (u i) (w i))
    {k : Fin d} (o : k ∉ P) (a : Offer57 G H (Q ∪ (P.image u ∪ P.image w)) (j k) x y)
    (h : ∀ S : Finset ι, S.card ≤ ((S.biUnion M \ (P.image u ∪ P.image w)) \ {x,y}).card) :
    Feas94 G H Q M j (insert k P) := by
  have put (f : Fin d → Fin n) (v : Fin n) (inj : Set.InjOn f P) (vo : v ∉ P.image f) :
      Set.InjOn (update f k v) ↑(insert k P) ∧
      (insert k P).image (update f k v) = insert v (P.image f) := by
    have dif (i) (m : i ∈ P) : i ≠ k := fun e => o (e ▸ m)
    constructor
    · intro i m l b e
      rcases mem_insert.mp m with rfl|r <;> rcases mem_insert.mp b with eq|s
      · exact eq.symm
      · rw [update_self,update_of_ne (dif l s)] at e
        exact (vo (e.symm ▸ mem_image_of_mem f s)).elim
      · subst l
        rw [update_self,update_of_ne (dif i r)] at e
        exact (vo (e ▸ mem_image_of_mem f r)).elim
      rw [update_of_ne (dif i r),update_of_ne (dif l s)] at e
      exact inj r s e
    rw [image_insert,update_self,image_congr (show ∀ i ∈ P, update f k v i=f i from
      fun i m => update_of_ne (dif i m) ..)]
  obtain ⟨b,c,r,t,g⟩ := a
  obtain ⟨i,l⟩ := put u x ui (fun m => c (mem_union_right _ (mem_union_left _ m)))
  obtain ⟨p,q⟩ := put w y wi (fun m => t (mem_union_right _ (mem_union_right _ m)))
  refine ⟨_,_,i,p,?_,?_⟩
  · intro v m
    rcases mem_insert.mp m with e|s
    · subst v
      rw [update_self,update_self]
      exact ⟨b,fun m => c (mem_union_left _ m),r,fun m => t (mem_union_left _ m),g⟩
    have ne : v ≠ k := fun e => o (e ▸ s)
    rw [update_of_ne ne,update_of_ne ne]
    exact off v s
  intro S
  rw [l,q,show S.biUnion M \ (insert x (P.image u) ∪ insert y (P.image w)) =
    (S.biUnion M \ (P.image u ∪ P.image w)) \ {x,y} by
      ext;simp only [mem_sdiff,mem_union,mem_insert,mem_singleton];tauto]
  exact h S

theorem maximal94 (qh : Q ⊆ H) (own : ∀ i, j i ∈ Q) (hall : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card) :
    ∃ P, Feas94 G H Q M j P ∧ (∀ D, Feas94 G H Q M j D → D.card ≤ P.card) ∧
      ∃ R E, R ⊆ H ∧ E ⊆ Hᶜ ∧ Q ⊆ R ∧ R.card+E.card ≤ Q.card+2*P.card+Fintype.card ι ∧
        ∀ i ∉ P, j i ∈ shut70 G H R ∧ low G H (j i) ⊆ E ∪ trap70 G H R := by
  let C := (univ : Finset (Finset (Fin d))).filter (Feas94 G H Q M j)
  have init : Feas94 G H Q M j ∅ := by
    refine ⟨j,j,by simp,by simp,by simp,?_⟩
    simpa using hall
  obtain ⟨P,m,mx⟩ := exists_max_image C card ⟨∅,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  have f := (mem_filter.mp m).2
  have top (D) (w : Feas94 G H Q M j D) : D.card ≤ P.card := mx D (mem_filter.mpr ⟨mem_univ _,w⟩)
  refine ⟨P,f,top,?_⟩
  obtain ⟨u,w,ui,wi,off,h⟩ := f
  let U := P.image u ∪ P.image w
  let L (i : ι) := M i \ U
  let X := (univ \ P).image j
  have eq (S : Finset ι) : S.biUnion L = S.biUnion M \ U := by
    ext; simp only [L,mem_biUnion,mem_sdiff];grind
  have hl (S : Finset ι) : S.card ≤ (S.biUnion L).card := by rw [eq];exact h S
  have sub : X ⊆ (Q ∪ U) ∩ H := image_subset_iff.mpr fun i _ =>
    mem_inter.mpr ⟨mem_union_left _ (own i),qh (own i)⟩
  have b (x) (xm : x ∈ X) (y z) (a : Offer57 G H (Q ∪ U) x y z)
      (hv : ∀ S : Finset ι, S.card ≤ (S.biUnion L \ {y,z}).card) : False := by
    obtain ⟨i,im,rfl⟩ := mem_image.mp xm
    have o := (mem_sdiff.mp im).2
    simp_rw [eq] at hv
    have le := top _ (step94 ui wi off o a hv)
    rw [card_insert_of_notMem o] at le
    omega
  obtain ⟨R,E,rs,es,q,le,r,s⟩ := blockedRegion hl sub b
  refine ⟨R,E,rs,es,fun _ m => q (mem_inter.mpr ⟨mem_union_left _ m,qh m⟩),?_,?_⟩
  · have := card_union_le Q U
    have t : U.card ≤ P.card+P.card := (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
    omega
  intro i m
  have a : j i ∈ X := mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,m⟩)
  exact ⟨r a,s _ a⟩
end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
namespace LKS.Round94
open scoped Classical
variable {n : ℕ}
theorem commonSix94 {D U A B : Finset (Fin n)}
    (dc : D.card=14) (us : U ⊆ D) (asub : A ⊆ D) (bsub : B ⊆ D)
    (u : 8 ≤ U.card) (a : 7 ≤ A.card) (b : 7 ≤ B.card)
    (ia : (A ∩ U).card ≤ 1) (ib : (B ∩ U).card ≤ 1) :
    U.card=8 ∧ D \ U ⊆ A ∩ B ∧ 6 ≤ (A ∩ B).card := by
  have ca := card_union_add_card_inter A U
  have cb := card_union_add_card_inter B U
  have sa := union_subset asub us
  have sb := union_subset bsub us
  have := card_le_card sa
  have := card_le_card sb
  have ea := eq_of_subset_of_card_le sa (by omega)
  have eb := eq_of_subset_of_card_le sb (by omega)
  have sub : D \ U ⊆ A ∩ B := by
    intro v m
    obtain ⟨vm,o⟩ := mem_sdiff.mp m
    exact mem_inter.mpr ⟨(mem_union.mp (ea.symm ▸ vm : v ∈ A ∪ U)).resolve_right o,
      (mem_union.mp (eb.symm ▸ vm : v ∈ B ∪ U)).resolve_right o⟩
  have le := card_le_card sub
  rw [card_sdiff_of_subset us] at le
  exact ⟨by omega,sub,by omega⟩

theorem disjointChoices94 {α β : Type} [Fintype β] (sz : 3 ≤ Fintype.card β)
    (off : α → α) (ne : ∀ i, i ≠ off i)
    (M : α → β → Finset (Fin n)) (live : ∀ i j, (M i j).Nonempty)
    (no : ∀ i k, i ≠ k → ∀ j l, j ≠ l → ∀ x ∈ M i j, ∀ y ∈ M k l, x=y)
    (i : α) (j : β) :
    ∃ w, ∀ k l, M k l = {w} := by
  classical
  have row (r : α) (p q : β) (x y) (h : x ∈ M r p) (g : y ∈ M r q) : x=y := by
    obtain ⟨l,_,t⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p,q} : Finset β).card < (univ : Finset β).card by
        have := card_insert_le p ({q} : Finset β)
        rw [card_singleton] at this
        rw [card_univ];omega)
    simp only [mem_insert,mem_singleton,not_or] at t
    obtain ⟨z,m⟩ := live (off r) l
    exact (no r _ (ne r) p l (Ne.symm t.1) _ h _ m).trans
      (no r _ (ne r) q l (Ne.symm t.2) _ g _ m).symm
  obtain ⟨w,m⟩ := live i j
  refine ⟨w,?_⟩
  intro k l
  have same (x) (xm : x ∈ M k l) : x=w := by
    by_cases e : k=i
    · subst k
      exact row _ _ _ _ _ xm m
    obtain ⟨p,_,o⟩ := exists_mem_notMem_of_card_lt_card
      (show ({j} : Finset β).card < (univ : Finset β).card by rw [card_singleton,card_univ];omega)
    obtain ⟨z,h⟩ := live k p
    exact (row _ _ _ _ _ xm h).trans (no k i e p j (fun a => o (mem_singleton.mpr a)) _ h _ m)
  ext x
  rw [mem_singleton]
  constructor
  · exact same _
  intro h
  obtain ⟨v,b⟩ := live k l
  exact ((same v b).trans h.symm) ▸ b
end LKS.Round94


open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
variable {h : ℤ}
theorem critical94 (e : Peak94 G H Q V F j P h) :
    ∃ S Z X Y, legal94 G H Q V S Z ∧ value94 G H Q F j P S Z = h ∧
      legal94 G H Q V X Y ∧ value94 G H Q F j P X Y = h ∧
      ∀ v, (∀ s z, legal94 G H Q V s z → value94 G H Q F j P s z = h →
        v ∈ z ∪ exits G H Q s z) ↔ v ∈ Z ∪ exits G H Q S Y := by
  obtain ⟨s,z,t,y,l,a,m,b,w⟩ := extremes94 e
  refine ⟨s,z,t,y,l,a,m,b,fun v => ⟨?_,?_⟩⟩
  · intro all
    rcases mem_union.mp (all s z l a) with f|f
    · exact mem_union_left _ f
    obtain ⟨lo,i,_⟩ := mem_filter.mp f
    have no : v ∉ y := fun p => mem_compl.mp lo (mem_sdiff.mp (m.2.1 p)).1
    have c := (mem_union.mp (all t y m b)).resolve_left no
    exact mem_union_right _ (mem_filter.mpr ⟨lo,i,(mem_filter.mp c).2.2⟩)
  intro f u r c g
  obtain ⟨su,zr,_,ry⟩ := w u r c g
  rcases mem_union.mp f with i|i
  · exact mem_union_left _ (zr i)
  obtain ⟨lo,⟨p,pm,pa⟩,q,qm,o,qa⟩ := mem_filter.mp i
  exact mem_union_right _ (mem_filter.mpr ⟨lo,⟨p,su pm,pa⟩,q,qm,fun i => o (ry i),qa⟩)

variable {ι : Type} [Fintype ι] {M : ι → Finset (Fin n)}
omit [DecidableRel G.Adj] in
theorem jointDomain94 :
    Feas94 G H Q M j P ↔ ∃ f : ι → Fin n, Injective f ∧ (∀ i, f i ∈ M i) ∧
      Pack69 G H (Q ∪ univ.image f) (fun i : P => j i.val) := by
  constructor
  · rintro ⟨u,w,ui,wi,off,hall⟩
    obtain ⟨f,fi,fm⟩ := (avoid ..).mpr hall
    refine ⟨f,fi,fun i => (fm i).1,fun i => u i.val,fun i => w i.val,
      fun i k eq => Subtype.ext (ui i.property k.property eq),
      fun i k eq => Subtype.ext (wi i.property k.property eq),?_⟩
    intro i
    obtain ⟨a,b,c,l,g⟩ := off i.val i.property
    refine ⟨a,?_,c,?_,g⟩
    · intro m
      obtain ⟨k,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left b)
      exact (fm k).2 (mem_union_left _ (mem_image.mpr ⟨_,i.property,e.symm⟩))
    intro m
    obtain ⟨k,_,e⟩ := mem_image.mp ((mem_union.mp m).resolve_left l)
    exact (fm k).2 (mem_union_right _ (mem_image.mpr ⟨_,i.property,e.symm⟩))
  rintro ⟨f,fi,fm,u,w,ui,wi,off⟩
  let U (i : Fin d) := if m : i ∈ P then u ⟨i,m⟩ else j i
  let W (i : Fin d) := if m : i ∈ P then w ⟨i,m⟩ else j i
  have eu i (m : i ∈ P) : U i = u ⟨i,m⟩ := dif_pos m
  have ew i (m : i ∈ P) : W i = w ⟨i,m⟩ := dif_pos m
  refine ⟨U,W,?_,?_,?_,(avoid ..).mp ⟨f,fi,?_⟩⟩
  · intro i a k b eq
    rw [eu i a,eu k b] at eq
    exact congrArg Subtype.val (ui eq)
  · intro i a k b eq
    rw [ew i a,ew k b] at eq
    exact congrArg Subtype.val (wi eq)
  · intro i m
    rw [eu i m,ew i m]
    obtain ⟨a,b,c,l,g⟩ := off ⟨i,m⟩
    exact ⟨a,fun p => b (mem_union_left _ p),c,fun p => l (mem_union_left _ p),g⟩
  intro i
  refine ⟨fm i,?_⟩
  intro t
  rcases mem_union.mp t with m|m
  · obtain ⟨k,b,e⟩ := mem_image.mp m
    rw [eu k b] at e
    exact (off ⟨k,b⟩).2.1 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))
  obtain ⟨k,b,e⟩ := mem_image.mp m
  rw [ew k b] at e
  exact (off ⟨k,b⟩).2.2.2.1 (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e.symm⟩))

theorem jointMin94 (qh : Q ⊆ H) (own : ∀ i, j i ∈ Q) (sup : ∀ i, j i ∈ V)
    (hall : ∀ S : Finset ι, S.card ≤ (S.biUnion M).card) :
    ∃ P, Feas94 G H Q M j P ∧ (∀ D, Feas94 G H Q M j D → D.card ≤ P.card) ∧
      (∃ f : ι → Fin n, Injective f ∧ (∀ i, f i ∈ M i) ∧
        Peak94 G H Q V (univ.image f) j univ ((d : ℤ)-P.card)) ∧
      ∀ f : ι → Fin n, Injective f → (∀ i, f i ∈ M i) →
        ∀ h, Peak94 G H Q V (univ.image f) j univ h → (d : ℤ)-P.card ≤ h := by
  obtain ⟨D,a,top,_⟩ := maximal94 (G := G) qh own hall
  have le (f : ι → Fin n) (fi : Injective f) (fm : ∀ i, f i ∈ M i)
      (h) (e : Peak94 G H Q V (univ.image f) j univ h) : (d : ℤ)-D.card ≤ h := by
    obtain ⟨U,_,p,b⟩ := exact94 qh sup e
    have := top U (jointDomain94.mpr ⟨f,fi,fm,p⟩)
    rw [card_univ,Fintype.card_fin] at b
    omega
  refine ⟨D,a,top,?_,le⟩
  obtain ⟨f,fi,fm,p⟩ := jointDomain94.mp a
  obtain ⟨h,e⟩ := peakExists94 G H Q V (univ.image f) j univ
  have l := le f fi fm h e
  obtain ⟨s,z,ls,v⟩ := e.2
  have b := (omissions94 qh sup (subset_univ D) p ls v).1
  rw [card_univ,Fintype.card_fin] at b
  exact ⟨f,fi,fm,by rw [show (d : ℤ)-D.card=h by omega];exact e⟩
end LKS.Round94
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round78 LKS.Round77 LKS.Round80
open LKS.Round88
namespace LKS.Round94
open LKS.Round92
open scoped Classical
variable {n k a : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj]
variable {A : Finset (Fin (k+1))} {z : Fin (k+1)}
variable {r t : ℕ} {X Y H Q F : Finset (Fin n)}
open LKS.Round86 (low)
open LKS.Uniform (Label mark debits)
variable {B : Finset (Fin n)} {g : Label n}
variable {m d : ℕ}
variable {W U R L : Finset (Fin n)} {x y : Fin n}
open LKS.Round90
open LKS.Round93
variable {V S Z D B₁ : Finset (Fin n)} {j : Fin d → Fin n} {P : Finset (Fin d)}
theorem preselect94 {ι : Type} [Fintype ι] (M : ι → Finset (Fin n)) (B : Finset (Fin n))
    (h : ∀ i, B.card+Fintype.card ι ≤ (M i).card) :
    ∃ f : ι → Fin n, Injective f ∧ ∀ i, f i ∈ M i ∧ f i ∉ B := by
  apply (avoid ..).mpr
  intro D
  rcases D.eq_empty_or_nonempty with rfl|⟨i,m⟩
  · simp
  have sub : M i ⊆ D.biUnion M := subset_biUnion_of_mem M m
  have le := (h i).trans (card_le_card sub)
  have := card_sdiff_add_card_inter (D.biUnion M) B
  have := card_le_card (show D.biUnion M ∩ B ⊆ B from inter_subset_right)
  have := card_le_univ D
  omega

set_option maxHeartbeats 1600000 in
theorem advance94 (ka : k=2*a) (ac : A.card=a) (hn : 0 < n) (ht : T.IsTree)
    (eq : H=high G k) (med : n ≤ 2*H.card)
    (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : a-3 ≤ (univ.filter fun i => T.degree i = 1).card)
    (fail : ¬Nonempty (T.Copy G)) (b : Frame T A z a r d)
    (P : Finset (Fin d)) (large : 10+2*r+2*P.card ≤ a) :
    ∃ f : PartEmb T G (b.J ∪ b.C), (∀ i ∈ b.J, f.toFun i ∈ H) ∧
      (∀ c ∈ b.C, f.toFun c ∉ H) ∧
      Feas94 G H (b.J.image f.toFun) (fun c : b.C => {f.toFun c.val}) (f.toFun ∘ b.u) P := by
  obtain ⟨W,wh,Y,yl,dx,dy,f,fw,fy⟩ := start94 ka ac hn ht eq med part many fail b large
  let Q := b.J.image f.toFun
  let F := b.C.image f.toFun
  have qh : Q ⊆ H := image_subset_iff.mpr fun i m => wh (fw i m)
  have fl : F ⊆ Hᶜ := image_subset_iff.mpr fun i m => yl (fy i m)
  refine ⟨f,fun i m => wh (fw i m),fun c m => mem_compl.mp (yl (fy c m)),jointDomain94.mpr ?_⟩
  let g : b.C → Fin n := fun c => f.toFun c.val
  have ge : univ.image g = F := by
    ext y
    constructor
    · rintro m
      obtain ⟨c,_,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ c.property
    intro m
    obtain ⟨i,l,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨⟨i,l⟩,mem_univ _,rfl⟩
  refine ⟨g,fun c l h => Subtype.ext (f.injOn (mem_union_right _ c.property)
    (mem_union_right _ l.property) h),fun _ => mem_singleton_self _,?_⟩
  rw [ge]
  obtain ⟨u,ui,um⟩ := preselect94 (fun i : P => G.neighborFinset (f.toFun (b.u i.val)) ∩ Y) F
    (fun i => by
      rw [Fintype.card_coe]
      exact le_trans (Nat.add_le_add_right card_image_le _) (dx _ (fw _ (b.root i.val))))
  obtain ⟨w,wi,wm⟩ := preselect94 (fun i : P => G.neighborFinset (u i) ∩ W) Q
    (fun i => by
      rw [Fintype.card_coe]
      exact le_trans (Nat.add_le_add_right card_image_le _) (dy _ (mem_inter.mp (um i).1).2))
  refine ⟨u,w,ui,wi,?_⟩
  intro i
  have lo := mem_compl.mp (yl (mem_inter.mp (um i).1).2)
  have hi := wh (mem_inter.mp (wm i).1).2
  exact ⟨(G.mem_neighborFinset ..).mp (mem_inter.mp (um i).1).1,
    fun m => lo (qh ((mem_union.mp m).resolve_right (um i).2)),hi,
    fun m => mem_compl.mp (fl ((mem_union.mp m).resolve_left (wm i).2)) hi,
    .inr ⟨lo,(G.mem_neighborFinset ..).mp (mem_inter.mp (wm i).1).1⟩⟩
end LKS.Round94

#check LKS.Round94.legal94
#print axioms LKS.Round94.legal94
#check LKS.Round94.value94
#print axioms LKS.Round94.value94
#check LKS.Round94.lattice94
#print axioms LKS.Round94.lattice94
#check LKS.Round94.super94
#print axioms LKS.Round94.super94
#check LKS.Round94.Peak94
#print axioms LKS.Round94.Peak94
#check LKS.Round94.peakExists94
#print axioms LKS.Round94.peakExists94
#check LKS.Round94.partialDual94
#print axioms LKS.Round94.partialDual94
#check LKS.Round94.extremes94
#print axioms LKS.Round94.extremes94
#check LKS.Round94.drop94
#print axioms LKS.Round94.drop94
#check LKS.Round94.exact94
#print axioms LKS.Round94.exact94
#check LKS.Round94.omissions94
#print axioms LKS.Round94.omissions94
#check LKS.Round94.cell94
#print axioms LKS.Round94.cell94
#check LKS.Round94.insertCost94
#print axioms LKS.Round94.insertCost94
#check LKS.Round94.exchange94
#print axioms LKS.Round94.exchange94
#check LKS.Round94.peel94
#print axioms LKS.Round94.peel94
#check LKS.Round94.start94
#print axioms LKS.Round94.start94
#check LKS.Round94.Feas94
#print axioms LKS.Round94.Feas94
#check LKS.Round94.step94
#print axioms LKS.Round94.step94
#check LKS.Round94.maximal94
#print axioms LKS.Round94.maximal94
#check LKS.Round94.commonSix94
#print axioms LKS.Round94.commonSix94
#check LKS.Round94.disjointChoices94
#print axioms LKS.Round94.disjointChoices94
#check LKS.Round94.critical94
#print axioms LKS.Round94.critical94
#check LKS.Round94.jointDomain94
#print axioms LKS.Round94.jointDomain94
#check LKS.Round94.jointMin94
#print axioms LKS.Round94.jointMin94
#check LKS.Round94.preselect94
#print axioms LKS.Round94.preselect94
#check LKS.Round94.advance94
#print axioms LKS.Round94.advance94
