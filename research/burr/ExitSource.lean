import ExitRepair
namespace BurrP1.Twin.Spine.Exit
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {d b : ℕ}

def SourceFork (A : V → V → Prop) [DecidableRel A] (d b : ℕ) :=
  ∃ y x z : V, A y x ∧ A x z ∧ y ≠ x ∧ y ≠ z ∧ x ≠ z ∧
    b ≤ (out A univ y \ {x,z}).card ∧
    d ≤ (inc A univ y \ (insert z (out A univ y))).card

theorem sourceFork (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*d+2*b+4 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) : SourceFork A d b := by
  by_contra no
  let H := univ.filter fun v => d+1 ≤ (inc A univ v).card
  let R := univ \ H
  let B := H.filter fun v => (out A univ v).card ≤ b
  let C := H \ B
  have high (y x) (hy : y ∈ C) (hx : x ∈ C) (yx : A y x) : False := by
    have ge (a) (ha : a ∈ C) : b < (out A univ a).card := by
      obtain ⟨ah,nb⟩ := mem_sdiff.mp ha
      exact lt_of_not_ge fun h => nb (mem_filter.mpr ⟨ah,h⟩)
    let O := out A univ y
    have xo : x ∈ O := mem_filter.mpr ⟨mem_univ _,yx⟩
    obtain ⟨z,xz,slots⟩ : ∃ z, A x z ∧ b ≤ (O \ {x,z}).card := by
      by_cases plenty : b+2 ≤ O.card
      · obtain ⟨z,zm⟩ := card_pos.mp (show 0 < (out A univ x).card from by have := ge x hx;omega)
        refine ⟨z,(mem_filter.mp zm).2,?_⟩
        have a := card_sdiff_add_card_inter O ({x,z} : Finset V)
        have e := (card_le_card (show O ∩ ({x,z} : Finset V) ⊆ {x,z} from inter_subset_right)).trans
          (show ({x,z} : Finset V).card ≤ 2 from (card_insert_le _ _).trans (by simp))
        omega
      have t := card_erase_add_one xo
      obtain ⟨z,zm,no⟩ := exists_mem_notMem_of_card_lt_card
        (s:=O.erase x) (t:=out A univ x) (by have a := ge y hy;change b < O.card at a;have := ge x hx;omega)
      have xz := (mem_filter.mp zm).2
      have ne : z ≠ x := by rintro rfl;exact ori _ _ xz xz
      have sub : O.erase x ⊆ O \ {x,z} := by
        intro v m
        obtain ⟨e,vo⟩ := mem_erase.mp m
        refine mem_sdiff.mpr ⟨vo,?_⟩
        simp only [mem_insert,mem_singleton]
        exact fun a => a.elim e (fun e => no (e ▸ m))
      exact ⟨z,xz, (show b ≤ (O.erase x).card by have := ge y hy;change b < O.card at this;omega).trans (card_le_card sub)⟩
    have yx' : y ≠ x := by rintro rfl;exact ori _ _ yx yx
    have yz' : y ≠ z := by rintro rfl;exact ori _ _ yx xz
    have xz' : x ≠ z := by rintro rfl;exact ori _ _ xz xz
    apply no
    refine ⟨y,x,z,yx,xz,yx',yz',xz',slots,?_⟩
    have big := (mem_filter.mp (mem_sdiff.mp hy).1).2
    have bound : inc A univ y ∩ insert z O ⊆ {z} := by
      intro v hv
      obtain ⟨t,h⟩ := mem_inter.mp hv
      have vy := (mem_filter.mp t).2
      rcases mem_insert.mp h with rfl|e
      · exact mem_singleton_self _
      exact (ori _ _ vy ((mem_filter.mp e).2)).elim
    have a := card_le_card bound
    rw [card_singleton] at a
    have := card_sdiff_add_card_inter (inc A univ y) (insert z O)
    change d ≤ (inc A univ y \ insert z O).card
    omega
  have bout (v) (h : v ∈ B) : (inc (Thirteen.flip A) B v).card < b+1 := by
    have t : (inc (Thirteen.flip A) B v).card ≤ (out A univ v).card :=
      liftOut A v B
    have := (mem_filter.mp h).2
    omega
  have rin (v) (h : v ∈ R) : (inc A R v).card < d+1 := by
    have t := card_le_card (show inc A R v ⊆ inc A univ v from filter_subset_filter _ (subset_univ _))
    exact t.trans_lt (lt_of_not_ge fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  obtain ⟨q,bp⟩ := cheap (Thirteen.flip A) B bout
  obtain ⟨r,rp⟩ := cheap A R rin
  let f (x : V) : Fin (2*d+2*b+3) :=
    ⟨if x ∈ B then (q x).val else if x ∈ C then 2*b+1 else 2*b+2+(r x).val,by
      have := (q x).isLt
      have := (r x).isLt
      split_ifs <;> omega⟩
  have rc (v) (hb : v ∉ B) (hc : v ∉ C) : v ∈ R := by
    apply mem_sdiff.mpr
    exact ⟨mem_univ _,fun h => hc (mem_sdiff.mpr ⟨h,hb⟩)⟩
  have proper {x y} (e : (fromRel A).Adj x y) : f x ≠ f y := by
    intro same
    have ex := congrArg Fin.val same
    have bx := (q x).isLt
    have by' := (q y).isLt
    dsimp only [f] at ex
    split_ifs at ex with h j l k
    all_goals try omega
    · exact (reverseProper A bp) x h y j e (Fin.ext ex)
    · rcases ((fromRel_adj _ _ _).mp e).2 with a|a
      · exact high _ _ (by assumption) (by assumption) a
      exact high _ _ (by assumption) (by assumption) a
    exact rp x (rc x (by assumption) (by assumption)) y (rc y (by assumption) (by assumption)) e (Fin.ext (by omega))
  have nc : (fromRel A).Colorable (2*d+2*b+3) := ⟨Coloring.mk f proper⟩
  have lt : 2*d+2*b+4 ≤ 2*d+2*b+3 := by
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr nc)
  omega

theorem sourceRealized (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x)
    (chi : ((2*d+2*b+4 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Realized A (fun _ : Fin d => (2 : Fin 3)) (fun _ : Fin b => (2 : Fin 3)) := by
  obtain ⟨y,x,z,yx,xz,nyx,nyz,nxz,outs,ins⟩ := sourceFork A ori chi
  let p := fun i : Fin 3 => if i.val=2 then y else if i.val=1 then x else z
  obtain ⟨g,gi,ge⟩ := choose (fun _ : Fin b => out A univ y \ {x,z}) (fun _ => outs)
  obtain ⟨l,li,le⟩ := choose (fun _ : Fin d => inc A univ y \ insert z (out A univ y)) (fun _ => ins)
  have pi : Function.Injective p := by
    intro i j e
    unfold p at e
    split_ifs at e <;> first | omega | contradiction | exact False.elim (nyx e.symm) |
      exact False.elim (nyz e.symm) | exact False.elim (nxz e.symm)
  have outGood (j) := mem_sdiff.mp (ge j)
  have inGood (j) := mem_sdiff.mp (le j)
  have pgi (i j) : p i ≠ g j := by
    have yg : y ≠ g j := by
      intro e
      have arc := (mem_filter.mp (outGood j).1).2
      rw [← e] at arc
      exact ori _ _ arc arc
    have xg : x ≠ g j := fun e => (outGood j).2 (by simp [e])
    have zg : z ≠ g j := fun e => (outGood j).2 (by simp [e])
    unfold p
    split_ifs <;> assumption
  have pli (i j) : p i ≠ l j := by
    have ly := (mem_filter.mp (inGood j).1).2
    have yl : y ≠ l j := by
      rintro e
      rw [← e] at ly
      exact ori _ _ ly ly
    have xl : x ≠ l j := fun e => ori _ _ yx (by rwa [← e] at ly)
    have zl : z ≠ l j := fun e => (inGood j).2 (e ▸ mem_insert_self _ _)
    unfold p
    split_ifs <;> assumption
  refine ⟨p,g,l,Thirteen.joinInj (Thirteen.joinInj pi gi pgi) li ?_,?_,?_,?_⟩
  · rintro (i|i) j e
    · exact pli i j e
    exact (inGood j).2 (e ▸ mem_insert_of_mem (outGood i).1)
  · intro i j e
    by_cases t : i.val=0
    · have := show j.val=1 by omega
      simpa [p,t,this] using xz
    have t' : i.val=1 := by omega
    have t'' : j.val=2 := by omega
    simpa [p,t',t''] using yx
  · intro j
    simpa [p] using (mem_filter.mp (outGood j).1).2
  intro j
  simpa [p] using (mem_filter.mp (inGood j).1).2

theorem sourceInDigraph (D : Digraph V)
    (chi : ((2*d+2*b+4 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    Realized D.Adj (fun _ : Fin d => (2 : Fin 3)) (fun _ : Fin b => (2 : Fin 3)) := by
  obtain ⟨E,ori,sub,he⟩ := Density.pruneHost D
  rw [← he] at chi
  obtain ⟨p,g,l,inj,path,out,inc⟩ := sourceRealized E.Adj ori chi
  exact ⟨p,g,l,inj,fun _ _ e => sub _ _ (path _ _ e),fun _ => sub _ _ (out _),fun _ => sub _ _ (inc _)⟩

def ShortEdge : ((Fin 3 ⊕ Fin b) ⊕ Fin d) → ((Fin 3 ⊕ Fin b) ⊕ Fin d) → Prop
  | .inl (.inl j), .inl (.inl i) => i.val+1=j.val
  | .inl (.inl j), .inl (.inr _) => j.val=2
  | .inr _, .inl (.inl i) => i.val=2
  | _,_ => False

def ShortSource {k : ℕ} (T : Digraph (Fin k)) :=
  ∃ d b : ℕ, ∃ e : Fin k ≃ ((Fin 3 ⊕ Fin b) ⊕ Fin d),
    ∀ x y, T.Adj x y → ShortEdge (e x) (e y)

theorem shortEmbed {k : ℕ} (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : ShortSource T) : ContainsSubdigraph D T := by
  obtain ⟨d,b,e,arcs⟩ := shape
  have size : k = 3+b+d := by simpa using Fintype.card_congr e
  rw [show 2*k-2=2*d+2*b+4 by omega] at chi
  obtain ⟨p,g,l,inj,path,out,inc⟩ := sourceInDigraph D chi
  let f := Sum.elim (Sum.elim p g) l
  have copy : ∀ u v, ShortEdge u v → D.Adj (f u) (f v) := by
    rintro ((i|i)|i) ((j|j)|j) h <;> simp only [ShortEdge] at h
    · exact path _ _ h
    · have t : i = 2 := Fin.ext (by simpa using h)
      subst i
      exact out _
    have t : j = 2 := Fin.ext (by simpa using h)
    subst j
    exact inc _
  exact ⟨f ∘ e,inj.comp e.injective,fun _ _ h => copy _ _ (arcs _ _ h)⟩

theorem shortDual {k : ℕ} (D : Digraph V)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : ShortSource (rev T)) : ContainsSubdigraph D T := by
  have same : fromRel (rev D).Adj = fromRel D.Adj := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    rw [fromRel_adj,fromRel_adj]
    exact and_congr_right (fun _ => ⟨Or.symm,Or.symm⟩)
  rw [← same] at chi
  obtain ⟨f,fi,fe⟩ := shortEmbed (rev D) chi (rev T) shape
  exact ⟨f,fi,fun x y a => fe y x a⟩

#print axioms sourceFork
#print axioms sourceRealized
#print axioms sourceInDigraph
#print axioms shortEmbed
#print axioms shortDual
end BurrP1.Twin.Spine.Exit
