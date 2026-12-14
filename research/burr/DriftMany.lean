import DriftReserve
namespace BurrP1.Twin.Spine.Drift
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {a c n l t d m s j R : ℕ}

set_option maxHeartbeats 2900000 in
theorem many (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (pos : 2 ≤ r.val) (len : c=r.val+1+a)
    (span : 3*r.val-3 ≤ a) (fit : l+(2*r.val-2) ≤ a) (extra : 3*r.val ≤ a+l+3)
    (large : r.val ≤ t) (long : n=r.val+1+2*a+2*(l+t))
    (budget : c+(l+t)=m+2) (f : V → ℕ) (ok : Wide.Stage A m s f)
    (reach : ∃ v, n+r.val-1 ≤ f v) : ContainsSubdigraph D (Relay.target r l t) := by
  let R : Fin n := ⟨r.val,by omega⟩
  have rr : R.val=r.val := rfl
  obtain ⟨g,w,gi,sep,path,br,bounds,wp,wh,mono,_⟩ :=
    Jump.forkTrace A ok.path R (by omega) reach
  have cap (i : Fin n) : 0 < f (g i) ∧ f (g i) ≤ i.val+r.val :=
    ⟨(bounds i).1,(bounds i).2.1⟩
  have inj : Function.Injective g := Function.Injective.of_comp gi
  by_contra miss
  have deg := tipStock A f ok w wp (j:=r.val) wh (c:=c) (d:=l+t) budget
  obtain ⟨K,j,idx,e,paid,mass,prior⟩ := advance D A ori sub r pos (by omega) large
    (by omega) budget f ok g w gi sep path cap mono R rr br deg miss
  obtain ⟨q,_,lt,cnt⟩ := ok.safe _ (cap K).1
  obtain ⟨U,us,sz,cheap⟩ := cut A g w f cap pos (by omega) mass prior q (by have := cap K;omega)
  let h := fun i : Fin (n-j) => (⟨j+i.val,by omega⟩ : Fin n)
  let P : Fin (n-j) := ⟨r.val,by omega⟩
  have hp : h P=K := Fin.ext (by dsimp [h,P];omega)
  have pp : P.val=r.val := rfl
  let u := g ∘ h
  have up : u P=g K := by simp [u,hp]
  have hi : Function.Injective h := by
    intro i k a
    have := congrArg Fin.val a
    dsimp [h] at this;exact Fin.ext (by omega)
  have dis (i) : u i ∉ U := by
    intro v
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_inter.mp (us v)).2
    have a : z=h i := inj eq
    have b := (mem_filter.mp hz).2
    rw [a] at b;dsimp [h] at b;omega
  have pe (i k) (b : i.val+1=k.val) : clearOf A U (u k) (u i) :=
    ⟨path _ _ (by dsimp [h];omega),dis _⟩
  have raw := after A ori P u f (a:=a) (l:=l) (t:=t) (m:=m) (by omega) (by omega)
    (fun _ _ b => path _ _ (by dsimp [h];omega)) q (by rw [up];exact cnt) U cheap
  obtain ⟨b,bi,bp,_,_,arcs,slots⟩ := sectionOf (clearOf A U) r P len (by omega)
    (j:=0) (by omega) fit (by omega) u (inj.comp hi) pe (by rw [pp] at raw;exact raw)
  apply miss
  have pivot : (u ∘ b) r=u P := by simp only [Function.comp_apply,bp]
  refine finish D A ori sub r (u ∘ b) w ((inj.comp hi).comp bi) (fun _ => sep _)
    (fun i k a => (arcs i k a).1) (by rw [pivot,up];exact e) U ?_ sz.ge ?_
  · intro x hx
    refine mem_sdiff.mpr ⟨(mem_inter.mp (us hx)).1,?_⟩
    intro v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact dis (b i) hx
  rw [pivot]
  apply slots.trans
  apply card_le_card
  intro x hx
  obtain ⟨hx,free⟩ := mem_sdiff.mp hx
  obtain ⟨arc,no⟩ := (mem_filter.mp hx).2
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,arc⟩,fun z =>
    (mem_union.mp z).elim no (fun y => free (mem_union_right _ y))⟩
#print axioms many

end BurrP1.Twin.Spine.Drift
