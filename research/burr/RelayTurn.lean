import RelayHall
namespace BurrP1.Twin.Spine.Relay
open Finset SimpleGraph Wide
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c n a s m l t j : ℕ}

-- Move the fork j steps towards the source. Recycle the displaced
-- vertices as incoming leaves of a new tip. The other leaves go to the fork.
def target (r : Fin c) (l t : ℕ) : Digraph (Wide.Base c ⊕ (Fin l ⊕ Fin t)) :=
  ⟨fun x y => match x,y with
    | .inl v,.inl w => Wide.Link r v w
    | .inr (.inl _),.inl (.inl k) => k=r
    | .inr (.inr _),.inl (.inr _) => True
    | _,_ => False⟩

def Tip (A : V → V → Prop) (g : Fin n → V) (K : Fin n) (j t : ℕ) :=
  ∃ (y : V) (u : Fin t → Fin n), Function.Injective u ∧ (∀ i, g i ≠ y) ∧ A (g K) y ∧
    ∀ v, (u v).val < j ∧ A (g (u v)) y

set_option maxHeartbeats 3000000 in
theorem turn (D : Digraph V) (A : V → V → Prop) [DecidableRel A]
    (ori : ∀ x y, A x y → ¬ A y x) (sub : ∀ x y, A x y → D.Adj x y)
    (r : Fin c) (K : Fin n) (len : c=r.val+1+a) (arm : 0<a)
    (idx : K.val=r.val+j) (room : K.val+1+2*a+2*l ≤ n)
    (g : Fin n → V) (gi : Function.Injective g)
    (path : ∀ v w, v.val+1=w.val → A (g w) (g v))
    (stock : 2*l+a+1 ≤ 2*(inc A univ (g K) \ Arm.prefixSet K g).card)
    (tip : Tip A g K j t) : ContainsSubdigraph D (target r l t) := by
  obtain ⟨y,u,ui,off,e,hit⟩ := tip
  let Q (v : ℕ) : Fin n := if k : K.val+1+v<n then ⟨K.val+1+v,k⟩ else K
  let q := g ∘ Q
  have qv (v) (h : v < 2*a+2*l) : (Q v).val=K.val+1+v := by
    have b : K.val+1+v<n := by omega
    simp [Q,b]
  let B := Arm.prefixSet K g
  have free (v) (h : v < 2*a+2*l) : q v ∉ B := by
    intro hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hx
    have b := (mem_filter.mp hi).2
    have c' : i.val=(Q v).val := congrArg Fin.val (gi eq)
    have := qv v h
    omega
  have qi (v z) (h : v < 2*a+2*l) (k : z < 2*a+2*l) (eq : q v=q z) : v=z := by
    have e' : (Q v).val=(Q z).val := congrArg Fin.val (gi eq)
    rw [qv v h,qv z k] at e';omega
  obtain ⟨b,cap,link,slots⟩ := Jump.choose A B (g K) q (r:=a-1) (a:=a) (d:=l)
    (by unfold Jump.Room;omega) (fun _ => path K (Q 0) (by rw [qv _ (by omega)])) free qi (by unfold B;omega)
  let h (i : Fin c) : Fin n := ⟨if i.val ≤ r.val then j+i.val else j+i.val+b,by split <;> omega⟩
  have hr : h r=K := Fin.ext (by dsimp [h];split <;> omega)
  have hi : Function.Injective h := by
    intro i k eq
    have := congrArg Fin.val eq
    apply Fin.ext
    simp only [h] at this;split_ifs at this <;> omega
  let p := g ∘ h
  have pe (i k : Fin c) (d : i.val+1=k.val) : A (p k) (p i) := by
    by_cases piv : i=r
    · subst i
      have eq : h k=Q b := Fin.ext (by rw [qv _ (by omega)];dsimp [h];split <;> omega)
      simpa only [p,q,Function.comp_apply,hr,eq] using link arm
    have ne : i.val ≠ r.val := fun eq => piv (Fin.ext eq)
    apply path
    simp only [h];split_ifs <;> omega
  let S := B ∪ (Ico b (b+a)).image q
  have incl (v : Fin n) (le : v.val ≤ K.val) : g v ∈ S :=
    mem_union_left _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩)
  have mem (i) : p i ∈ S := by
    by_cases lo : i.val ≤ r.val
    · exact incl _ (by dsimp [h];split <;> omega)
    let v := b+(i.val-(r.val+1))
    have eq : Q v=h i := Fin.ext (by rw [qv _ (by unfold v;omega)];dsimp [h,v];split <;> omega)
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_Ico.mpr (by unfold v;omega),congrArg g eq⟩)
  let L := inc A univ (g K) \ S
  have many : l ≤ L.card := slots
  obtain ⟨Z,Zsub,Zcard⟩ := exists_subset_card_eq many
  let bZ : Fin l ≃ Z := (Fintype.equivFinOfCardEq ((Fintype.card_coe Z).trans Zcard)).symm
  let z (v) := (bZ v).val
  have zi : Function.Injective z := fun _ _ a' => bZ.injective (Subtype.ext a')
  have useZ (v) := mem_sdiff.mp (Zsub (bZ v).property)
  let F : Wide.Base c → V := Sum.elim p (fun _ => y)
  let G := Sum.elim z (g ∘ u)
  have fi : Function.Injective F :=
    Thirteen.joinInj (gi.comp hi) (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => off _)
  have memU (v) : g (u v) ∈ S := incl _ (by have := (hit v).1;omega)
  have ii : Function.Injective G :=
    Thirteen.joinInj zi (gi.comp ui) (fun i v eq => (useZ i).2 (by change z i ∈ S;rw [eq];exact memU v))
  have dis (x v) : F x ≠ G v := by
    rcases x with i|i <;> rcases v with z'|v
    · exact fun eq => (useZ z').2 (by change p i=z z' at eq;change z z' ∈ S;rw [← eq];exact mem i)
    · intro eq
      have h' : (h i).val=(u v).val := congrArg Fin.val (gi eq)
      have := (hit v).1
      simp only [h] at h';split_ifs at h' <;> omega
    · intro eq
      have b' : A (z z') (g K) := (mem_filter.mp (useZ z').1).2
      change y=z z' at eq
      rw [← eq] at b';exact ori _ _ e b'
    exact (off _).symm
  refine ⟨Sum.elim F G,Thirteen.joinInj fi ii dis,?_⟩
  rintro ((i|i)|(i|i)) ((k|k)|(k|k)) edge <;> simp only [target,Wide.Link] at edge
  · exact sub _ _ (pe _ _ edge)
  · subst i
    change D.Adj (g (h r)) y
    rw [hr];exact sub _ _ e
  · subst k
    change D.Adj (z i) (g (h r))
    rw [hr];exact sub _ _ (mem_filter.mp (useZ i).1).2
  exact sub _ _ (hit i).2
#print axioms turn
end BurrP1.Twin.Spine.Relay
