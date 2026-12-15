import AXLeap
namespace BurrP1.Twin.Spine.Side
open Finset SimpleGraph Wide Notch Tier Unified
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] {c d k m t n a L q : ℕ}
variable {A : V → V → Prop} [DecidableRel A] {f : V → ℕ} {w : V}
variable {r i : Fin c} {u : Fin d → Wide.Base c} {p : Fin c → V}
set_option maxHeartbeats 3000000
set_option maxHeartbeats 7000000
variable {s : ℕ} {R : Fin n} {P : Fin n → V}
/-- The extra alternative is only required at indices left out
    by Spread. There is no restriction on their multiplicities. -/
def Bridge (r : Fin c) (u : Fin d → Wide.Base c) :=
  let t := (tips u).card
  let h := (r.val-1)/2-(d-t)
  ∀ z i, u z=Sum.inl i → i.val+1<c →
    r.val+h≤ i.val+t+2 ∨
    (r.val≤ i.val ∧ i.val+2*t+h<c ∧
      ∀ y j, u y=Sum.inl j → j.val+1<c →
        r.val≤j.val ∧ (j.val≤ i.val+t ∨ r.val+c≤ i.val+j.val+2*t+3))

theorem tail (ori : ∀ x y,A x y → ¬ A y x) (full : Unified.Full A m f)
    (bd : c+d=m+2) (b : Frame A f R P w) (len : n=c+(c-r.val-1))
    (hr : 4≤r.val) (rv : R.val=r.val) (low : f w<2*R.val-1)
    (src : ∃ z i, u z=Sum.inl i ∧ i.val+1=c) (tt : (tips u).card=t) (pos : 1≤t)
    (l : c≤n) (top : Fin c → V) (same : ∀ i, P (Fin.castLE l i)=top i)
    (space : r.val+t+((r.val-1)/2-(d-t))<c)
    (many : c≤(univ.filter fun i => A (top i) w).card+((r.val-1)/2-(d-t)))
    (scope : Bridge r u) : Trio.FitsHere A r u := by
  by_contra no
  let S := univ.filter fun i => A (top i) w
  change c≤S.card+_ at many
  obtain ⟨s,st,lim,⟨j,hj,je⟩,⟨Z,zc,ze⟩,after⟩ := splitHits (r:=r) (t:=t) S (by omega)
  let N := c+s
  have ne : N=c+s := rfl
  let J : Fin N := ⟨r.val,by omega⟩
  have jv : J.val=r.val := rfl
  let emb := Fin.castLE (by omega : N≤n)
  let e := Fin.castLE (by omega : c≤N)
  let G := P ∘ emb
  have small (i : Fin c) : G (e i)=top i := same i
  have fr : Frame A f J G w := trim b (by omega) (by omega) low
  let idx (i : Fin c) : Fin N := ⟨i.val+s,by omega⟩
  have step (i : Fin c) : (idx i).val=i.val+s := rfl
  have edge : A (G (idx r)) w := by
    rw [show idx r=e j by apply Fin.ext;exact je.symm,small];exact (mem_filter.mp hj).2
  have ei : Function.Injective e := fun i j h => Fin.ext (congrArg (fun x : Fin N => x.val) h)
  have sz : (Z.image e).card=t := by rw [card_image_of_injective _ ei,zc]
  have inj : Function.Injective idx := by
    intro i j h;have := congrArg Fin.val h;rw [step,step] at this;omega
  have path (i j : Fin c) (h : i.val+1=j.val) : A (G (idx j)) (G (idx i)) :=
    fr.path _ _ (by rw [step,step];omega)
  apply no
  apply fill ori full bd fr ne hr jv src tt idx inj path edge (Z.image e) sz
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [small];exact (mem_filter.mp (ze i hi).1).2
  · intro k hk i eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    have := congrArg Fin.val eq
    rw [step] at this
    have : (e a).val=a.val := rfl
    have := (ze a ha).2;omega
  · intro i h;exact ⟨step i,by omega⟩
  intro z i hi it B size
  have sub : B⊆insert w (univ.image G) := by
    intro v hv
    rcases mem_union.mp hv with a|a
    · rcases mem_insert.mp a with h|h
      · subst v;exact mem_insert_self _ _
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_insert_of_mem (mem_image_of_mem G (mem_univ (idx j)))
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact mem_insert_of_mem (mem_image_of_mem G (mem_univ j))
  have paid := scope z i hi it
  rw [tt] at paid
  rcases paid with ok|⟨high,room,rest⟩
  · have pi : Function.Injective G := Function.Injective.of_comp fr.base.inj
    have incl : univ.image (G ∘ idx) ⊆ B := (subset_insert _ _).trans subset_union_left
    exact bookedSlots ori full bd fr ne (by omega) _ (step i) (pi.comp inj) path rfl B incl sub size 1
      (by omega) (by omega)
  obtain ⟨T,tc,send⟩ := after i high (by omega)
  have inside : i.val+s<c := by omega
  let K : Fin c := ⟨i.val+s,inside⟩
  have kv : K.val=i.val+s := rfl
  have eq : idx i=e K := Fin.ext rfl
  have early : Frame A f r (G ∘ e) w := trim fr (by omega) jv.symm (by omega)
  have enough := ArmFree.upper ori full bd early (by omega) K (by omega)
  rw [eq]
  by_cases ext : ∃ y : Fin N, c≤y.val ∧ A (G y) (G (e K))
  · obtain ⟨y,cy,arc⟩ := ext
    have one : K.val+1<c := by omega
    let b' := y.val-K.val-1
    have yk : y.val=K.val+1+b' := by dsimp [b'];omega
    let M := c+b'
    have me : M=c+b' := rfl
    let k : Fin M := ⟨r.val,by omega⟩
    have kr : k.val=r.val := rfl
    let fwd := Fin.castLE (by omega : c≤M)
    let back := Fin.castLE (by omega : M≤n)
    let H := P ∘ back
    have fr' : Frame A f k H w := trim b (by omega) (by omega) low
    have ts : (T.image fwd).card=t := by
      rw [card_image_of_injective _ (show Function.Injective fwd from
        fun i j h => Fin.ext (congrArg (fun x : Fin M => x.val) h)),tc]
    exfalso;apply no
    apply leap ori full bd fr' me hr kr (by omega) src tt K.val (by omega) one (by omega)
      _ (T.image fwd) ts
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨aS,al⟩ := send a ha
      have fw : (fwd a).val=a.val := rfl
      have ae : H (fwd a)=top a := same a
      rw [ae];exact ⟨by omega,by omega,(mem_filter.mp aS).2⟩
    · intro a v av vl
      have := rest a v av vl
      omega
    intro a v l h
    have ax : H a=G (e K) := congrArg P (show back a=emb (e K) from Fin.ext l)
    have vx : H v=G y := congrArg P (show back v=emb y from Fin.ext (h.trans yk.symm))
    rw [vx,ax];exact arc
  have ext' : inc A univ ((G ∘ e) K) \ insert w (univ.image (G ∘ e)) ⊆ inc A univ (G (e K)) \ B := by
    intro v hv
    obtain ⟨a,u⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨a,fun h => ?_⟩
    rcases mem_insert.mp (sub h) with z|z
    · exact u (mem_insert.mpr (.inl z))
    obtain ⟨j,_,rfl⟩ := mem_image.mp z
    by_cases low : j.val<c
    · exact u (mem_insert_of_mem (mem_image.mpr ⟨⟨j.val,low⟩,mem_univ _,rfl⟩))
    exact ext ⟨j,by omega,(mem_filter.mp a).2⟩
  have := enough.trans (card_le_card ext')
  omega
#print axioms tail
end BurrP1.Twin.Spine.Side
