import LocalMerge
import Degree

/- Erdős 628 P37. Rafael Jerônimo (@rafajero) with Codex.
   Uses the colouring interface of @rautej1 (R3 of @yuka30240).
   Trace minimisation adapts Palette.uniformize (P29). -/
namespace E628.TraceFour
open Finset E628.Block E628.Partners
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W X S Y K : Finset V} {v : V} {f : V → Fin 5} {p q : Fin 5}

theorem witness
    (initial : ∀ Y, S ⊆ Y → Y ⊆ X → rk G Y ≤ 5 →
      ∃ f : V → Fin 5, TihanySeparator.Proper G Y f ∧ (S.image f).card ≤ 4)
    (no : ¬ Merge.Ready G X S 5) :
    ∃ Y, S ⊆ Y ∧ Y ⊆ X ∧ ∃ f : V → Fin 5, TihanySeparator.Proper G Y f ∧
      1 < (S.image f).card ∧ (S.image f).card ≤ 4 ∧
      ∀ g : V → Fin 5, TihanySeparator.Proper G Y g → (S.image f).card ≤ (S.image g).card := by
  classical
  unfold Merge.Ready at no
  push Not at no
  obtain ⟨Y,sy,yx,low,fail⟩ := no
  obtain ⟨f,hf,hc⟩ := initial Y sy yx low
  let F := (univ : Finset (V → Fin 5)).filter (TihanySeparator.Proper G Y)
  have used : f ∈ F := mem_filter.mpr ⟨mem_univ _,hf⟩
  obtain ⟨g,hg,mn⟩ := exists_min_image F (fun g => (S.image g).card) ⟨f,used⟩
  have pg := (mem_filter.mp hg).2
  refine ⟨Y,sy,yx,g,pg,?_,(mn f used).trans hc,fun z pz => mn z (mem_filter.mpr ⟨mem_univ _,pz⟩)⟩
  by_contra! bad
  obtain ⟨x,hx,_⟩ := fail g pg 0
  obtain ⟨y,hy,ne⟩ := fail g pg (g x)
  exact ne (card_le_one.mp bad _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hx))

/-- A minimal trace has a non-bipartite extension at every pair of used labels. -/
theorem pairHigh (eq : S = nb G W v) (sy : S ⊆ Y)
    (hf : TihanySeparator.Proper G Y f)
    (mn : ∀ g : V → Fin 5, TihanySeparator.Proper G Y g → (S.image f).card ≤ (S.image g).card)
    (ps : p ∈ S.image f) (qs : q ∈ S.image f) (ne : p ≠ q) :
    3 ≤ rk G (insert v (Y.filter fun x => f x = p ∨ f x = q)) := by
  let K := Y.filter fun x => f x = p ∨ f x = q
  by_contra! bad
  obtain ⟨h,ph,_,_⟩ := TihanySeparator.paint G (by decide : 0 < 2) univ (S:=insert v K)
    (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ bad)
  let a : V → Fin 2 := fun x => if h x = h v then 1 else 0
  have pa : TihanySeparator.Proper G K a := by
    intro x hx y hy e
    have d := ph x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) e
    unfold a
    split_ifs <;> omega
  have zero : ∀ x ∈ S ∩ K, a x = 0 := by
    intro x hx
    obtain ⟨xs,xk⟩ := mem_inter.mp hx
    rw [eq] at xs
    exact if_neg (ph _ (mem_insert_of_mem xk) v (mem_insert_self _ _) ((nbMem G).mp xs).2.symm)
  obtain ⟨g,hg,less⟩ := LocalMerge.merge G sy hf ps qs ne ⟨a,pa,zero⟩
  exact less.not_ge (mn _ hg)

theorem residue (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (vw : v ∈ W)
    (eq : S = nb G W v) (sy : S ⊆ Y) (yx : Y ⊆ W \ {v})
    (hf : TihanySeparator.Proper G Y f) (ne : p ≠ q)
    (high : 3 ≤ rk G (insert v (Y.filter fun x => f x = p ∨ f x = q))) :
    5 ≤ (Palette.rest S f p q).card := by
  let K := Y.filter fun x => f x = p ∨ f x = q
  have ky : K ⊆ Y := filter_subset _ _
  have sub : K.image f ⊆ {p,q} := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simp only [mem_insert,mem_singleton]
    exact (mem_filter.mp hx).2
  have low : rk G K ≤ 2 :=
    (TihanyCompression.lower G (TihanySeparator.restrict G hf ky)).trans
      ((card_le_card sub).trans_eq (card_pair ne))
  have rest : rk G ((W \ {v}) \ K) ≤ 5 := by
    have e : (W \ {v}) \ K = W \ insert v K := by
      ext x
      simp only [mem_sdiff,mem_singleton,mem_insert]
      tauto
    rw [e]
    exact Nat.le_of_lt_succ (lowOutside G ns (insert_subset vw (ky.trans (yx.trans sdiff_subset))) high)
  have full := Point.pointFull G (b:=v) rank
  rw [← eq] at full
  apply (Wide.residue G (by decide : 0 < 7) (by decide : 2 ≤ 7) full low rest).trans
  apply card_le_card
  intro x hx
  obtain ⟨xs,xk⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨xs,fun a => xk (mem_filter.mpr ⟨sy xs,Or.inl a⟩)⟩,
    fun b => xk (mem_filter.mpr ⟨sy xs,Or.inr b⟩)⟩

omit [Fintype V] [DecidableEq V] in
theorem four (small : S.card ≤ 14) (many : 1 < (S.image f).card)
    (up : (S.image f).card ≤ 4)
    (all : ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q → 5 ≤ (Palette.rest S f p q).card) :
    (S.image f).card = 4 := by
  obtain ⟨p,ps,q,qs,ne,used,limit⟩ := Palette.two many
  have big := all p ps q qs ne
  have b := card_le_mul_card_image (f:=f) (Palette.rest S f p q) 4
    (fun i _ => by have z := limit i; omega)
  omega

theorem blocked (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (vw : v ∈ W) (eq : S = nb G W v) (small : S.card ≤ 14)
    (initial : ∀ Y, S ⊆ Y → Y ⊆ W \ {v} → rk G Y ≤ 5 →
      ∃ f : V → Fin 5, TihanySeparator.Proper G Y f ∧ (S.image f).card ≤ 4)
    (no : ¬ Merge.Ready G (W \ {v}) S 5) :
    ∃ Y, S ⊆ Y ∧ Y ⊆ W \ {v} ∧ ∃ f : V → Fin 5, TihanySeparator.Proper G Y f ∧
      (S.image f).card = 4 ∧ (∀ g : V → Fin 5, TihanySeparator.Proper G Y g →
        4 ≤ (S.image g).card) ∧ ∀ p ∈ S.image f, ∀ q ∈ S.image f, p ≠ q →
        3 ≤ rk G (insert v (Y.filter fun x => f x = p ∨ f x = q)) ∧
        5 ≤ (Palette.rest S f p q).card := by
  obtain ⟨Y,sy,yx,f,hf,many,up,mn⟩ := witness G initial no
  have hp := fun p ps q qs ne => pairHigh G eq sy hf mn (p:=p) (q:=q) ps qs ne
  have hr := fun p ps q qs ne => residue G rank ns vw eq sy yx hf ne (hp p ps q qs ne)
  have size := four small many up hr
  exact ⟨Y,sy,yx,f,hf,size,fun g hg => size.ge.trans (mn g hg),
    fun p ps q qs ne => ⟨hp p ps q qs ne,hr p ps q qs ne⟩⟩

#print axioms witness
#print axioms pairHigh
#print axioms residue
#print axioms four
#print axioms blocked
end E628.TraceFour
