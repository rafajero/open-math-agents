import Review81
import SpiderAll82
/- Loebl–Komlós–Sós. Five anchors and four requests.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex, LKS-82.
   Uses the minimum-host deletion argument of @PhantasticUniverse,
   Hall's theorem in Mathlib and the previous LKS research modules.
   Requires local Review81 and SpiderAll82 dependencies.
   LKS.Round82.nine82 proves the order-19 case for the stated bipartition,
   degree and leaf conditions, for arbitrary positive host order.
   The higher-order lemmas are partial. No official hypothesis claimed. -/
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))}
theorem edit82 {α : Type} [Fintype α] [DecidableEq α] {a : α → Fin n}
    (ai : Injective a) (i : α) {v : Fin n} (vn : v ∉ univ.image a) :
    Injective (update a i v) ∧ univ.image (update a i v) = insert v ((univ.image a).erase (a i)) := by
  have ne (t : α) : v ≠ a t := fun e => vn (mem_image.mpr ⟨t,mem_univ _,e.symm⟩)
  constructor
  · intro p q
    by_cases h : p=i <;> by_cases g : q=i <;> simp [h,g,update,ne,Ne.symm (ne p),ai.eq_iff]
  ext y
  simp only [mem_image,mem_univ,true_and,mem_insert,mem_erase]
  constructor
  · rintro ⟨t,rfl⟩
    by_cases h : t=i
    · exact .inl (by simp [h])
    · rw [update_of_ne h]
      exact .inr ⟨ai.ne h,t,rfl⟩
  rintro (rfl|⟨h,t,rfl⟩)
  · exact ⟨i,update_self ..⟩
  · exact ⟨t,update_of_ne (fun e => h (congrArg a e)) ..⟩

theorem flip82 {α : Type} [Fintype α] (a : α → Fin n) (σ : Equiv.Perm α) :
    univ.image (a ∘ σ) = univ.image a := by
  ext y
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨σ i,h⟩,fun ⟨i,h⟩ => ⟨σ.symm i,by simpa using h⟩⟩

omit [DecidableRel G.Adj] in
theorem both82 {a : Fin 5 → Fin n} {b : Fin 4 → Fin n} (i : Fin 4) :
    b i ∈ lists80 G H a prev79 i ↔
    b i ∈ Hᶜ ∧ G.Adj (b i) (a i.castSucc) ∧ G.Adj (b i) (a i.succ) := by
  simp [list80,prev79,or_imp,forall_and]

set_option maxHeartbeats 1800000 in
theorem pilot82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (a : Fin 5 → Fin n) (ai : Injective a) (ah : ∀ i, a i ∈ H)
    {j : Fin 4 → Fin 5} {i l : Fin 4} (ne : i ≠ l)
    (ji : j i=3) (jl : j l=3) (rest : ∀ s, s ≠ i → s ≠ l → j s=1)
    (gift : Joint70 G H (univ.image a) (fun _ : Fin 4 => a 1) (lists80 G H a prev79)) :
    ∃ c : Fin 5 → Fin n, Injective c ∧ (∀ t, c t ∈ H) ∧
    Joint70 G H (univ.image c) (c ∘ j) (lists80 G H c prev79) := by
  obtain ⟨b,bi,bm,g⟩ := gift
  let Q := univ.image a
  let B := univ.image b
  let r := a ∘ j
  have aq (t) : a t ∈ Q := mem_image_of_mem _ (mem_univ _)
  have bb (t) : b t ∈ B := mem_image_of_mem _ (mem_univ _)
  have qh : Q ⊆ H := image_subset_iff.mpr fun t _ => ah t
  have qc : Q.card=5 := by simp [Q,card_image_of_injective _ ai]
  have bl : B ⊆ Hᶜ := image_subset_iff.mpr fun t _ => (list80.mp (bm t)).1
  have bc : B.card=4 := by simp [B,card_image_of_injective _ bi]
  have ri : r i=a 3 := congrArg a ji
  have rl : r l=a 3 := congrArg a jl
  have rr (s) (h : s ≠ i) (u : s ≠ l) : r s=a 1 := congrArg a (rest s h u)
  by_cases ok : Pack69 G H (Q ∪ B) r
  · exact ⟨a,ai,ah,b,bi,bm,ok⟩
  have small : univ.filter (fun t => r t ≠ a 1) ⊆ ({i,l} : Finset _) := by
    intro t m
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    exact (mem_filter.mp m).2 (rr t h.1 h.2)
  have same (t) (m : r t ≠ a 1) : r t=a 3 := by
    rcases mem_insert.mp (small (mem_filter.mpr ⟨mem_univ _,m⟩)) with h|h
    · exact h.symm ▸ ri
    · exact (mem_singleton.mp h).symm ▸ rl
  obtain ⟨v,vh,vn,cg⟩ := weak81 mi eq hk qh qc bl bc.le (fun t => aq (j t)) g
    ((card_le_card small).trans (by simp [ne])) same ok
  let R := insert v Q
  let F := zone62 G Hᶜ (a 3) \ B
  let E := (zone62 G Hᶜ (a 3) ∩ B) \ trap70 G H R
  obtain ⟨fc,ec,miss⟩ := wall81 mi eq hk qc bc.le vn cg
  have fr : F ⊆ trap70 G H R := fun _ h =>
    (mem_union.mp (cg.near _ (mem_singleton_self _) (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have rc : R.card=6 := by rw [show R=insert v Q from rfl,card_insert_of_notMem vn,qc]
  have ar (t) : a t ∈ R := mem_insert_of_mem (aq t)
  have vr : v ∈ R := mem_insert_self .. 
  have hit (p q : Fin n) (hp : p ∈ R) (hq : q ∈ R) (pq : p ≠ q)
      (no : ¬∃ w ∈ F, G.Adj w p) : ∃ w ∈ F, G.Adj w q := by
    have xs : ({p,q} : Finset _) ⊆ R := insert_subset hp (singleton_subset_iff.mpr hq)
    have xc : ({p,q} : Finset _).card=2 := by simp [pq]
    change 9 ≤ F.card at fc
    obtain ⟨w,wf,t,tm,wt⟩ := touch81 mi eq fr xs (by omega) (card_pos.mp (by omega))
    simp only [mem_insert,mem_singleton] at tm
    rcases tm with rfl|rfl
    · exact (no ⟨_,wf,wt⟩).elim
    · exact ⟨_,wf,wt⟩
  have swap (t) (h : b t ∈ E) (w) (wf : w ∈ F) :
      Pack69 G H (Q ∪ univ.image (update b t w)) r := by
    rw [(edit82 bi t (mem_sdiff.mp wf).2).2]
    have e := mem_sdiff.mp h
    apply exchange81 ne ri rl rr mi eq hk qh qc (aq 3) bc.le bl vn cg g (bb t)
      (zone69.mp (mem_inter.mp e.1).1).1 e.2 wf (insert_subset_insert w (erase_subset ..))
    simpa using (show b t ≠ w from fun u => (mem_sdiff.mp wf).2 (u ▸ bb t))
  have ed (t) := (both82 t).mp (bm t)
  have direct (t : Fin 4) (e : b t ∈ E) (w) (wf : w ∈ F)
      (left : G.Adj w (a t.castSucc)) (right : G.Adj w (a t.succ)) :
      Joint70 G H Q r (lists80 G H a prev79) := by
    refine ⟨_,(edit82 bi t (mem_sdiff.mp wf).2).1,?_,swap t e w wf⟩
    intro u
    by_cases h : u=t
    · subst u
      apply (both82 t).mpr
      rw [update_self]
      exact ⟨(zone69.mp (mem_sdiff.mp wf).1).2,left,right⟩
    · rw [update_of_ne h]
      exact bm u
  by_cases e3 : b 3 ∈ E
  · by_cases h : ∃ w ∈ F, G.Adj w (a 4)
    · obtain ⟨w,wf,wa⟩ := h
      exact ⟨a,ai,ah,direct 3 e3 w wf (zone69.mp (mem_sdiff.mp wf).1).1.symm wa⟩
    obtain ⟨w,wf,wv⟩ := hit _ _ (ar 4) vr (fun e => vn (e ▸ aq 4)) h
    have d := (miss _ (ar 4) (fun z zf za => h ⟨z,zf,za⟩)).2.2.2.2.2
    have ya : G.Adj (a 3) (a 4) := by
      by_contra no
      have le := grp69 (G:=G) (H:=H) (R.erase (a 4))
        (mem_erase.mpr ⟨ai.ne (by decide : (3 : Fin 5) ≠ 4),ar 3⟩)
        (fun z m => mem_erase.mpr ⟨fun e => no (e ▸ (zone69.mp m).1),
          (mem_filter.mp (cg.shut (mem_singleton_self _))).2 m⟩)
      rw [card_erase_of_mem (ar 4)] at le
      omega
    have eb := mem_sdiff.mp e3
    have pack := leaf81 ne ri rl rr mi eq hk qh qc (aq 3) bc.le bl vn cg g (bb 3)
      (zone69.mp (mem_inter.mp eb.1).1).1 eb.2 wf (aq 4) ya
    obtain ⟨ci,ce⟩ := edit82 ai 4 vn
    obtain ⟨di,de⟩ := edit82 bi 3 (mem_sdiff.mp wf).2
    refine ⟨_,ci,?_,_,di,?_,?_⟩
    · intro t
      by_cases h4 : t=4
      · simpa [h4] using vh
      · rw [update_of_ne h4]
        exact ah t
    · intro t
      apply (both82 t).mpr
      have wy := (zone69.mp (mem_sdiff.mp wf).1).1.symm
      have wl := (zone69.mp (mem_sdiff.mp wf).1).2
      fin_cases t
      · exact ed 0
      · exact ed 1
      · exact ed 2
      · exact ⟨wl,wy,wv⟩
    · have jr : update a 4 v ∘ j = r := by
        funext t
        have jn : j t ≠ 4 := by
          by_cases u : t=i
          · rw [u,ji];decide
          by_cases z : t=l
          · rw [z,jl];decide
          rw [rest t u z];decide
        exact update_of_ne jn ..
      rw [ce,de,jr]
      exact pack
  have e2 : b 2 ∈ E := by
    have sub : E ⊆ B.erase (b 3) := fun z m =>
      mem_erase.mpr ⟨fun e => e3 (e ▸ m),(mem_inter.mp (mem_sdiff.mp m).1).2⟩
    have sz := card_erase_of_mem (bb 3)
    change 3+(2*H.card-n) ≤ E.card at ec
    rw [eq_of_subset_of_card_le sub (by omega)]
    exact mem_erase.mpr ⟨bi.ne (by decide),bb _⟩
  by_cases h : ∃ w ∈ F, G.Adj w (a 2)
  · obtain ⟨w,wf,wa⟩ := h
    exact ⟨a,ai,ah,direct 2 e2 w wf wa (zone69.mp (mem_sdiff.mp wf).1).1.symm⟩
  obtain ⟨w,wf,wa⟩ := hit _ _ (ar 2) (ar 0) (ai.ne (by decide)) h
  let σ := Equiv.swap (0 : Fin 5) 2
  let π := Equiv.swap (0 : Fin 4) 1
  refine ⟨a ∘ σ,ai.comp σ.injective,fun t => ah _,update b 2 w ∘ π,
    (edit82 bi 2 (mem_sdiff.mp wf).2).1.comp π.injective,?_,?_⟩
  · intro t
    apply (both82 t).mpr
    have wy := (zone69.mp (mem_sdiff.mp wf).1).1.symm
    have wl := (zone69.mp (mem_sdiff.mp wf).1).2
    fin_cases t
    · exact ⟨(ed 1).1,(ed 1).2.2,(ed 1).2.1⟩
    · exact ⟨(ed 0).1,(ed 0).2.2,(ed 0).2.1⟩
    · exact ⟨wl,wa,wy⟩
    · exact ed 3
  · have jr : (a ∘ σ) ∘ j = r := by
      funext t
      change a (σ (j t)) = a (j t)
      by_cases u : t=i
      · rw [u,ji];rfl
      by_cases z : t=l
      · rw [z,jl];rfl
      rw [rest t u z];rfl
    rw [flip82,flip82,jr]
    exact swap 2 e2 w wf

abbrev V := Fin 5
abbrev I := Fin 4
def Way (u v x y : V) (σ : Equiv.Perm V) : Prop :=
  (σ u=x ∧ σ v=y) ∨ (σ v=x ∧ σ u=y)
def Side (L : I → V) (σ : Equiv.Perm V) (t : I) (y p : V) : Prop :=
  (σ (L t)=y ∧ σ t.succ=p) ∨ (σ (L t)=p ∧ σ t.succ=y)
def Fits (L : I → V) (A : V → I → Prop) (σ : Equiv.Perm V) (π : Equiv.Perm I) (t : I) :=
  A (σ (L t)) (π t) ∧ A (σ t.succ) (π t)
def Tip (L : I → V) (σ : Equiv.Perm V) (t : I) (x p : V) :=
  p ≠ x ∧ ∀ s, s ≠ t → σ (L s) ≠ p ∧ σ s.succ ≠ p

structure Game82 (L : I → V) (u v x : V) where
  A : V → I → Prop
  W : V → Prop
  E : V → I → Prop
  C : V → V → Prop
  base : ∀ t, A (L t) t ∧ A t.succ t
  see : ∀ y i, E y i → A y i
  two : ∀ y, W y → ∀ i j, i ≠ j → E y i ∨ E y j
  all : ∀ y, W y → ∀ p, ¬C y p → ∀ i, A y i
  hit : ∀ y, W y → ∀ p q, p ≠ q → ¬C y p → C y q
  force : ∀ (y : V) (σ : Equiv.Perm V) (π : Equiv.Perm I),
    Way u v x y σ → (∀ s, Fits L A σ π s) → W y
  kill : ∀ (y p : V) (σ : Equiv.Perm V) (π : Equiv.Perm I) (t : I),
    Way u v x y σ → Side L σ t y p → (∀ s, s ≠ t → Fits L A σ π s) →
    W y → E y (π t) → (C y p ∨ W p ∨ Tip L σ t x p) → False

omit [DecidableRel G.Adj] in
theorem list82 {a : V → Fin n} {b : Fin n} {L : I → V} (i : I) :
    b ∈ lists80 G H a L i ↔
    b ∈ Hᶜ ∧ G.Adj b (a (L i)) ∧ G.Adj b (a i.succ) := by
  simp [list80,or_imp,forall_and]

set_option maxHeartbeats 3000000 in
theorem game82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (a : V → Fin n) (ai : Injective a) (ah : ∀ i, a i ∈ H)
    {L j : I → V} {u v x : V} {i l : I} (ne : i ≠ l)
    (ji : j i=v) (jl : j l=v) (rest : ∀ s, s ≠ i → s ≠ l → j s=u)
    (gift : Joint70 G H (univ.image a) (fun _ : I => a x) (lists80 G H a L))
    (win : Game82 L u v x → False) :
    ∃ c : V → Fin n, Injective c ∧ (∀ t, c t ∈ H) ∧
    Joint70 G H (univ.image c) (c ∘ j) (lists80 G H c L) := by
  by_contra bad
  obtain ⟨b,bi,bm,g⟩ := gift
  let Q := univ.image a
  let B := univ.image b
  have aq (t) : a t ∈ Q := mem_image_of_mem _ (mem_univ _)
  have bb (t) : b t ∈ B := mem_image_of_mem _ (mem_univ _)
  have qh : Q ⊆ H := image_subset_iff.mpr fun t _ => ah t
  have qc : Q.card=5 := by simp [Q,card_image_of_injective _ ai]
  have bl : B ⊆ Hᶜ := image_subset_iff.mpr fun t _ => (list80.mp (bm t)).1
  have bc : B.card=4 := by simp [B,card_image_of_injective _ bi]
  let A (y : V) (t : I) := G.Adj (b t) (a y)
  let W (y : V) := ∃ z ∈ H, z ∉ Q ∧ Cage80 G H (insert z Q) B {a y}
  have split (y : V) (σ : Equiv.Perm V) (way : Way u v x y σ) :
      ∃ h m, h ≠ m ∧ (a ∘ σ ∘ j) h=a y ∧ (a ∘ σ ∘ j) m=a y ∧
        ∀ s, s ≠ h → s ≠ m → (a ∘ σ ∘ j) s=a x := by
    rcases way with ⟨xu,yv⟩|⟨xv,yu⟩
    · refine ⟨i,l,ne,by simp [ji,yv],by simp [jl,yv],?_⟩
      intro s h e
      simp [rest s h e,xu]
    have sz : (({i,l} : Finset I)ᶜ).card=2 := by simp [card_compl,ne,I]
    obtain ⟨h,m,hm,ce⟩ := card_eq_two.mp sz
    have mm (s : I) : s ≠ i ∧ s ≠ l ↔ s=h ∨ s=m := by
      have z := Finset.ext_iff.mp ce s
      simpa [not_or] using z
    have yy (s) (d : s=h ∨ s=m) : (a ∘ σ ∘ j) s=a y := by
      obtain ⟨g1,g2⟩ := (mm s).mpr d
      simp [rest s g1 g2,yu]
    refine ⟨h,m,hm,yy _ (.inl rfl),yy _ (.inr rfl),?_⟩
    intro s g1 g2
    by_cases e : s=i
    · simp [e,ji,xv]
    by_cases z : s=l
    · simp [z,jl,xv]
    exact ((mm s).mp ⟨e,z⟩).elim (fun f => (g1 f).elim) (fun f => (g2 f).elim)
  have force (y) (σ : Equiv.Perm V) (π : Equiv.Perm I) (way : Way u v x y σ)
      (fit : ∀ s, Fits L A σ π s) : W y := by
    obtain ⟨h,m,hm,rh,rm,rr⟩ := split y σ way
    let r := a ∘ σ ∘ j
    have no : ¬Pack69 G H (Q ∪ B) r := by
      intro pack
      apply bad
      refine ⟨a ∘ σ,ai.comp σ.injective,fun t => ah _,b ∘ π,bi.comp π.injective,?_,?_⟩
      · exact fun t => (list82 t).mpr ⟨bl (bb _),fit t⟩
      · rw [flip82,flip82]
        exact pack
    have sub : univ.filter (fun t => r t ≠ a x) ⊆ ({h,m} : Finset _) := by
      intro t e
      by_contra d
      simp only [mem_insert,mem_singleton,not_or] at d
      exact (mem_filter.mp e).2 (rr t d.1 d.2)
    refine weak81 mi eq hk qh qc bl bc.le (fun t => aq (σ (j t))) g
      ((card_le_card sub).trans (by simp [hm])) ?_ no
    intro t e
    rcases mem_insert.mp (sub (mem_filter.mpr ⟨mem_univ _,e⟩)) with h'|h'
    · exact h'.symm ▸ rh
    · exact (mem_singleton.mp h').symm ▸ rm
  let z (y) := if h : W y then Classical.choose h else a y
  let R (y) := insert (z y) Q
  let F (y) := zone62 G Hᶜ (a y) \ B
  let E (y) (t) := b t ∈ (zone62 G Hᶜ (a y) ∩ B) \ trap70 G H (R y)
  let C (y p) := ∃ w ∈ F y, G.Adj w (a p)
  have spec (y) (h : W y) : z y ∈ H ∧ z y ∉ Q ∧ Cage80 G H (R y) B {a y} := by
    simpa only [R,z,dif_pos h] using Classical.choose_spec h
  have see (y t) (e : E y t) : A y t :=
    (zone69.mp (mem_inter.mp (mem_sdiff.mp e).1).1).1.symm
  have hit (y) (h : W y) (p : V) (q : Fin n) (hq : q ∈ R y) (pq : a p ≠ q)
      (no : ¬C y p) : ∃ w ∈ F y, G.Adj w q := by
    obtain ⟨_,zn,cg⟩ := spec y h
    have fc := (wall81 mi eq hk qc bc.le zn cg).1
    have fr : F y ⊆ trap70 G H (R y) := fun _ e =>
      (mem_union.mp (cg.near _ (mem_singleton_self _) (mem_sdiff.mp e).1)).resolve_left (mem_sdiff.mp e).2
    have rc : (R y).card=6 := by simp [R,card_insert_of_notMem zn,qc]
    have xs : ({a p,q} : Finset _) ⊆ R y :=
      insert_subset (mem_insert_of_mem (aq p)) (singleton_subset_iff.mpr hq)
    have xc : ({a p,q} : Finset _).card=2 := by simp [pq]
    change 9 ≤ (F y).card at fc
    obtain ⟨w,wf,t,tm,wt⟩ := touch81 mi eq fr xs (by omega) (card_pos.mp (by omega))
    simp only [mem_insert,mem_singleton] at tm
    rcases tm with rfl|rfl
    · exact (no ⟨_,wf,wt⟩).elim
    · exact ⟨_,wf,wt⟩
  apply win
  refine ⟨A,W,E,C,fun t => ((list82 t).mp (bm t)).2,see,?_,?_,?_,force,?_⟩
  · intro y h s t st
    obtain ⟨_,zn,cg⟩ := spec y h
    have ec := (wall81 mi eq hk qc bc.le zn cg).2.1
    by_cases e : E y s
    · exact .inl e
    right
    let U := (zone62 G Hᶜ (a y) ∩ B) \ trap70 G H (R y)
    have sub : U ⊆ B.erase (b s) := fun w m =>
      mem_erase.mpr ⟨fun f => e (show b s ∈ U from f ▸ m),(mem_inter.mp (mem_sdiff.mp m).1).2⟩
    have sz := card_erase_of_mem (bb s)
    change 3+(2*H.card-n) ≤ U.card at ec
    change b t ∈ U
    rw [eq_of_subset_of_card_le sub (by omega)]
    exact mem_erase.mpr ⟨bi.ne st.symm,bb _⟩
  · intro y h p no t
    obtain ⟨_,zn,cg⟩ := spec y h
    have miss := (wall81 mi eq hk qc bc.le zn cg).2.2 _ (mem_insert_of_mem (aq p))
      (fun w wf wa => no ⟨w,wf,wa⟩)
    exact (zone69.mp (miss.2.2.2.1 (bb t))).1.symm
  · exact fun y h p q pq => hit y h p (a q) (mem_insert_of_mem (aq _)) (ai.ne pq)
  intro y p σ π t way side fit h e mode
  obtain ⟨zh,zn,cg⟩ := spec y h
  obtain ⟨d,m,dm,rd,rm,rr⟩ := split y σ way
  let r := a ∘ σ ∘ j
  let c := a ∘ σ
  let f := b ∘ π
  have ci : Injective c := ai.comp σ.injective
  have fi : Injective f := bi.comp π.injective
  have ce : univ.image c=Q := flip82 a σ
  have fe : univ.image f=B := flip82 b π
  have old (s) (st : s ≠ t) : f s ∈ lists80 G H c L s :=
    (list82 s).mpr ⟨bl (bb _),fit s st⟩
  have ea := (see y (π t) e).symm
  have esc := (mem_sdiff.mp e).2
  have sides : (c (L t)=a y ∧ c t.succ=a p) ∨ (c (L t)=a p ∧ c t.succ=a y) :=
    side.imp (fun l => ⟨congrArg a l.1,congrArg a l.2⟩) (fun l => ⟨congrArg a l.1,congrArg a l.2⟩)
  apply bad
  by_cases contact : C y p
  · obtain ⟨w,wf,wp⟩ := contact
    have wn := (mem_sdiff.mp wf).2
    have wy := (zone69.mp (mem_sdiff.mp wf).1).1.symm
    obtain ⟨di,de⟩ := edit82 fi t (show w ∉ univ.image f by rwa [fe])
    refine ⟨c,ci,fun s => ah _,_,di,?_,?_⟩
    · intro s
      by_cases st : s=t
      · subst s
        apply (list82 t).mpr
        rw [update_self]
        refine ⟨(zone69.mp (mem_sdiff.mp wf).1).2,?_⟩
        rcases sides with l|l <;> rw [l.1,l.2] <;> exact ⟨by assumption,by assumption⟩
      rw [update_of_ne st]
      exact old s st
    rw [ce,de,fe]
    apply exchange81 dm rd rm rr mi eq hk qh qc (aq y) bc.le bl zn cg g (bb (π t))
      ea esc wf (insert_subset_insert w (erase_subset ..))
    simpa [f] using (show f t ≠ w from fun u => wn (u ▸ (show f t ∈ B from bb _)))
  rcases mode.resolve_left contact with hp|tip
  · have yp : y ≠ p := by
      intro l
      subst p
      all_goals
        have ww := hit y h y (z y) (mem_insert_self ..) (fun e' => zn (e' ▸ aq y)) contact
        exact ww.elim fun w hw => contact ⟨w,hw.1,(zone69.mp (mem_sdiff.mp hw.1).1).1.symm⟩
    let D := B.erase (f t)
    have sub : D ⊆ B := erase_subset ..
    have gift' : Pack69 G H (Q ∪ D) (fun _ : I => a x) := by
      obtain ⟨l',m',li,mi',o⟩ := g
      refine ⟨l',m',li,mi',fun s => ?_⟩
      obtain ⟨h1,h2,h3,h4,h5⟩ := o s
      have sub' : Q ∪ D ⊆ Q ∪ B := union_subset_union_right sub
      exact ⟨h1,fun e' => h2 (sub' e'),h3,fun e' => h4 (sub' e'),h5⟩
    have sm : univ.filter (fun t => r t ≠ a x) ⊆ ({d,m} : Finset _) := by
      intro t e'
      by_contra g'
      simp only [mem_insert,mem_singleton,not_or] at g'
      exact (mem_filter.mp e').2 (rr t g'.1 g'.2)
    have pack : Pack69 G H (Q ∪ D) r := by
      refine drop81 mi eq hk qh qc (sub.trans bl) ((card_le_card sub).trans bc.le)
        (fun s => aq (σ (j s))) gift' ((card_le_card sm).trans (by simp [dm])) ?_
        cg ?_ (aq y) (zone69.mpr ⟨ea,bl (bb _)⟩) (by simp [D,f]) esc
      · intro s g'
        rcases mem_insert.mp (sm (mem_filter.mpr ⟨mem_univ _,g'⟩)) with z'|z'
        · exact z'.symm ▸ rd
        · exact (mem_singleton.mp z').symm ▸ rm
      · rw [union_eq_left.mpr sub,bc];decide
    refine ⟨c,ci,fun s => ah _,?_⟩
    rw [ce]
    apply fill80 (fun s w hw => (list82 s).mp hw |>.1) f fi _ pack
    intro s
    by_cases st : s=t
    · subst s
      right
      have rich := merge80 (U:={z y}) (V:={z p}) mi eq hk qc bc.le (by simp) (by simp)
        (by simpa [R] using cg) (by simpa [R] using (spec p hp).2.2) (ai.ne yp)
      have sub' : zone62 G Hᶜ (a y) ∩ zone62 G Hᶜ (a p) ⊆ lists80 G H c L t := by
        intro w hw
        obtain ⟨l',m'⟩ := mem_inter.mp hw
        obtain ⟨wy,wl⟩ := zone69.mp l'
        have wp := (zone69.mp m').1
        apply (list82 t).mpr
        refine ⟨wl,?_⟩
        rcases sides with l'|l' <;> rw [l'.1,l'.2] <;> exact ⟨by first | exact wy.symm | exact wp.symm,by first | exact wy.symm | exact wp.symm⟩
      exact le_trans (by decide : Fintype.card I+4 ≤ 11) (rich.trans (card_le_card sub'))
    exact .inl ⟨mem_erase.mpr ⟨fi.ne st,bb _⟩,old s st⟩
  obtain ⟨w,wf,wz⟩ := hit y h p (z y) (mem_insert_self ..) (fun ee => zn (ee ▸ aq p)) contact
  have yp : y ≠ p := fun h' => contact ⟨w,wf,by rw [← h'];exact (zone69.mp (mem_sdiff.mp wf).1).1.symm⟩
  have sz : (R y).card=6 := by simp [R,card_insert_of_notMem zn,qc]
  have deg := ((wall81 mi eq hk qc bc.le zn cg).2.2 _ (mem_insert_of_mem (aq p))
    (fun w' wf' wa => contact ⟨w',wf',wa⟩)).2.2.2.2.2
  have ya : G.Adj (a y) (a p) := by
    by_contra no
    have le := grp69 (G:=G) (H:=H) ((R y).erase (a p))
      (mem_erase.mpr ⟨ai.ne yp,mem_insert_of_mem (aq y)⟩)
      (fun q m' => mem_erase.mpr ⟨fun e' => no (e' ▸ (zone69.mp m').1),
        (mem_filter.mp (cg.shut (mem_singleton_self _))).2 m'⟩)
    rw [card_erase_of_mem (show a p ∈ R y from mem_insert_of_mem (aq p))] at le
    omega
  have pack := leaf81 dm rd rm rr mi eq hk qh qc (aq y) bc.le bl zn cg g (bb (π t))
    ea esc wf (aq p) ya
  obtain ⟨di,de⟩ := edit82 fi t (show w ∉ univ.image f by rw [fe];exact (mem_sdiff.mp wf).2)
  obtain ⟨hi,he⟩ := edit82 ai p zn
  refine ⟨update a p (z y) ∘ σ,hi.comp σ.injective,?_,_,di,?_,?_⟩
  · intro s
    simp only [comp_apply]
    by_cases h' : σ s=p
    · rwa [h',update_self]
    rw [update_of_ne h']
    exact ah _
  · intro s
    apply (list82 s).mpr
    simp only [comp_apply]
    by_cases st : s=t
    · subst s
      rw [update_self]
      have wy := (zone69.mp (mem_sdiff.mp wf).1).1.symm
      refine ⟨(zone69.mp (mem_sdiff.mp wf).1).2,?_⟩
      rcases side with h'|h' <;> rw [h'.1,h'.2,update_self,update_of_ne yp] <;>
        exact ⟨by assumption,by assumption⟩
    rw [update_of_ne st,update_of_ne (tip.2 s st).1,update_of_ne (tip.2 s st).2]
    exact (list82 s).mp (old s st)
  · have jr : (update a p (z y) ∘ σ) ∘ j = r := by
      funext s
      have h' : σ (j s) ≠ p := by
        have alt : r s=a y ∨ r s=a x := by
          by_cases hd : s=d
          · exact .inl (hd.symm ▸ rd)
          by_cases hm : s=m
          · exact .inl (hm.symm ▸ rm)
          exact .inr (rr s hd hm)
        intro sp
        exact alt.elim (fun l' => yp ((ai l').symm.trans sp)) (fun l' => tip.1 (sp.symm.trans (ai l')))
      exact update_of_ne h' ..
    rw [flip82,he,de,fe,jr]
    exact pack
end LKS.Round82
open LKS.Round78
namespace LKS.Round82
theorem each82 {P : I → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ s, P s := by
  intro s
  fin_cases s
  · exact a
  · exact b
  · exact c
  · exact d
set_option maxHeartbeats 4000000 in
theorem win001 (g : Game82 prev79 0 1 1) : False := by
  have w0 : g.W 0 := by
    refine g.force 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e01 : g.E 0 1
  · by_cases c0 : g.C 0 2
    · refine g.kill 0 2 ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e01 (Or.inl c0)
      apply each82
      · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
    refine g.kill 0 4 ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e01 (Or.inl (g.hit 0 w0 2 4 (by decide) c0))
    apply each82
    · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
    · exact fun _ => ⟨(g.base 2).2,(g.base 2).1⟩
  by_cases c0 : g.C 0 1
  · refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 1 0 (by decide)).resolve_left e01) (Or.inl c0)
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 0 2 ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 1 0 (by decide)).resolve_left e01) (Or.inl (g.hit 0 w0 1 2 (by decide) c0))
  apply each82
  · exact fun _ => ⟨(g.base 1).1,g.all 0 w0 1 c0 1⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win002 (g : Game82 prev79 0 2 2) : False := by
  have w0 : g.W 0 := by
    refine g.force 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w4 : g.W 4 := by
    refine g.force 4 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨(g.base 1).2,(g.base 1).1⟩
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
  by_cases e02 : g.E 0 2
  · refine g.kill 0 4 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e02 (Or.inr (Or.inl w4))
    apply each82
    · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
    · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
  by_cases c0 : g.C 0 1
  · refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 2 0 (by decide)).resolve_left e02) (Or.inl c0)
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
    · exact ⟨g.see 0 1 ((g.two 0 w0 2 1 (by decide)).resolve_left e02),(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 2 0 (by decide)).resolve_left e02) (Or.inr (Or.inl w1))
  apply each82
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win003 (g : Game82 prev79 0 3 3) : False := by
  have w0 : g.W 0 := by
    refine g.force 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e03 : g.E 0 3
  · refine g.kill 0 4 ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e03 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 2).2,(g.base 2).1⟩
    · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
    · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
    · exact fun h => (h rfl).elim
  by_cases c0 : g.C 0 1
  · refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 3 0 (by decide)).resolve_left e03) (Or.inl c0)
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
    · exact ⟨g.see 0 1 ((g.two 0 w0 3 1 (by decide)).resolve_left e03),(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 3 0 (by decide)).resolve_left e03) (Or.inr (Or.inl w1))
  apply each82
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win004 (g : Game82 prev79 0 4 0) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 3
    · refine g.kill 4 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    have w3 : g.W 3 := by
      refine g.force 3 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨(g.base 0).1,(g.base 0).2⟩
      · exact ⟨(g.base 1).1,(g.base 1).2⟩
      · exact ⟨(g.base 2).1,g.all 4 w4 3 c4 2⟩
      · exact ⟨(g.base 3).2,(g.base 3).1⟩
    refine g.kill 4 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inr (Or.inl w3))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43)⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
  have w2 : g.W 2 := by
    refine g.force 2 ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43)⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43)⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨(g.base 1).2,(g.base 1).1⟩
  by_cases e33 : g.E 3 3
  · refine g.kill 3 4 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e33 (Or.inr (Or.inl w4))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
  by_cases e23 : g.E 2 3
  · refine g.kill 2 4 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 e23 (Or.inr (Or.inl w4))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,g.see 3 1 ((g.two 3 w3 3 1 (by decide)).resolve_left e33)⟩
    · exact fun _ => ⟨(g.base 2).2,g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
  refine g.kill 2 4 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 ((g.two 2 w2 3 2 (by decide)).resolve_left e23) (Or.inr (Or.inl w4))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,g.see 3 1 ((g.two 3 w3 3 1 (by decide)).resolve_left e33)⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  · exact fun h => (h rfl).elim

set_option maxHeartbeats 4000000 in
theorem win012 (g : Game82 prev79 1 2 2) : False := by
  have w1 : g.W 1 := by
    refine g.force 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨(g.base 1).2,(g.base 1).1⟩
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
  by_cases e10 : g.E 1 0
  · refine g.kill 1 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w1 e10 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases c1 : g.C 1 2
  · refine g.kill 1 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w1 ((g.two 1 w1 0 1 (by decide)).resolve_left e10) (Or.inl c1)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e30 : g.E 3 0
  · refine g.kill 3 0 ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e30 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 2).2,(g.base 2).1⟩
    · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
    · exact fun _ => ⟨g.see 1 3 ((g.two 1 w1 0 3 (by decide)).resolve_left e10),(g.base 3).2⟩
  refine g.kill 3 4 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 0 3 (by decide)).resolve_left e30) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨g.see 3 1 ((g.two 3 w3 0 1 (by decide)).resolve_left e30),(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 2).1,g.see 1 2 ((g.two 1 w1 0 2 (by decide)).resolve_left e10)⟩
  · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩

set_option maxHeartbeats 4000000 in
theorem win013 (g : Game82 prev79 1 3 1) : False := by
  have w3 : g.W 3 := by
    refine g.force 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e33 : g.E 3 3
  · refine g.kill 3 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w3 e33 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  by_cases c3 : g.C 3 2
  · refine g.kill 3 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inl c3)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 3 0 ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inl (g.hit 3 w3 2 0 (by decide) c3))
  apply each82
  · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
  · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win014 (g : Game82 prev79 1 4 1) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e40 : g.E 4 0
  · refine g.kill 4 0 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e40 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
    · exact fun _ => ⟨(g.base 2).2,(g.base 2).1⟩
    · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
  by_cases c4 : g.C 4 3
  · refine g.kill 4 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 0 3 (by decide)).resolve_left e40) (Or.inl c4)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,g.see 4 2 ((g.two 4 w4 0 2 (by decide)).resolve_left e40)⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
  refine g.kill 4 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 0 3 (by decide)).resolve_left e40) (Or.inr (Or.inl w3))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun h => (h rfl).elim

set_option maxHeartbeats 4000000 in
theorem win023 (g : Game82 prev79 2 3 2) : False := by
  have w3 : g.W 3 := by
    refine g.force 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨(g.base 1).2,(g.base 1).1⟩
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
  by_cases e33 : g.E 3 3
  · refine g.kill 3 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w3 e33 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  by_cases c3 : g.C 3 2
  · refine g.kill 3 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inl c3)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e13 : g.E 1 3
  · refine g.kill 1 4 ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w1 e13 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,g.see 3 0 ((g.two 3 w3 3 0 (by decide)).resolve_left e33)⟩
    · exact fun _ => ⟨(g.base 2).2,(g.base 2).1⟩
    · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
    · exact fun h => (h rfl).elim
  refine g.kill 1 0 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w1 ((g.two 1 w1 3 0 (by decide)).resolve_left e13) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
  · exact fun _ => ⟨g.see 3 1 ((g.two 3 w3 3 1 (by decide)).resolve_left e33),(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 2).1,g.see 1 2 ((g.two 1 w1 3 2 (by decide)).resolve_left e13)⟩
  · exact fun h => (h rfl).elim

set_option maxHeartbeats 4000000 in
theorem win024 (g : Game82 prev79 2 4 2) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨(g.base 1).2,(g.base 1).1⟩
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
  by_cases e41 : g.E 4 1
  · refine g.kill 4 0 ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e41 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
    · exact fun _ => ⟨(g.base 2).2,(g.base 2).1⟩
  by_cases c4 : g.C 4 3
  · refine g.kill 4 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 1 3 (by decide)).resolve_left e41) (Or.inl c4)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,g.see 4 2 ((g.two 4 w4 1 2 (by decide)).resolve_left e41)⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
  refine g.kill 4 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 1 3 (by decide)).resolve_left e41) (Or.inr (Or.inl w3))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun h => (h rfl).elim

set_option maxHeartbeats 4000000 in
theorem win034 (g : Game82 prev79 3 4 3) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e42 : g.E 4 2
  · by_cases c4 : g.C 4 2
    · refine g.kill 4 2 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e42 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
    refine g.kill 4 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e42 (Or.inl (g.hit 4 w4 2 0 (by decide) c4))
    apply each82
    · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
    · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
  by_cases c4 : g.C 4 3
  · refine g.kill 4 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 2 3 (by decide)).resolve_left e42) (Or.inl c4)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  refine g.kill 4 2 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 2 3 (by decide)).resolve_left e42) (Or.inl (g.hit 4 w4 3 2 (by decide) c4))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨g.all 4 w4 3 c4 2,(g.base 2).2⟩

set_option maxHeartbeats 4000000 in
theorem win101 (g : Game82 (fun _ => 0) 0 1 1) : False := by
  have w0 : g.W 0 := by
    refine g.force 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e01 : g.E 0 1
  · refine g.kill 0 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e01 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 0 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 1 2 (by decide)).resolve_left e01) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win102 (g : Game82 (fun _ => 0) 0 2 2) : False := by
  have w0 : g.W 0 := by
    refine g.force 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e00 : g.E 0 0
  · refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e00 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 0 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 0 2 (by decide)).resolve_left e00) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win103 (g : Game82 (fun _ => 0) 0 3 3) : False := by
  have w0 : g.W 0 := by
    refine g.force 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e00 : g.E 0 0
  · refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e00 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 0 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 0 1 (by decide)).resolve_left e00) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win104 (g : Game82 (fun _ => 0) 0 4 4) : False := by
  have w0 : g.W 0 := by
    refine g.force 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e00 : g.E 0 0
  · refine g.kill 0 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 e00 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 0 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w0 ((g.two 0 w0 0 1 (by decide)).resolve_left e00) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win112 (g : Game82 (fun _ => 0) 1 2 1) : False := by
  have w2 : g.W 2 := by
    refine g.force 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w4 : g.W 4 := by
    refine g.force 4 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  by_cases e21 : g.E 2 1
  · by_cases c2 : g.C 2 0
    · refine g.kill 2 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 e21 (Or.inl c2)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
    have w0 : g.W 0 := by
      refine g.force 0 ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨(g.base 1).2,(g.base 1).1⟩
      · exact ⟨g.all 2 w2 0 c2 0,(g.base 0).2⟩
      · exact ⟨g.all 2 w2 0 c2 2,(g.base 2).2⟩
      · exact ⟨g.all 2 w2 0 c2 3,(g.base 3).2⟩
    refine g.kill 2 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 e21 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 1).2,(g.base 1).1⟩
    · exact ⟨g.see 2 0 ((g.two 2 w2 1 0 (by decide)).resolve_left e21),(g.base 0).2⟩
    · exact ⟨g.see 2 2 ((g.two 2 w2 1 2 (by decide)).resolve_left e21),(g.base 2).2⟩
    · exact ⟨g.see 2 3 ((g.two 2 w2 1 3 (by decide)).resolve_left e21),(g.base 3).2⟩
  by_cases e31 : g.E 3 1
  · refine g.kill 3 0 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e31 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 2).1,g.see 2 2 ((g.two 2 w2 1 2 (by decide)).resolve_left e21)⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 3 0 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 1 2 (by decide)).resolve_left e31) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win113 (g : Game82 (fun _ => 0) 1 3 1) : False := by
  have w3 : g.W 3 := by
    refine g.force 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w4 : g.W 4 := by
    refine g.force 4 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  have w2 : g.W 2 := by
    refine g.force 2 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e32 : g.E 3 2
  · by_cases c3 : g.C 3 0
    · refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inl c3)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
    have w0 : g.W 0 := by
      refine g.force 0 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨(g.base 2).2,(g.base 2).1⟩
      · exact ⟨g.all 3 w3 0 c3 1,(g.base 1).2⟩
      · exact ⟨g.all 3 w3 0 c3 0,(g.base 0).2⟩
      · exact ⟨g.all 3 w3 0 c3 3,(g.base 3).2⟩
    refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨g.see 3 1 ((g.two 3 w3 2 1 (by decide)).resolve_left e32),(g.base 1).2⟩
    · exact ⟨g.see 3 0 ((g.two 3 w3 2 0 (by decide)).resolve_left e32),(g.base 0).2⟩
    · exact ⟨g.see 3 3 ((g.two 3 w3 2 3 (by decide)).resolve_left e32),(g.base 3).2⟩
  by_cases e42 : g.E 4 2
  · refine g.kill 4 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e42 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,g.see 3 3 ((g.two 3 w3 2 3 (by decide)).resolve_left e32)⟩
  refine g.kill 4 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 2 3 (by decide)).resolve_left e42) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩

set_option maxHeartbeats 4000000 in
theorem win114 (g : Game82 (fun _ => 0) 1 4 1) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  have w2 : g.W 2 := by
    refine g.force 2 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 0
    · refine g.kill 4 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    have w0 : g.W 0 := by
      refine g.force 0 ((Equiv.swap (1 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨(g.base 3).2,(g.base 3).1⟩
      · exact ⟨g.all 4 w4 0 c4 1,(g.base 1).2⟩
      · exact ⟨g.all 4 w4 0 c4 2,(g.base 2).2⟩
      · exact ⟨g.all 4 w4 0 c4 0,(g.base 0).2⟩
    refine g.kill 4 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (1 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
    · exact ⟨g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43),(g.base 2).2⟩
    · exact ⟨g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43),(g.base 0).2⟩
  by_cases e33 : g.E 3 3
  · refine g.kill 3 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e33 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
  refine g.kill 3 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  · exact fun h => (h rfl).elim

set_option maxHeartbeats 4000000 in
theorem win123 (g : Game82 (fun _ => 0) 2 3 2) : False := by
  have w3 : g.W 3 := by
    refine g.force 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w4 : g.W 4 := by
    refine g.force 4 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e32 : g.E 3 2
  · by_cases c3 : g.C 3 0
    · refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inl c3)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
    have w0 : g.W 0 := by
      refine g.force 0 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨g.all 3 w3 0 c3 0,(g.base 0).2⟩
      · exact ⟨(g.base 2).2,(g.base 2).1⟩
      · exact ⟨g.all 3 w3 0 c3 1,(g.base 1).2⟩
      · exact ⟨g.all 3 w3 0 c3 3,(g.base 3).2⟩
    refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨g.see 3 0 ((g.two 3 w3 2 0 (by decide)).resolve_left e32),(g.base 0).2⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨g.see 3 1 ((g.two 3 w3 2 1 (by decide)).resolve_left e32),(g.base 1).2⟩
    · exact ⟨g.see 3 3 ((g.two 3 w3 2 3 (by decide)).resolve_left e32),(g.base 3).2⟩
  by_cases e42 : g.E 4 2
  · refine g.kill 4 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e42 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,g.see 3 3 ((g.two 3 w3 2 3 (by decide)).resolve_left e32)⟩
  refine g.kill 4 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 2 3 (by decide)).resolve_left e42) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩

set_option maxHeartbeats 4000000 in
theorem win124 (g : Game82 (fun _ => 0) 2 4 2) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 0
    · refine g.kill 4 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    have w0 : g.W 0 := by
      refine g.force 0 ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨g.all 4 w4 0 c4 0,(g.base 0).2⟩
      · exact ⟨(g.base 3).2,(g.base 3).1⟩
      · exact ⟨g.all 4 w4 0 c4 2,(g.base 2).2⟩
      · exact ⟨g.all 4 w4 0 c4 1,(g.base 1).2⟩
    refine g.kill 4 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43),(g.base 0).2⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43),(g.base 2).2⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
  by_cases e33 : g.E 3 3
  · refine g.kill 3 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e33 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
  refine g.kill 3 0 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  · exact fun h => (h rfl).elim

set_option maxHeartbeats 4000000 in
theorem win134 (g : Game82 (fun _ => 0) 3 4 3) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w2 : g.W 2 := by
    refine g.force 2 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 0
    · refine g.kill 4 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    have w0 : g.W 0 := by
      refine g.force 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨g.all 4 w4 0 c4 0,(g.base 0).2⟩
      · exact ⟨g.all 4 w4 0 c4 1,(g.base 1).2⟩
      · exact ⟨(g.base 3).2,(g.base 3).1⟩
      · exact ⟨g.all 4 w4 0 c4 2,(g.base 2).2⟩
    refine g.kill 4 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43),(g.base 0).2⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43),(g.base 2).2⟩
  by_cases e23 : g.E 2 3
  · refine g.kill 2 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 e23 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  refine g.kill 2 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 ((g.two 2 w2 3 1 (by decide)).resolve_left e23) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩

set_option maxHeartbeats 4000000 in
theorem win201 (g : Game82 left78 0 1 0) : False := by
  have w1 : g.W 1 := by
    refine g.force 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e13 : g.E 1 3
  · refine g.kill 1 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w1 e13 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  refine g.kill 1 2 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w1 ((g.two 1 w1 3 0 (by decide)).resolve_left e13) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun _ => ⟨g.see 1 1 ((g.two 1 w1 3 1 (by decide)).resolve_left e13),(g.base 1).1⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩

set_option maxHeartbeats 4000000 in
theorem win202 (g : Game82 left78 0 2 0) : False := by
  have w2 : g.W 2 := by
    refine g.force 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e21 : g.E 2 1
  · by_cases c2 : g.C 2 0
    · refine g.kill 2 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 e21 (Or.inl c2)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
    refine g.kill 2 1 ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w2 e21 (Or.inl (g.hit 2 w2 0 1 (by decide) c2))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨g.all 2 w2 0 c2 0,(g.base 0).1⟩
    · exact fun _ => ⟨g.all 2 w2 0 c2 2,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 2 3 ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w2 ((g.two 2 w2 1 2 (by decide)).resolve_left e21) (Or.inr (Or.inl w3))
  apply each82
  · exact fun _ => ⟨g.see 2 0 ((g.two 2 w2 1 0 (by decide)).resolve_left e21),(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).2,(g.base 1).1⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win203 (g : Game82 left78 0 3 0) : False := by
  have w3 : g.W 3 := by
    refine g.force 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w2 : g.W 2 := by
    refine g.force 2 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e32 : g.E 3 2
  · by_cases c3 : g.C 3 0
    · refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inl c3)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
    refine g.kill 3 1 ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inl (g.hit 3 w3 0 1 (by decide) c3))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨g.all 3 w3 0 c3 1,(g.base 1).2⟩
    · exact fun _ => ⟨g.all 3 w3 0 c3 0,(g.base 0).1⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 3 2 ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 2 1 (by decide)).resolve_left e32) (Or.inr (Or.inl w2))
  apply each82
  · exact fun _ => ⟨g.see 3 0 ((g.two 3 w3 2 0 (by decide)).resolve_left e32),(g.base 0).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).2,(g.base 2).1⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win204 (g : Game82 left78 0 4 0) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 1
    · refine g.kill 4 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    refine g.kill 4 2 ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl (g.hit 4 w4 1 2 (by decide) c4))
    apply each82
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  refine g.kill 4 2 ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 3 1 (by decide)).resolve_left e43) (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
  apply each82
  · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43),(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩

set_option maxHeartbeats 4000000 in
theorem win212 (g : Game82 left78 1 2 1) : False := by
  have w2 : g.W 2 := by
    refine g.force 2 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e23 : g.E 2 3
  · refine g.kill 2 4 ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 3 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w2 e23 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  by_cases c2 : g.C 2 0
  · refine g.kill 2 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 ((g.two 2 w2 3 1 (by decide)).resolve_left e23) (Or.inl c2)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 1).2,(g.base 1).1⟩
    · exact ⟨g.see 2 0 ((g.two 2 w2 3 0 (by decide)).resolve_left e23),(g.base 0).2⟩
    · exact ⟨g.all 2 w2 0 c2 3,(g.base 3).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  refine g.kill 2 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 1 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 ((g.two 2 w2 3 1 (by decide)).resolve_left e23) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win213 (g : Game82 left78 1 3 1) : False := by
  have w3 : g.W 3 := by
    refine g.force 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  have w2 : g.W 2 := by
    refine g.force 2 ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e33 : g.E 3 3
  · refine g.kill 3 4 ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 3 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) ?_ w3 e33 (Or.inr (Or.inr ⟨by decide,by intro s; fin_cases s <;> decide⟩))
    apply each82
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun h => (h rfl).elim
  by_cases c3 : g.C 3 0
  · refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inl c3)
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨g.all 3 w3 0 c3 3,(g.base 3).2⟩
    · exact ⟨g.see 3 0 ((g.two 3 w3 3 0 (by decide)).resolve_left e33),(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
  refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win214 (g : Game82 left78 1 4 1) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 1
    · refine g.kill 4 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    refine g.kill 4 0 ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl (g.hit 4 w4 1 0 (by decide) c4))
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨g.all 4 w4 1 c4 0,(g.base 0).2⟩
  by_cases c4 : g.C 4 0
  · refine g.kill 4 0 ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 3 0 (by decide)).resolve_left e43) (Or.inl c4)
    apply each82
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
    · exact ⟨g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43),(g.base 2).2⟩
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
  refine g.kill 4 0 ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 0 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 ((g.two 4 w4 3 0 (by decide)).resolve_left e43) (Or.inr (Or.inl w0))
  apply each82
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun _ => ⟨(g.base 3).2,(g.base 3).1⟩

set_option maxHeartbeats 4000000 in
theorem win223 (g : Game82 left78 2 3 2) : False := by
  have w3 : g.W 3 := by
    refine g.force 3 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e32 : g.E 3 2
  · by_cases c3 : g.C 3 0
    · refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inl c3)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun h => (h rfl).elim
      · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
    have w1 : g.W 1 := by
      refine g.force 1 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨(g.base 2).1,(g.base 2).2⟩
      · exact ⟨(g.base 0).1,(g.base 0).2⟩
      · exact ⟨(g.base 1).1,(g.base 1).2⟩
      · exact ⟨g.all 3 w3 0 c3 3,(g.base 3).2⟩
    have w4 : g.W 4 := by
      refine g.force 4 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) (Or.inl ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨(g.base 2).2,(g.base 2).1⟩
      · exact ⟨g.all 3 w3 0 c3 1,(g.base 1).2⟩
      · exact ⟨g.all 3 w3 0 c3 3,(g.base 3).2⟩
      · exact ⟨(g.base 0).1,(g.base 0).2⟩
    have w0 : g.W 0 := by
      refine g.force 0 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
      apply each82
      · exact ⟨g.all 3 w3 0 c3 0,(g.base 0).2⟩
      · exact ⟨(g.base 2).2,(g.base 2).1⟩
      · exact ⟨g.all 3 w3 0 c3 1,(g.base 1).2⟩
      · exact ⟨(g.base 3).1,(g.base 3).2⟩
    refine g.kill 3 0 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e32 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨g.see 3 3 ((g.two 3 w3 2 3 (by decide)).resolve_left e32),(g.base 3).2⟩
  have w4 : g.W 4 := by
    refine g.force 4 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨g.see 3 1 ((g.two 3 w3 2 1 (by decide)).resolve_left e32),(g.base 1).2⟩
    · exact ⟨g.see 3 3 ((g.two 3 w3 2 3 (by decide)).resolve_left e32),(g.base 3).2⟩
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨g.see 3 0 ((g.two 3 w3 2 0 (by decide)).resolve_left e32),(g.base 0).2⟩
    · exact ⟨(g.base 2).2,(g.base 2).1⟩
    · exact ⟨g.see 3 1 ((g.two 3 w3 2 1 (by decide)).resolve_left e32),(g.base 1).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e12 : g.E 1 2
  · refine g.kill 3 0 (Equiv.refl (Fin 5)) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 2 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 2 0 (by decide)).resolve_left e32) (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 2).1,g.see 1 2 e12⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  refine g.kill 1 0 ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) 1 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w1 ((g.two 1 w1 2 0 (by decide)).resolve_left e12) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
  · exact fun _ => ⟨g.see 3 3 ((g.two 3 w3 2 3 (by decide)).resolve_left e32),(g.base 3).2⟩

set_option maxHeartbeats 4000000 in
theorem win224 (g : Game82 left78 2 4 2) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 1
    · refine g.kill 4 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    refine g.kill 4 3 ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl (g.hit 4 w4 1 3 (by decide) c4))
    apply each82
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun h => (h rfl).elim
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43)⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
  have w3 : g.W 3 := by
    refine g.force 3 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43),(g.base 0).1⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
    · exact ⟨g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43),(g.base 2).2⟩
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
  by_cases e13 : g.E 1 3
  · refine g.kill 1 3 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w1 e13 (Or.inr (Or.inl w3))
    apply each82
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 0).1,g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
  by_cases e33 : g.E 3 3
  · refine g.kill 3 1 ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 e33 (Or.inr (Or.inl w1))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 2).1,g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
  refine g.kill 3 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w3 ((g.two 3 w3 3 2 (by decide)).resolve_left e33) (Or.inr (Or.inl w0))
  apply each82
  · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
  · exact fun _ => ⟨g.see 1 1 ((g.two 1 w1 3 1 (by decide)).resolve_left e13),(g.base 1).2⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  · exact fun h => (h rfl).elim

set_option maxHeartbeats 4000000 in
theorem win234 (g : Game82 left78 3 4 3) : False := by
  have w4 : g.W 4 := by
    refine g.force 4 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,(g.base 0).2⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).1,(g.base 3).2⟩
  by_cases e43 : g.E 4 3
  · by_cases c4 : g.C 4 1
    · refine g.kill 4 1 (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl c4)
      apply each82
      · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
      · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
      · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
      · exact fun h => (h rfl).elim
    refine g.kill 4 2 ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w4 e43 (Or.inl (g.hit 4 w4 1 2 (by decide) c4))
    apply each82
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  have w1 : g.W 1 := by
    refine g.force 1 ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 0).1,g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43)⟩
    · exact ⟨(g.base 1).1,(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
  have w2 : g.W 2 := by
    refine g.force 2 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5)))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) (Or.inr ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43),(g.base 0).1⟩
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
    · exact ⟨(g.base 2).1,(g.base 2).2⟩
  have w0 : g.W 0 := by
    refine g.force 0 ((Equiv.swap (0 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4))) (Or.inl ⟨rfl,rfl⟩) ?_
    apply each82
    · exact ⟨(g.base 3).2,(g.base 3).1⟩
    · exact ⟨g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43),(g.base 1).2⟩
    · exact ⟨g.see 4 2 ((g.two 4 w4 3 2 (by decide)).resolve_left e43),(g.base 2).2⟩
    · exact ⟨(g.base 0).2,(g.base 0).1⟩
  by_cases e13 : g.E 1 3
  · refine g.kill 1 2 ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) 3 (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w1 e13 (Or.inr (Or.inl w2))
    apply each82
    · exact fun _ => ⟨(g.base 1).1,(g.base 1).2⟩
    · exact fun _ => ⟨(g.base 0).1,g.see 4 0 ((g.two 4 w4 3 0 (by decide)).resolve_left e43)⟩
    · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩
    · exact fun h => (h rfl).elim
  by_cases e23 : g.E 2 3
  · refine g.kill 2 0 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 e23 (Or.inr (Or.inl w0))
    apply each82
    · exact fun _ => ⟨(g.base 0).1,(g.base 0).2⟩
    · exact fun _ => ⟨(g.base 1).1,g.see 4 1 ((g.two 4 w4 3 1 (by decide)).resolve_left e43)⟩
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨g.see 1 2 ((g.two 1 w1 3 2 (by decide)).resolve_left e13),(g.base 2).2⟩
  refine g.kill 2 1 ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) 2 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ?_ w2 ((g.two 2 w2 3 1 (by decide)).resolve_left e23) (Or.inr (Or.inl w1))
  apply each82
  · exact fun _ => ⟨(g.base 0).2,(g.base 0).1⟩
  · exact fun _ => ⟨(g.base 3).1,(g.base 3).2⟩
  · exact fun h => (h rfl).elim
  · exact fun _ => ⟨(g.base 2).1,(g.base 2).2⟩

end LKS.Round82
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
variable {L j : I → V}

theorem choice82 (shape : shape79 L) {u v : V} (lt : u < v) :
    ∃ x, (L=prev79 ∨ L=left78 ∨ (L=(fun _ => 0) ∧ x ≠ 0)) ∧ (Game82 L u v x → False) := by
  rcases shape with rfl|rfl|rfl
  · fin_cases u <;> fin_cases v <;> try (exfalso; revert lt; decide)
    · exact ⟨1,.inl rfl,win001⟩
    · exact ⟨2,.inl rfl,win002⟩
    · exact ⟨3,.inl rfl,win003⟩
    · exact ⟨0,.inl rfl,win004⟩
    · exact ⟨2,.inl rfl,win012⟩
    · exact ⟨1,.inl rfl,win013⟩
    · exact ⟨1,.inl rfl,win014⟩
    · exact ⟨2,.inl rfl,win023⟩
    · exact ⟨2,.inl rfl,win024⟩
    · exact ⟨3,.inl rfl,win034⟩
  · fin_cases u <;> fin_cases v <;> try (exfalso; revert lt; decide)
    · exact ⟨0,.inr (.inl rfl),win201⟩
    · exact ⟨0,.inr (.inl rfl),win202⟩
    · exact ⟨0,.inr (.inl rfl),win203⟩
    · exact ⟨0,.inr (.inl rfl),win204⟩
    · exact ⟨1,.inr (.inl rfl),win212⟩
    · exact ⟨1,.inr (.inl rfl),win213⟩
    · exact ⟨1,.inr (.inl rfl),win214⟩
    · exact ⟨2,.inr (.inl rfl),win223⟩
    · exact ⟨2,.inr (.inl rfl),win224⟩
    · exact ⟨3,.inr (.inl rfl),win234⟩
  · fin_cases u <;> fin_cases v <;> try (exfalso; revert lt; decide)
    · exact ⟨1,.inr (.inr ⟨rfl,by decide⟩),win101⟩
    · exact ⟨2,.inr (.inr ⟨rfl,by decide⟩),win102⟩
    · exact ⟨3,.inr (.inr ⟨rfl,by decide⟩),win103⟩
    · exact ⟨4,.inr (.inr ⟨rfl,by decide⟩),win104⟩
    · exact ⟨1,.inr (.inr ⟨rfl,by decide⟩),win112⟩
    · exact ⟨1,.inr (.inr ⟨rfl,by decide⟩),win113⟩
    · exact ⟨1,.inr (.inr ⟨rfl,by decide⟩),win114⟩
    · exact ⟨2,.inr (.inr ⟨rfl,by decide⟩),win123⟩
    · exact ⟨2,.inr (.inr ⟨rfl,by decide⟩),win124⟩
    · exact ⟨3,.inr (.inr ⟨rfl,by decide⟩),win134⟩

theorem copyDouble82 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    {p D} (shape : shape79 L) (h : DataParam79 9 T L p j D)
    {u v : V} (lt : u < v) {i l : I} (ne : i ≠ l)
    (ji : j i=v) (jl : j l=v) (rest : ∀ s, s ≠ i → s ≠ l → j s=u) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨x,ok,win⟩ := choice82 shape lt
  have m : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by omega
  have gift : ∃ a : V → Fin N, Injective a ∧ (∀ t, a t ∈ high F k) ∧
      Joint70 F (high F k) (univ.image a) (fun _ : I => a x) (lists80 F (high F k) a L) := by
    rcases ok with e|e|⟨rfl,xe⟩
    · exact real80 mi rfl ka ac ht part m (.inl e) x
    · exact real80 mi rfl ka ac ht part m (.inr e) x
    · exact hub80 mi rfl ka ac ht part m x xe
  obtain ⟨a,ai,ah,g⟩ := gift
  obtain ⟨c,ci,ch,b,bi,bm,pack⟩ := game82 mi rfl ka.ge a ai ah ne ji jl rest g win
  exact mi.1.2.2 (graftParam79 ht rfl L (fun s => Nat.le_of_lt_succ (depth79 shape s))
    p h.pi h.edges j D h.arms h.apart h.sep h.cover c b ci bi ch
    (fun s => mem_compl.mp (list80.mp (bm s)).1)
    (fun s => (list80.mp (bm s)).2) pack)
end LKS.Round82

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B Y : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))}
variable {x : Fin n} {r : I → Fin n}

omit [DecidableRel G.Adj] in
theorem narrow82 {D : Finset (Fin n)} (sub : D ⊆ B)
    (gift : Pack69 G H (Q ∪ B) r) : Pack69 G H (Q ∪ D) r := by
  obtain ⟨f,g,fi,gi,o⟩ := gift
  refine ⟨f,g,fi,gi,fun s => ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := o s
  have le : Q ∪ D ⊆ Q ∪ B := union_subset_union_right sub
  exact ⟨h1,fun e => h2 (le e),h3,fun e => h4 (le e),h5⟩

def Rich82 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (y p : Fin n) :=
  8 ≤ (zone62 G Hᶜ y ∩ zone62 G Hᶜ p).card

set_option maxHeartbeats 2000000 in
theorem cut82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (ri : Injective r) (qr : ∀ i, r i ∈ Q) (yc : Y.card=3)
    (out : ∀ i, r i ≠ x → r i ∈ Y)
    (gift : Pack69 G H (Q ∪ B) (fun _ : I => x))
    (no : ¬Pack69 G H (Q ∪ B) r) :
    (B.card=4 ∧ ∃ U ⊆ Y, Duo80 G H Q B U) ∨
    ((∀ u ∈ Y, ∀ v ∈ Y, Rich82 G H u v) ∧ 2 ≤ B.card ∧
      (B.card=2 → ∃ Z, (Q ∪ Z).card=7 ∧ (trap70 G H (Q ∪ Z)).card=10 ∧
        (∀ v ∈ Y, zone62 G Hᶜ v=B ∪ trap70 G H (Q ∪ Z)) ∧
        ∀ w ∈ trap70 G H (Q ∪ Z), ∀ e ∈ B, Pack69 G H (Q ∪ insert w (B.erase e)) r)) := by
  obtain ⟨D,C,Z,s⟩ := (shortage69 r).mp no
  have h := clean80 s
  have sub : D.image r ⊆ Y :=
    image_subset_iff.mpr fun i m => out i (mem_filter.mp (avoid80 h gift m)).2
  have sz := card_le_card sub
  have di := card_image_of_injective D ri
  obtain ⟨lo,_,_,tri⟩ := survive80 mi eq hk qh qc bl bc qr h (by omega)
  by_cases two : D.card=2
  · obtain ⟨z,d⟩ := pairCut81 mi eq hk qh qc bl bc qr h two (by omega)
    exact .inl ⟨z,_,sub,d⟩
  have dc : D.card=3 := by omega
  have yr := eq_of_subset_of_card_le sub (by omega)
  right
  constructor
  · rw [← yr]
    intro u hu v hv
    exact le_trans (by decide : 8 ≤ 10) (tri dc (by omega) u hu v hv)
  by_cases sm : B.card ≤ 2
  · obtain ⟨be,_,vc,sz',_,tc,dis,each⟩ :=
      sharpThree81 mi eq hk qh qc bl sm qr h dc (by omega)
    refine ⟨be.ge,fun _ => ⟨Z \ Q,sz',tc,?_,?_⟩⟩
    · rw [← yr]
      intro v hv
      obtain ⟨i,m,rfl⟩ := mem_image.mp hv
      exact (each i m).2
    intro w wt e em
    have d (i) (m : i ∉ D) : r i=x := by
      by_contra ex
      obtain ⟨j,jd,hj⟩ := mem_image.mp (yr.symm ▸ out i ex : r i ∈ D.image r)
      exact m (ri hj ▸ jd)
    apply three81 d dc vc sdiff_disjoint qh h.2.1 bl qr each gift em
      (disjoint_left.mp dis em) wt (insert_subset_insert w (erase_subset ..))
    have en : e ≠ w := fun l => disjoint_left.mp dis em (l.symm ▸ wt)
    simp [en]
  exact ⟨by omega,fun e => by omega⟩

structure Cuts82 (L : I → V) (o x : V) where
  A : V → I → Prop
  R : V → V → Prop
  P : V → V → Prop
  base : ∀ t, A (L t) t ∧ A t.succ t
  sym : ∀ a b, R a b → R b a
  rev : ∀ a b, P a b → P b a
  rich : ∀ a b, P a b → R a b
  see : ∀ a b, P a b → ∀ t, A a t
  unique : ∀ a b c, P a b → P a c → b ≠ c → False
  step : ∀ (σ : Equiv.Perm V) (π : Equiv.Perm I) (S : Finset I) (a b c : V),
    σ o ≠ x → ({a,b,c} : Finset V) = univ \ {x,σ o} →
    (∀ t, (t ∈ S ∧ Fits L A σ π t) ∨ (t ∉ S ∧ R (σ (L t)) (σ t.succ))) →
    ((S.card=4 ∧ (P a b ∨ P a c ∨ P b c)) ∨
      (R a b ∧ R a c ∧ R b c ∧ 2 ≤ S.card ∧
       ∀ t ∈ S, ∀ s ∈ S, S.card=2 →
       ∀ y ∈ ({a,b,c} : Finset V), ∀ z ∈ ({a,b,c} : Finset V), ∀ p q,
       Side L σ t y p → Side L σ s z q → p ≠ q → False))

set_option maxHeartbeats 5000000 in
theorem quad82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (a : V → Fin n) (ai : Injective a) (ah : ∀ i, a i ∈ H)
    {L j : I → V} {o d : V} (ji : Injective j) (jo : ∀ s, j s ≠ o)
    (gift : Joint70 G H (univ.image a) (fun _ : I => a d) (lists80 G H a L))
    (win : Cuts82 L o d → False) :
    ∃ c : V → Fin n, Injective c ∧ (∀ t, c t ∈ H) ∧
    Joint70 G H (univ.image c) (c ∘ j) (lists80 G H c L) := by
  by_contra bad
  obtain ⟨b,bi,bm,g⟩ := gift
  let Q := univ.image a
  let B := univ.image b
  have aq (t) : a t ∈ Q := mem_image_of_mem _ (mem_univ _)
  have bb (t) : b t ∈ B := mem_image_of_mem _ (mem_univ _)
  have qh : Q ⊆ H := image_subset_iff.mpr fun t _ => ah t
  have qc : Q.card=5 := by simp [Q,card_image_of_injective _ ai]
  have bl : B ⊆ Hᶜ := image_subset_iff.mpr fun t _ => (list80.mp (bm t)).1
  have bc : B.card=4 := by simp [B,card_image_of_injective _ bi]
  let A (y : V) (t : I) := G.Adj (b t) (a y)
  let R (y z : V) := Rich82 G H (a y) (a z)
  let P (y z : V) := Duo80 G H Q B {a y,a z}
  have sym (y z) (h : R y z) : R z y := by
    unfold R Rich82 at *
    rwa [inter_comm]
  have rev (y z) (h : P y z) : P z y := by
    unfold P at *
    rwa [pair_comm]
  have rich (y z) (h : P y z) : R y z := by
    obtain ⟨S,_,_,_,_,sz,_,box⟩ := h.box
    have u := (box (a y) (by simp)).2
    have v := (box (a z) (by simp)).2
    unfold R Rich82
    rw [u,v,inter_self]
    exact le_trans (by omega : 8 ≤ (trap70 G H S).card) (card_le_card subset_union_right)
  have see (y z) (h : P y z) (t) : A y t := by
    obtain ⟨S,_,_,_,_,_,_,box⟩ := h.box
    have u := (box (a y) (by simp)).2
    exact (zone69.mp (show b t ∈ zone62 G Hᶜ (a y) by rw [u];exact mem_union_left _ (bb _))).1.symm
  apply win
  refine ⟨A,R,P,fun t => ((list82 t).mp (bm t)).2,sym,rev,rich,see,?_,?_⟩
  · intro y z w h h' ne
    have e := (Duo80.unique h h' (mem_insert_self ..) (mem_insert_self ..)).1
    have m : a z ∈ ({a y,a w} : Finset _) := e ▸ (show a z ∈ ({a y,a z} : Finset _) by simp)
    simp only [mem_insert,mem_singleton,ai.eq_iff] at m
    rcases m with rfl|l
    · have sz := h.size
      simp at sz
    exact ne l
  intro σ π S u v w no ys fit
  let c := a ∘ σ
  let f := b ∘ π
  let D := S.image f
  let Y := ({a u,a v,a w} : Finset _)
  let r := c ∘ j
  have ci : Injective c := ai.comp σ.injective
  have fi : Injective f := bi.comp π.injective
  have ce : univ.image c=Q := flip82 a σ
  have fe : univ.image f=B := flip82 b π
  have dc : D.card=S.card := card_image_of_injective S fi
  have sub : D ⊆ B := image_subset_iff.mpr fun t _ => bb (π t)
  have iy : Y=(univ \ {d,σ o}).image a := by rw [← ys];simp [Y]
  have yc : Y.card=3 := by
    rw [iy,card_image_of_injective _ ai,card_sdiff_of_subset (subset_univ _)]
    simp [V,no.symm]
  have out (i) (e : r i ≠ a d) : r i ∈ Y := by
    rw [iy]
    apply mem_image_of_mem a (a:=σ (j i))
    simp [σ.injective.eq_iff,jo i,show σ (j i) ≠ d from fun z => e (congrArg a z)]
  have applyPack (B' : Finset (Fin n)) (f' : I → Fin n) (inj : Injective f')
      (used : ∀ i ∈ S, f' i ∈ B' ∧ f' i ∈ lists80 G H c L i)
      (pack : Pack69 G H (Q ∪ B') r) : False := by
    apply bad
    refine ⟨c,ci,fun i => ah _,?_⟩
    rw [ce]
    apply fill80 (fun i _ m => ((list82 i).mp m).1) f' inj _ pack
    intro i
    by_cases h : i ∈ S
    · exact .inl (used i h)
    right
    have r' := ((fit i).resolve_left (fun l => h l.1)).2
    refine le_trans (show Fintype.card I+4 ≤ 8 by decide) (le_trans r' (card_le_card ?_))
    intro l m
    obtain ⟨hl,hz⟩ := mem_inter.mp m
    exact (list82 i).mpr ⟨(zone69.mp hl).2,(zone69.mp hl).1.symm,(zone69.mp hz).1.symm⟩
  have live (i) (h : i ∈ S) : f i ∈ D ∧ f i ∈ lists80 G H c L i :=
    ⟨mem_image_of_mem _ h,(list82 i).mpr ⟨bl (bb _),((fit i).resolve_right fun l => l.1 h).2⟩⟩
  have fail := applyPack D f fi live
  have dc' := (card_le_card sub).trans bc.le
  rcases cut82 mi eq hk qh qc (sub.trans bl) dc' (ci.comp ji)
    (fun i => aq (σ (j i))) yc out (narrow82 sub g) fail with ⟨sz,U,us,duo⟩|⟨tri,lo,ex⟩
  · left
    refine ⟨dc.symm.trans sz,?_⟩
    have de := eq_of_subset_of_card_le sub (bc.trans sz.symm).le
    rw [de] at duo
    have sc := duo.size
    by_cases hu : a u ∈ U
    · by_cases hv : a v ∈ U
      · by_cases eq' : a u=a v
        · have yw : Y ⊆ {a v,a w} := by simp [Y,eq']
          have := card_le_card yw
          have : ({a v,a w} : Finset _).card ≤ 2 := card_le_two
          omega
        have h' := eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
          (by simpa [eq'] using sc.le)
        exact .inl (h'.symm ▸ duo : Duo80 G H Q B {a u,a v})
      have es : U ⊆ {a u,a w} := by
        intro z m
        have yz := us m
        simp only [Y,mem_insert,mem_singleton] at yz
        exact mem_insert.mpr (yz.imp_right fun f' => mem_singleton.mpr
          (f'.resolve_left fun hz => hv (hz ▸ m)))
      have h' := eq_of_subset_of_card_le es (card_le_two.trans sc.ge)
      exact .inr (.inl (h' ▸ duo : Duo80 G H Q B {a u,a w}))
    have es : U ⊆ {a v,a w} := fun z m =>
      (mem_insert.mp (us m)).resolve_left fun hz => hu (hz ▸ m)
    have h' := eq_of_subset_of_card_le es (card_le_two.trans sc.ge)
    exact .inr (.inr (h' ▸ duo : Duo80 G H Q B {a v,a w}))
  right
  have mem (y) (h : y ∈ ({u,v,w} : Finset V)) : a y ∈ Y := by
    simp only [Y,mem_insert,mem_singleton,ai.eq_iff]
    simpa using h
  refine ⟨tri _ (by simp [Y]) _ (by simp [Y]),tri _ (by simp [Y]) _ (by simp [Y]),
    tri _ (by simp [Y]) _ (by simp [Y]),by omega,?_⟩
  intro t ts s ss sz y hy z hz p q st su pq
  obtain ⟨Z,zc,tc,each,replace⟩ := ex (dc.trans sz)
  have fr : trap70 G H (Q ∪ Z) ⊆ trap70 G H (Q ∪ Z) := Subset.rfl
  have xs : ({a p,a q} : Finset _) ⊆ Q ∪ Z :=
    insert_subset (mem_union_left _ (aq p)) (singleton_subset_iff.mpr (mem_union_left _ (aq q)))
  have xc : ({a p,a q} : Finset _).card=2 := by simp [ai.ne pq]
  obtain ⟨w',wt,l',lm,wa⟩ := touch81 mi eq fr xs (by omega) (card_pos.mp (by omega))
  have finish (i : I) (is' : i ∈ S) (k' l : V) (hk' : k' ∈ ({u,v,w} : Finset V))
      (side : Side L σ i k' l) (wl : G.Adj w' (a l)) : False := by
    have wy : w' ∈ zone62 G Hᶜ (a k') := by
      rw [each _ (mem k' hk')]
      exact mem_union_right _ wt
    have wy' := (zone69.mp wy).1.symm
    have wn : w' ∉ D := by
      intro wm
      have pack := replace w' wt w' wm
      rw [insert_erase wm] at pack
      exact fail pack
    let τ := Equiv.swap w' (f i)
    apply applyPack _ (τ ∘ f) (τ.injective.comp fi) _ (replace w' wt (f i) (live i is').1)
    intro j' h
    by_cases h' : j'=i
    · subst j'
      simp only [comp_apply,τ,Equiv.swap_apply_right]
      refine ⟨mem_insert_self ..,(list82 i).mpr ⟨(zone69.mp wy).2,?_⟩⟩
      simp only [c,comp_apply]
      rcases side with z'|z' <;> rw [z'.1,z'.2] <;> exact ⟨by assumption,by assumption⟩
    have nw : f j' ≠ w' := fun l' => wn (l' ▸ (live j' h).1)
    rw [comp_apply,show τ (f j')=f j' from Equiv.swap_apply_of_ne_of_ne nw (fi.ne h')]
    exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨fi.ne h',(live j' h).1⟩),(live j' h).2⟩
  simp only [mem_insert,mem_singleton] at lm
  rcases lm with rfl|rfl
  · exact finish t ts y p hy st wa
  · exact finish s ss z q hz su wa
end LKS.Round82
open LKS.Round78
namespace LKS.Round82
set_option maxHeartbeats 6000000 in
theorem four04 (g : Cuts82 prev79 4 1) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 0 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 0 2 pair0
    have st1 := g.step ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,2,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,2,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 3 (by decide) 1 4 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 0 3 pair0
    have st1 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {0,1,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 0 3 pair0 2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 3 (by decide) 1 4 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 2 3 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 3 (by decide) 1 4 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  have st1 := g.step ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,3} 0 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inr ⟨by decide,r02⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 3 (by decide) 1 4 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)

set_option maxHeartbeats 6000000 in
theorem four03 (g : Cuts82 prev79 3 0) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 1 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 1 2 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,2,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,2,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,3} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,(g.base 3).2,(g.base 3).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 1 (by decide) 3 (by decide) 0 4 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 1 4 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2,3} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 1 (g.rev 1 4 pair0) 2⟩
      · exact Or.inl ⟨by decide,(g.base 3).2,(g.base 3).1⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 1 4 2 pair0 pair1 (by decide)
    · exact g.unique 1 4 3 pair0 pair1 (by decide)
    · have pr1 := g.rich 2 3 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,(g.base 2).2,g.see 4 1 (g.rev 1 4 pair0) 2⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inr ⟨by decide,r20⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,g.see 3 2 (g.rev 2 3 pair1) 1,g.see 4 1 (g.rev 1 4 pair0) 1⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
      exact tri3.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 1 (by decide) 4 (by decide) 0 3 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,(g.base 2).2,g.see 4 1 (g.rev 1 4 pair0) 2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 1 (by decide) 4 (by decide) 0 3 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 2 4 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,g.see 4 2 (g.rev 2 4 pair0) 2,(g.base 2).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,(g.base 2).2,g.see 4 2 (g.rev 2 4 pair0) 2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 1 (by decide) 4 (by decide) 0 3 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) (by decide)
  have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,3} 1 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inr ⟨by decide,r02⟩
    · exact Or.inl ⟨by decide,(g.base 3).2,(g.base 3).1⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 1 (by decide) 3 (by decide) 0 4 (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) (by decide)

set_option maxHeartbeats 6000000 in
theorem four02 (g : Cuts82 prev79 2 1) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 0 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 0 3 pair0
    have st1 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {0,1,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 0 3 pair0 2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 0 (g.rev 0 3 pair0) 1⟩
      · exact Or.inr ⟨by decide,(g.sym 2 3 r10)⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))))) {3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inr ⟨by decide,r32⟩
      · exact Or.inr ⟨by decide,(g.sym 3 4 r22)⟩
      · exact Or.inl ⟨by decide,g.see 3 0 (g.rev 0 3 pair0) 0,(g.base 0).2⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({3} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({3} : Finset I).card) tri4.2.2.2.1
  · have pr0 := g.rich 0 4 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,2,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 0 (g.rev 0 4 pair0) 1⟩
      · exact Or.inl ⟨by decide,(g.base 3).2,(g.base 3).1⟩
      · exact Or.inl ⟨by decide,(g.base 2).2,(g.base 2).1⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 0 4 2 pair0 pair1 (by decide)
    · exact g.unique 0 4 3 pair0 pair1 (by decide)
    · have pr1 := g.rich 2 3 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 0 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,(g.base 2).2,g.see 4 0 (g.rev 0 4 pair0) 2⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 0 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 2 (g.rev 2 3 pair1) 1⟩
        · exact Or.inr ⟨by decide,(g.sym 2 3 pr1)⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 0 (g.rev 0 4 pair0) 2⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1} 0 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 0 (g.rev 0 4 pair0) 1⟩
        · exact Or.inr ⟨by decide,(g.sym 2 4 r32)⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))))) {3} 0 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r40⟩
        · exact Or.inr ⟨by decide,r42⟩
        · exact Or.inr ⟨by decide,r22⟩
        · exact Or.inl ⟨by decide,g.see 4 0 (g.rev 0 4 pair0) 0,(g.base 0).2⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({3} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({3} : Finset I).card) tri5.2.2.2.1
    have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,(g.base 2).2,g.see 4 0 (g.rev 0 4 pair0) 2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))))) {3} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inr ⟨by decide,r22⟩
      · exact Or.inl ⟨by decide,g.see 4 0 (g.rev 0 4 pair0) 0,(g.base 0).2⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({3} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({3} : Finset I).card) tri3.2.2.2.1
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 4 pair0 1⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,g.see 4 3 (g.rev 3 4 pair0) 2,(g.base 2).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 3 (g.rev 3 4 pair0) 1⟩
      · exact Or.inr ⟨by decide,(g.sym 2 4 r22)⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))))) {3} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inr ⟨by decide,r32⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,g.see 4 3 (g.rev 3 4 pair0) 0,(g.base 0).2⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({3} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({3} : Finset I).card) tri4.2.2.2.1
  have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {2,3} 0 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r01⟩
    · exact Or.inr ⟨by decide,(g.sym 3 4 r02)⟩
    · exact Or.inl ⟨by decide,(g.base 2).2,(g.base 2).1⟩
    · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({2,3} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 2 (by decide) 3 (by decide) (by decide) 2 (by decide) 2 (by decide) 3 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)

set_option maxHeartbeats 6000000 in
theorem four01 (g : Cuts82 prev79 1 0) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 2 3 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 3 pair0 0⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inr ⟨by decide,(g.sym 3 4 r12)⟩
      · exact Or.inl ⟨by decide,g.see 3 2 (g.rev 2 3 pair0) 1,(g.base 1).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,(g.sym 2 3 r10)⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
  · have pr0 := g.rich 2 4 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,g.see 4 2 (g.rev 2 4 pair0) 2,(g.base 2).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 4 pair0 0⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,g.see 4 2 (g.rev 2 4 pair0) 1,(g.base 1).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,(g.sym 2 3 r10)⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 3 4 pair0 0⟩
      · exact Or.inr ⟨by decide,(g.sym 2 3 r10)⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,g.see 4 3 (g.rev 3 4 pair0) 1,(g.base 1).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
  have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))))) {2,3} 1 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r02⟩
    · exact Or.inr ⟨by decide,(g.sym 2 4 r01)⟩
    · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({2,3} : Finset I).card ≠ 4) h.1)
  obtain ⟨r10,r11,r12,_,_⟩ := tri1
  have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inr ⟨by decide,r10⟩
    · exact Or.inr ⟨by decide,r12⟩
    · exact Or.inr ⟨by decide,r02⟩)
  have tri2 := st2.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
  exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri2.2.2.2.1

set_option maxHeartbeats 6000000 in
theorem four00 (g : Cuts82 prev79 0 1) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 2 3 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 3 pair0 0⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inr ⟨by decide,(g.sym 3 4 r12)⟩
      · exact Or.inl ⟨by decide,g.see 3 2 (g.rev 2 3 pair0) 1,(g.base 1).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 2 (by decide) 3 (by decide) 0 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 2 4 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,g.see 4 2 (g.rev 2 4 pair0) 2,(g.base 2).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 4 pair0 0⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r12⟩
      · exact Or.inl ⟨by decide,g.see 4 2 (g.rev 2 4 pair0) 1,(g.base 1).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 2 (by decide) 4 (by decide) 0 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 3 4 pair0 0⟩
      · exact Or.inr ⟨by decide,(g.sym 2 3 r10)⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,g.see 4 3 (g.rev 3 4 pair0) 1,(g.base 1).1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 3 (by decide) 4 (by decide) 0 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 3).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))))) {2,3} 0 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r02⟩
    · exact Or.inr ⟨by decide,(g.sym 2 4 r01)⟩
    · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({2,3} : Finset I).card ≠ 4) h.1)
  obtain ⟨r10,r11,r12,_,_⟩ := tri1
  have st2 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {3} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r11⟩
    · exact Or.inr ⟨by decide,(g.sym 3 4 r02)⟩
    · exact Or.inr ⟨by decide,(g.sym 2 3 r00)⟩
    · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩)
  have tri2 := st2.resolve_left (fun h => (by decide : ({3} : Finset I).card ≠ 4) h.1)
  exact (by decide : ¬2 ≤ ({3} : Finset I).card) tri2.2.2.2.1

set_option maxHeartbeats 6000000 in
theorem four14 (g : Cuts82 (fun _ => 0) 4 1) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 0 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 0 2 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,2,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,2,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 4 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 0 3 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 4 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 2 3 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,2,3} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 2 3 0 pair0 (g.rev 0 2 pair1) (by decide)
    · have pr1 := g.rich 0 4 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 0 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 0 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inr ⟨by decide,r20⟩
        · exact Or.inr ⟨by decide,r21⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
    · exact g.unique 2 3 4 pair0 pair1 (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,2} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 2 (g.rev 2 3 pair0) 1⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,r21⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
  have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,3} 0 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inr ⟨by decide,r01⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 4 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)

set_option maxHeartbeats 6000000 in
theorem four13 (g : Cuts82 (fun _ => 0) 3 1) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 0 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 0 2 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,2,3} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,2,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,2} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,2} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 2 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 0 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,2} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,2} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 2 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 2 4 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,2,3} 0 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 2 4 0 pair0 (g.rev 0 2 pair1) (by decide)
    · have pr1 := g.rich 0 3 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 0 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 2 (g.rev 2 4 pair0) 2⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 0 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inr ⟨by decide,r20⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
    · exact g.unique 2 4 3 pair0 pair1 (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 2 (g.rev 2 4 pair0) 1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inr ⟨by decide,r21⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
  have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,2} 0 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inr ⟨by decide,r01⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,2} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 0 (by decide) 2 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 3 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)

set_option maxHeartbeats 6000000 in
theorem four12 (g : Cuts82 (fun _ => 0) 2 1) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 0 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 0 3 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,3} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 1 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 0 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 1 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2,3} 0 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · have pr1 := g.rich 0 2 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) {0,2,3} 0 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 4 pair0 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 3 (g.rev 3 4 pair0) 2⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,2,3} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 0 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inr ⟨by decide,r20⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
    · exact g.unique 4 3 0 (g.rev 3 4 pair0) (g.rev 0 4 pair1) (by decide)
    · exact g.unique 4 3 2 (g.rev 3 4 pair0) (g.rev 2 4 pair1) (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,2} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 4 pair0 1⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,r21⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({0} : Finset I).card) tri3.2.2.2.1
  have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1} 0 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inr ⟨by decide,r01⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 0 (by decide) 1 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)

set_option maxHeartbeats 6000000 in
theorem four11 (g : Cuts82 (fun _ => 0) 1 2) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 0 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 0 3 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,3} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 1 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 0 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 1 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,1,2,3} 0 1 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · have pr1 := g.rich 0 1 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) {1,2,3} 0 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 3 4 pair0 0⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 3 (g.rev 3 4 pair0) 2⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({1,2,3} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {1} 0 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inr ⟨by decide,r20⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri3.2.2.2.1
    · exact g.unique 4 3 0 (g.rev 3 4 pair0) (g.rev 0 4 pair1) (by decide)
    · exact g.unique 4 3 1 (g.rev 3 4 pair0) (g.rev 1 4 pair1) (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {1,2} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 3 4 pair0 0⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {1} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,r21⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri3.2.2.2.1
  have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1} 0 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inr ⟨by decide,r01⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 0 (by decide) 1 (by decide) (by decide) 0 (by decide) 0 (by decide) 1 2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)

set_option maxHeartbeats 6000000 in
theorem four24 (g : Cuts82 left78 4 0) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 1 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 1 2 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,2,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,pr0⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,2,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r21⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri4.2.2.2.1
  · have pr0 := g.rich 1 3 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,2,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inl ⟨by decide,g.see 1 3 pair0 1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 1 3 2 pair0 pair1 (by decide)
    · exact g.unique 1 3 4 pair0 pair1 (by decide)
    · have pr1 := g.rich 2 4 pair1
      have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 2 (g.rev 2 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,pr0⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 1 (g.rev 1 3 pair0) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 2 (g.rev 2 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,r30⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 4 pair1 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 1 (g.rev 1 3 pair0) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 2 (g.rev 2 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,(g.sym 1 2 r30)⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r50,r51,r52,_,_⟩ := tri5
      have st6 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r30⟩
        · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
        · exact Or.inr ⟨by decide,r40⟩
        · exact Or.inr ⟨by decide,r51⟩)
      have tri6 := st6.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri6.2.2.2.1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r21⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri4.2.2.2.1
  · have pr0 := g.rich 2 3 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {0,1,2,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩
      · exact Or.inl ⟨by decide,g.see 2 3 pair0 0,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,g.see 2 3 pair0 3,(g.base 3).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 2 3 1 pair0 (g.rev 1 2 pair1) (by decide)
    · have pr1 := g.rich 1 4 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 1 (g.rev 1 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 2 (g.rev 2 3 pair0) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 1 (g.rev 1 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,r30⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 3 pair0 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 2 (g.rev 2 3 pair0) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 1 (g.rev 1 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,(g.sym 1 2 r30)⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r50,r51,r52,_,_⟩ := tri5
      have st6 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r30⟩
        · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
        · exact Or.inr ⟨by decide,r40⟩
        · exact Or.inr ⟨by decide,r51⟩)
      have tri6 := st6.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri6.2.2.2.1
    · exact g.unique 2 3 4 pair0 pair1 (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r21⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri4.2.2.2.1
  have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,2,3} 1 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,2,3} : Finset I).card ≠ 4) h.1)
  obtain ⟨r10,r11,r12,_,_⟩ := tri1
  have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r01⟩
    · exact Or.inr ⟨by decide,r11⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩)
  have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
  obtain ⟨r20,r21,r22,_,_⟩ := tri2
  have st3 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r10⟩
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r20⟩
    · exact Or.inr ⟨by decide,r12⟩)
  have tri3 := st3.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
  exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri3.2.2.2.1

set_option maxHeartbeats 6000000 in
theorem four23 (g : Cuts82 left78 3 0) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 1 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 1 2 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 1 2 3 pair0 pair1 (by decide)
    · exact g.unique 1 2 4 pair0 pair1 (by decide)
    · have pr1 := g.rich 3 4 pair1
      have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 4 pair1 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 3 (g.rev 3 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,pr0⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 3 (g.rev 3 4 pair1) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 1 (g.rev 1 2 pair0) 2⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,r31⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 1 (g.rev 1 2 pair0) 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 4 pair1 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 1 2 pair0 2⟩
        · exact Or.inr ⟨by decide,r42⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r50,r51,r52,_,_⟩ := tri5
      have st6 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r40⟩
        · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
        · exact Or.inr ⟨by decide,r30⟩
        · exact Or.inr ⟨by decide,r51⟩)
      have tri6 := st6.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri6.2.2.2.1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 1 (g.rev 1 2 pair0) 0⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 1 2 pair0 1⟩
      · exact Or.inr ⟨by decide,r22⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,3} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,r21⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r40⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r41⟩
      · exact Or.inr ⟨by decide,r31⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri5.2.2.2.1
  · have pr0 := g.rich 1 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 1 (g.rev 1 4 pair0) 2⟩
      · exact Or.inr ⟨by decide,r20⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r31⟩
      · exact Or.inr ⟨by decide,r41⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri5.2.2.2.1
  · have pr0 := g.rich 2 4 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · have pr1 := g.rich 1 3 pair1
      have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 2 (g.rev 2 4 pair0) 2⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 2 (g.rev 2 4 pair0) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 4 pair0 2⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,r31⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 4 pair0 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 1 (g.rev 1 3 pair1) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 1 3 pair1 2⟩
        · exact Or.inr ⟨by decide,r42⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r50,r51,r52,_,_⟩ := tri5
      have st6 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r40⟩
        · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
        · exact Or.inr ⟨by decide,r30⟩
        · exact Or.inr ⟨by decide,r51⟩)
      have tri6 := st6.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri6.2.2.2.1
    · exact g.unique 4 2 1 (g.rev 2 4 pair0) (g.rev 1 4 pair1) (by decide)
    · exact g.unique 4 2 3 (g.rev 2 4 pair0) (g.rev 3 4 pair1) (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 2 (g.rev 2 4 pair0) 2⟩
      · exact Or.inr ⟨by decide,r10⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inr ⟨by decide,r22⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r31⟩
      · exact Or.inr ⟨by decide,r41⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri5.2.2.2.1
  have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2} 1 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inr ⟨by decide,r01⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
  obtain ⟨r10,r11,r12,_,_⟩ := tri1
  have st2 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {0,1,2} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inr ⟨by decide,r02⟩)
  have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
  obtain ⟨r20,r21,r22,_,_⟩ := tri2
  have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,3} 1 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inr ⟨by decide,r11⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
  have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
  obtain ⟨r30,r31,r32,_,_⟩ := tri3
  have st4 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r30⟩
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r31⟩
    · exact Or.inr ⟨by decide,r21⟩)
  have tri4 := st4.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
  exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri4.2.2.2.1

set_option maxHeartbeats 6000000 in
theorem four22 (g : Cuts82 left78 2 0) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 1 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 1 3 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 1 3 2 pair0 pair1 (by decide)
    · exact g.unique 1 3 4 pair0 pair1 (by decide)
    · have pr1 := g.rich 2 4 pair1
      have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 2 (g.rev 2 4 pair1) 2⟩
        · exact Or.inr ⟨by decide,pr0⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 1 (g.rev 1 3 pair0) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 4 pair1 2⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 2 (g.rev 2 4 pair1) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 4 pair1 2⟩
        · exact Or.inr ⟨by decide,r20⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 4 pair1 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 1 3 pair0 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,r32⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r50,r51,r52,_,_⟩ := tri5
      have st6 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r40⟩
        · exact Or.inr ⟨by decide,r41⟩
        · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
        · exact Or.inr ⟨by decide,r51⟩)
      have tri6 := st6.resolve_left (fun h => (by decide : ({2} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({2} : Finset I).card) tri6.2.2.2.1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,3} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r21⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 1 (g.rev 1 3 pair0) 1⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r40⟩
      · exact Or.inr ⟨by decide,r41⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r31⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({2} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({2} : Finset I).card) tri5.2.2.2.1
  · have pr0 := g.rich 1 4 pair0
    have st1 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 1 (g.rev 1 4 pair0) 2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r10⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r22⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inr ⟨by decide,r31⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r41⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({2} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({2} : Finset I).card) tri5.2.2.2.1
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2,3} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · have pr1 := g.rich 1 2 pair1
      have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 4 pair0 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 3 (g.rev 3 4 pair0) 2⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 3 (g.rev 3 4 pair0) 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 1 (g.rev 1 2 pair1) 2⟩
        · exact Or.inr ⟨by decide,r30⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 1 (g.rev 1 2 pair1) 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 1 2 pair1 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,r22⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r50,r51,r52,_,_⟩ := tri5
      have st6 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r40⟩
        · exact Or.inr ⟨by decide,r41⟩
        · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
        · exact Or.inr ⟨by decide,r51⟩)
      have tri6 := st6.resolve_left (fun h => (by decide : ({2} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({2} : Finset I).card) tri6.2.2.2.1
    · exact g.unique 4 3 1 (g.rev 3 4 pair0) (g.rev 1 4 pair1) (by decide)
    · exact g.unique 4 3 2 (g.rev 3 4 pair0) (g.rev 2 4 pair1) (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 3 (g.rev 3 4 pair0) 2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r20⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r12⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inr ⟨by decide,r31⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r41⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({2} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({2} : Finset I).card) tri5.2.2.2.1
  have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans (Equiv.refl (Fin 5))) ((Equiv.swap (1 : Fin 4) 2).trans (Equiv.refl (Fin 4))) {0,1,2} 1 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inr ⟨by decide,r01⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
  obtain ⟨r10,r11,r12,_,_⟩ := tri1
  have st2 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inr ⟨by decide,r12⟩)
  have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
  obtain ⟨r20,r21,r22,_,_⟩ := tri2
  have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,3} 1 2 3 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r11⟩
    · exact Or.inr ⟨by decide,r10⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
  have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
  obtain ⟨r30,r31,r32,_,_⟩ := tri3
  have st4 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {2} 1 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r30⟩
    · exact Or.inr ⟨by decide,r31⟩
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r21⟩)
  have tri4 := st4.resolve_left (fun h => (by decide : ({2} : Finset I).card ≠ 4) h.1)
  exact (by decide : ¬2 ≤ ({2} : Finset I).card) tri4.2.2.2.1

set_option maxHeartbeats 6000000 in
theorem four21 (g : Cuts82 left78 1 0) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 2 3 pair0
    have st1 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2,3} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,g.see 2 3 pair0 3,(g.base 3).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 3 2 1 (g.rev 2 3 pair0) (g.rev 1 3 pair1) (by decide)
    · have pr1 := g.rich 1 4 pair1
      have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,2} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 3 pair0 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 1 4 pair1 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
        · exact Or.inr ⟨by decide,r21⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 3 2 (g.rev 2 3 pair0) 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 1 4 pair1 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 3 pair0 2⟩
        · exact Or.inr ⟨by decide,r32⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r40,r41,r42,_,_⟩ := tri4
      have st5 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))))) (Equiv.refl (Fin 4)) {0,1,2} 1 2 3 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 4 1 (g.rev 1 4 pair1) 0⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,g.see 1 4 pair1 1⟩
        · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 3 pair0 2⟩
        · exact Or.inr ⟨by decide,(g.sym 3 4 r32)⟩)
      have tri5 := st5.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
      obtain ⟨r50,r51,r52,_,_⟩ := tri5
      have st6 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inr ⟨by decide,r50⟩
        · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
        · exact Or.inr ⟨by decide,r51⟩
        · exact Or.inr ⟨by decide,r42⟩)
      have tri6 := st6.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
      exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri6.2.2.2.1
    · exact g.unique 3 2 4 (g.rev 2 3 pair0) pair1 (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 3 2 (g.rev 2 3 pair0) 1⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 3 pair0 2⟩
      · exact Or.inr ⟨by decide,r22⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r30⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r32⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri4.2.2.2.1
  · have pr0 := g.rich 2 4 pair0
    have st1 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,1,2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r22⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 2 (g.rev 2 4 pair0) 1⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 2 4 pair0 2⟩
      · exact Or.inr ⟨by decide,(g.sym 3 4 r22)⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r40⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r41⟩
      · exact Or.inr ⟨by decide,r32⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri5.2.2.2.1
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,1,2} 1 2 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r11⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,r21⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r30,r31,r32,_,_⟩ := tri3
    have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 4).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,1,2} 1 2 3 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 2).1,g.see 4 3 (g.rev 3 4 pair0) 2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,(g.sym 3 4 r32)⟩)
    have tri4 := st4.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r40,r41,r42,_,_⟩ := tri4
    have st5 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inr ⟨by decide,r40⟩
      · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
      · exact Or.inr ⟨by decide,r41⟩
      · exact Or.inr ⟨by decide,r21⟩)
    have tri5 := st5.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
    exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri5.2.2.2.1
  have st1 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 1 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inr ⟨by decide,r01⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
  obtain ⟨r10,r11,r12,_,_⟩ := tri1
  have st2 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,1,2} 1 2 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inr ⟨by decide,r12⟩)
  have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
  obtain ⟨r20,r21,r22,_,_⟩ := tri2
  have st3 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 1).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {1} 1 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inr ⟨by decide,r20⟩
    · exact Or.inl ⟨by decide,(g.base 0).2,(g.base 0).1⟩
    · exact Or.inr ⟨by decide,r10⟩
    · exact Or.inr ⟨by decide,r22⟩)
  have tri3 := st3.resolve_left (fun h => (by decide : ({1} : Finset I).card ≠ 4) h.1)
  exact (by decide : ¬2 ≤ ({1} : Finset I).card) tri3.2.2.2.1

set_option maxHeartbeats 6000000 in
theorem four20 (g : Cuts82 left78 0 1) : False := by
  have st0 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,2,3} 2 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
    · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
    · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
    · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
  rcases st0 with ⟨_,pair0|pair0|pair0⟩|⟨r00,r01,r02,_,_⟩
  · have pr0 := g.rich 2 3 pair0
    have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4)))) {0,1,2,3} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩
      · exact Or.inl ⟨by decide,g.see 2 3 pair0 0,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,g.see 2 3 pair0 3,(g.base 3).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩)
    rcases st1 with ⟨_,pair1|pair1|pair1⟩|⟨r10,r11,r12,_,_⟩
    · exact g.unique 3 2 0 (g.rev 2 3 pair0) (g.rev 0 3 pair1) (by decide)
    · have pr1 := g.rich 0 4 pair1
      have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans (Equiv.refl (Fin 5))) (Equiv.refl (Fin 4)) {0,1,3} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
        · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
        · exact Or.inr ⟨by decide,pr1⟩
        · exact Or.inl ⟨by decide,(g.base 3).1,g.see 3 2 (g.rev 2 3 pair0) 3⟩)
      have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
      obtain ⟨r20,r21,r22,_,_⟩ := tri2
      have st3 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4)))) {0,1} 0 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,g.see 2 3 pair0 0,(g.base 0).1⟩
        · exact Or.inl ⟨by decide,g.see 2 3 pair0 3,(g.base 3).1⟩
        · exact Or.inr ⟨by decide,r20⟩
        · exact Or.inr ⟨by decide,pr1⟩)
      have tri3 := st3.resolve_left (fun h => (by decide : ({0,1} : Finset I).card ≠ 4) h.1)
      obtain ⟨r30,r31,r32,_,_⟩ := tri3
      have st4 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) (Equiv.refl (Fin 4)) {0,3} 2 3 4 (by decide) (by decide) (by
        apply each82
        · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 3 pair0 0⟩
        · exact Or.inr ⟨by decide,r30⟩
        · exact Or.inr ⟨by decide,r31⟩
        · exact Or.inl ⟨by decide,g.see 2 3 pair0 3,(g.base 3).1⟩)
      have tri4 := st4.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
      exact tri4.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 2 (by decide) 2 (by decide) 0 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
    · exact g.unique 3 2 4 (g.rev 2 3 pair0) pair1 (by decide)
    have st2 := g.step (Equiv.refl (Fin 5)) (Equiv.refl (Fin 4)) {0,1,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 3).1,(g.base 3).2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) (Equiv.refl (Fin 4)) {0,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 3 pair0 0⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,g.see 2 3 pair0 3,(g.base 3).1⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri3.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 2 (by decide) 2 (by decide) 0 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 2 4 pair0
    have st1 := g.step ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.refl (Fin 4))) {0,1,3} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,g.see 2 4 pair0 0,(g.base 0).1⟩
      · exact Or.inl ⟨by decide,g.see 2 4 pair0 3,(g.base 3).1⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,g.see 4 2 (g.rev 2 4 pair0) 1⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,1,3} : Finset I).card ≠ 4) h.1)
    obtain ⟨r20,r21,r22,_,_⟩ := tri2
    have st3 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.refl (Fin 5))))) (Equiv.refl (Fin 4)) {0,3} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 0).1,g.see 2 4 pair0 0⟩
      · exact Or.inr ⟨by decide,r20⟩
      · exact Or.inr ⟨by decide,r21⟩
      · exact Or.inl ⟨by decide,g.see 2 4 pair0 3,(g.base 3).1⟩)
    have tri3 := st3.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri3.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 2 (by decide) 2 (by decide) 0 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  · have pr0 := g.rich 3 4 pair0
    have st1 := g.step ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.refl (Fin 5)))) ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.refl (Fin 4)))) {0,1,2} 2 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 2).1,(g.base 2).2⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩
      · exact Or.inl ⟨by decide,(g.base 1).1,(g.base 1).2⟩
      · exact Or.inr ⟨by decide,pr0⟩)
    have tri1 := st1.resolve_left (fun h => (by decide : ({0,1,2} : Finset I).card ≠ 4) h.1)
    obtain ⟨r10,r11,r12,_,_⟩ := tri1
    have st2 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))))) {0,3} 0 3 4 (by decide) (by decide) (by
      apply each82
      · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩
      · exact Or.inr ⟨by decide,r10⟩
      · exact Or.inr ⟨by decide,r11⟩
      · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩)
    have tri2 := st2.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
    exact tri2.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 0 (by decide) 2 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)
  have st1 := g.step ((Equiv.swap (3 : Fin 5) 4).trans ((Equiv.swap (2 : Fin 5) 3).trans ((Equiv.swap (1 : Fin 5) 2).trans ((Equiv.swap (0 : Fin 5) 2).trans (Equiv.refl (Fin 5)))))) ((Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.refl (Fin 4))))) {0,3} 0 3 4 (by decide) (by decide) (by
    apply each82
    · exact Or.inl ⟨by decide,(g.base 1).2,(g.base 1).1⟩
    · exact Or.inr ⟨by decide,r00⟩
    · exact Or.inr ⟨by decide,r01⟩
    · exact Or.inl ⟨by decide,(g.base 0).1,(g.base 0).2⟩)
  have tri1 := st1.resolve_left (fun h => (by decide : ({0,3} : Finset I).card ≠ 4) h.1)
  exact tri1.2.2.2.2 0 (by decide) 3 (by decide) (by decide) 0 (by decide) 0 (by decide) 2 1 (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) (by decide)

end LKS.Round82
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
variable {L j : I → V}


theorem chooseFour82 (shape : shape79 L) {o : V} (ok : L=(fun _ => 0) → o ≠ 0) :
    ∃ x, (L=prev79 ∨ L=left78 ∨ (L=(fun _ => 0) ∧ x ≠ 0)) ∧ (Cuts82 L o x → False) := by
  rcases shape with rfl|rfl|rfl
  · fin_cases o
    · exact ⟨1,.inl rfl,four00⟩
    · exact ⟨0,.inl rfl,four01⟩
    · exact ⟨1,.inl rfl,four02⟩
    · exact ⟨0,.inl rfl,four03⟩
    · exact ⟨1,.inl rfl,four04⟩
  · fin_cases o
    · exact ⟨1,.inr (.inl rfl),four20⟩
    · exact ⟨0,.inr (.inl rfl),four21⟩
    · exact ⟨0,.inr (.inl rfl),four22⟩
    · exact ⟨0,.inr (.inl rfl),four23⟩
    · exact ⟨0,.inr (.inl rfl),four24⟩
  · fin_cases o
    · exact (ok rfl rfl).elim
    · exact ⟨2,.inr (.inr ⟨rfl,by decide⟩),four11⟩
    · exact ⟨1,.inr (.inr ⟨rfl,by decide⟩),four12⟩
    · exact ⟨1,.inr (.inr ⟨rfl,by decide⟩),four13⟩
    · exact ⟨1,.inr (.inr ⟨rfl,by decide⟩),four14⟩

theorem copyFour82 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    {p D} (shape : shape79 L) (h : DataParam79 9 T L p j D)
    {o : V} (ji : Injective j) (jo : ∀ i, j i ≠ o) (ok' : L=(fun _ => 0) → o ≠ 0) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨x,ok,win⟩ := chooseFour82 shape ok'
  have m : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card := by omega
  have gift : ∃ a : V → Fin N, Injective a ∧ (∀ t, a t ∈ high F k) ∧
      Joint70 F (high F k) (univ.image a) (fun _ : I => a x) (lists80 F (high F k) a L) := by
    rcases ok with e|e|⟨rfl,xe⟩
    · exact real80 mi rfl ka ac ht part m (.inl e) x
    · exact real80 mi rfl ka ac ht part m (.inr e) x
    · exact hub80 mi rfl ka ac ht part m x xe
  obtain ⟨a,ai,ah,g⟩ := gift
  obtain ⟨c,ci,ch,b,bi,bm,pack⟩ := quad82 mi rfl ka.ge a ai ah ji jo g win
  exact mi.1.2.2 (graftParam79 ht rfl L (fun s => Nat.le_of_lt_succ (depth79 shape s))
    p h.pi h.edges j D h.arms h.apart h.sep h.cover c b ci bi ch
    (fun s => mem_compl.mp (list80.mp (bm s)).1)
    (fun s => (list80.mp (bm s)).2) pack)
end LKS.Round82

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj] {A : Finset (Fin (k+1))}
variable {L j : I → V}


theorem central82 {p D} (h : DataParam79 9 T (fun _ => 0) p j D)
    {i l : I} (ne : i ≠ l) (ji : j i=0) (jl : j l=0) :
    6 ≤ T.degree (p (.inl 0)) := by
  let c := p (Sum.inl 0)
  let b (s : I) := p (Sum.inr s)
  have bi : Injective b := h.pi.comp Sum.inr_injective
  have card : (univ.image b).card=4 := by simp [card_image_of_injective _ bi,I]
  have sub : univ.image b ⊆ T.neighborFinset c := by
    apply image_subset_iff.mpr
    exact fun t _ => (T.mem_neighborFinset _ _).mpr ((h.edges _ _).mpr (Or.inl rfl))
  have extra (s) (e : j s=0) : ∃ w ∈ D s, w ∈ T.neighborFinset c ∧ w ∉ univ.image b := by
    have arm := h.arms s
    rw [e] at arm
    have sep := h.sep s
    obtain ⟨w,m,ed⟩ := arm.info.2.2.2
    refine ⟨w,m,(T.mem_neighborFinset _ _).mpr ed,?_⟩
    intro used
    obtain ⟨r,_,eq'⟩ := mem_image.mp used
    exact disjoint_left.mp sep (mem_image.mpr ⟨.inr r,mem_univ _,eq'⟩) m
  obtain ⟨u,ui,um,un⟩ := extra i ji
  obtain ⟨v,vl,vm,vn⟩ := extra l jl
  have uv : u ≠ v := fun e => disjoint_left.mp (h.apart i l ne) ui (e.symm ▸ vl)
  have sz := card_le_card (insert_subset um (insert_subset vm sub))
  rw [card_insert_of_notMem (by simp [uv,un]),card_insert_of_notMem vn,card,
    card_neighborFinset_eq_degree] at sz
  exact sz

set_option maxHeartbeats 2000000 in
theorem single82 (ka : k=18) (ht : T.IsTree)
    (leaves : (univ.filter fun i => T.degree i=1).card=6)
    {c : Fin (k+1)} (dc : 6 ≤ T.degree c) :
    ∀ i l, 3 ≤ T.degree i → 3 ≤ T.degree l → i=l := by
  have inst : Nontrivial (Fin (k+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  have s := T.sum_degrees_eq_twice_card_edges
  have e := ht.card_edgeFinset
  rw [Fintype.card_fin] at e
  have one (i) (hi : 3 ≤ T.degree i) : i=c := by
    by_contra ne
    have h (v) (_ : v ∈ (univ : Finset (Fin (k+1)))) :
        2 + (if c=v then 4 else 0) + (if i=v then 1 else 0) ≤
        T.degree v + (if T.degree v=1 then 1 else 0) := by
      obtain ⟨w,vw⟩ := ht.connected.preconnected.exists_adj_of_nontrivial v
      have hv := card_pos.mpr (show (T.neighborFinset v).Nonempty from ⟨w,(T.mem_neighborFinset _ _).mpr vw⟩)
      rw [card_neighborFinset_eq_degree] at hv
      by_cases cv : c=v
      · subst v; simp [ne,show T.degree c ≠ 1 by omega];omega
      by_cases iv : i=v
      · subst v; simp [cv,show T.degree i ≠ 1 by omega];omega
      simp [cv,iv];split <;> omega
    have v := sum_le_sum h
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      sum_ite_eq,mem_univ,if_true,sum_boole,Nat.cast_id,s] at v
    omega
  exact fun i l hi hl => (one i hi).trans (one l hl).symm

set_option maxHeartbeats 5000000 in
theorem reach82 (shape : shape79 L) {x : V} (valid : L=(fun _ => 0) → x ≠ 0)
    (sm : (univ.filter fun i => j i ≠ x).card ≤ 2)
    (sz : ((univ.filter fun i => j i ≠ x).image j).card=2) :
    Ready80 L j x ∨ Twist80 L j x := by
  let J := (univ.filter fun i => j i ≠ x).image j
  have xn : x ∉ J := by
    intro m
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    exact (mem_filter.mp hi).2 e
  obtain ⟨u,v,uv,eq⟩ : ∃ u v : V, u<v ∧ J={u,v} := by
    obtain ⟨u,v,h,e⟩ := card_eq_two.mp sz
    rcases lt_or_gt_of_ne h with t|t
    · exact ⟨u,v,t,e⟩
    exact ⟨v,u,t,e.trans (pair_comm ..)⟩
  have ready (h : ∃ p q, p ≠ q ∧ Reach80 L {u,v} p ∧ Reach80 L {u,v} q) : Ready80 L j x := by
    exact .inr ⟨sm,sz,show ∃ p q, p ≠ q ∧ Reach80 L J p ∧ Reach80 L J q by rw [eq];exact h⟩
  rw [eq] at xn
  simp only [mem_insert,mem_singleton,not_or] at xn
  rcases shape with rfl|rfl|rfl
  · fin_cases u <;> fin_cases v <;> try (exfalso; revert uv; decide)
    · exact .inl (ready ⟨0,1,by decide,⟨0,by decide⟩,⟨0,by decide⟩⟩)
    · exact .inl (ready ⟨1,3,by decide,⟨1,by decide⟩,⟨2,by decide⟩⟩)
    · exact .inl (ready ⟨1,2,by decide,⟨0,by decide⟩,⟨2,by decide⟩⟩)
    · exact .inl (ready ⟨1,3,by decide,⟨0,by decide⟩,⟨3,by decide⟩⟩)
    · exact .inl (ready ⟨0,1,by decide,⟨0,by decide⟩,⟨1,by decide⟩⟩)
    · exact .inl (ready ⟨0,2,by decide,⟨0,by decide⟩,⟨2,by decide⟩⟩)
    · exact .inl (ready ⟨0,2,by decide,⟨0,by decide⟩,⟨1,by decide⟩⟩)
    · exact .inl (ready ⟨1,2,by decide,⟨1,by decide⟩,⟨2,by decide⟩⟩)
    · exact .inl (ready ⟨1,3,by decide,⟨1,by decide⟩,⟨3,by decide⟩⟩)
    · exact .inl (ready ⟨2,3,by decide,⟨2,by decide⟩,⟨3,by decide⟩⟩)
  · fin_cases u <;> fin_cases v <;> try (exfalso; revert uv; decide)
    · exact .inl (ready ⟨0,1,by decide,⟨0,by decide⟩,⟨0,by decide⟩⟩)
    · exact .inl (ready ⟨1,0,by decide,⟨0,by decide⟩,⟨1,by decide⟩⟩)
    · exact .inl (ready ⟨1,2,by decide,⟨0,by decide⟩,⟨1,by decide⟩⟩)
    · exact .inl (ready ⟨1,2,by decide,⟨3,by decide⟩,⟨1,by decide⟩⟩)
    · exact .inl (ready ⟨0,4,by decide,⟨1,by decide⟩,⟨3,by decide⟩⟩)
    · exact .inl (ready ⟨0,4,by decide,⟨2,by decide⟩,⟨3,by decide⟩⟩)
    · exact .inl (ready ⟨0,1,by decide,⟨0,by decide⟩,⟨3,by decide⟩⟩)
    · exact .inr (sisters80 sm eq xn.1)
    · exact .inl (ready ⟨0,1,by decide,⟨1,by decide⟩,⟨3,by decide⟩⟩)
    · exact .inl (ready ⟨0,1,by decide,⟨2,by decide⟩,⟨3,by decide⟩⟩)
  · fin_cases u <;> fin_cases v <;> try (exfalso; revert uv; decide)
    · exact .inl (ready ⟨0,1,by decide,⟨0,by decide⟩,⟨0,by decide⟩⟩)
    · exact .inl (ready ⟨1,0,by decide,⟨0,by decide⟩,⟨1,by decide⟩⟩)
    · exact .inl (ready ⟨1,2,by decide,⟨0,by decide⟩,⟨1,by decide⟩⟩)
    · exact .inl (ready ⟨1,2,by decide,⟨0,by decide⟩,⟨1,by decide⟩⟩)
    · right
      have nz := valid rfl
      unfold Twist80
      dsimp only
      refine ⟨sm,sz,?_⟩
      change ∃ (σ : Equiv.Perm V) (π : Equiv.Perm I), σ x=x ∧ J.image σ ≠ J ∧ (∃ l ∈ J, l ∈ J.image σ) ∧ ∀ i l, l=0 ∨ l=i.succ → σ l ∈ J ∨ σ l=0 ∨ σ l=(π i).succ
      rw [eq]
      fin_cases x
      · exact (nz rfl).elim
      · exact (xn.1 rfl).elim
      · exact (xn.2 rfl).elim
      · exact ⟨Equiv.swap 1 4,Equiv.swap 0 3,by decide⟩
      · exact ⟨Equiv.swap 1 3,Equiv.swap 0 2,by decide⟩
    · right
      have nz := valid rfl
      unfold Twist80
      dsimp only
      refine ⟨sm,sz,?_⟩
      change ∃ (σ : Equiv.Perm V) (π : Equiv.Perm I), σ x=x ∧ J.image σ ≠ J ∧ (∃ l ∈ J, l ∈ J.image σ) ∧ ∀ i l, l=0 ∨ l=i.succ → σ l ∈ J ∨ σ l=0 ∨ σ l=(π i).succ
      rw [eq]
      fin_cases x
      · exact (nz rfl).elim
      · exact (xn.1 rfl).elim
      · exact ⟨Equiv.swap 1 4,Equiv.swap 0 3,by decide⟩
      · exact (xn.2 rfl).elim
      · exact ⟨Equiv.swap 1 2,Equiv.swap 0 1,by decide⟩
    · right
      have nz := valid rfl
      unfold Twist80
      dsimp only
      refine ⟨sm,sz,?_⟩
      change ∃ (σ : Equiv.Perm V) (π : Equiv.Perm I), σ x=x ∧ J.image σ ≠ J ∧ (∃ l ∈ J, l ∈ J.image σ) ∧ ∀ i l, l=0 ∨ l=i.succ → σ l ∈ J ∨ σ l=0 ∨ σ l=(π i).succ
      rw [eq]
      fin_cases x
      · exact (nz rfl).elim
      · exact (xn.1 rfl).elim
      · exact ⟨Equiv.swap 1 3,Equiv.swap 0 2,by decide⟩
      · exact ⟨Equiv.swap 1 2,Equiv.swap 0 1,by decide⟩
      · exact (xn.2 rfl).elim
    · right
      have nz := valid rfl
      unfold Twist80
      dsimp only
      refine ⟨sm,sz,?_⟩
      change ∃ (σ : Equiv.Perm V) (π : Equiv.Perm I), σ x=x ∧ J.image σ ≠ J ∧ (∃ l ∈ J, l ∈ J.image σ) ∧ ∀ i l, l=0 ∨ l=i.succ → σ l ∈ J ∨ σ l=0 ∨ σ l=(π i).succ
      rw [eq]
      fin_cases x
      · exact (nz rfl).elim
      · exact ⟨Equiv.swap 2 4,Equiv.swap 1 3,by decide⟩
      · exact (xn.1 rfl).elim
      · exact (xn.2 rfl).elim
      · exact ⟨Equiv.swap 2 1,Equiv.swap 1 0,by decide⟩
    · right
      have nz := valid rfl
      unfold Twist80
      dsimp only
      refine ⟨sm,sz,?_⟩
      change ∃ (σ : Equiv.Perm V) (π : Equiv.Perm I), σ x=x ∧ J.image σ ≠ J ∧ (∃ l ∈ J, l ∈ J.image σ) ∧ ∀ i l, l=0 ∨ l=i.succ → σ l ∈ J ∨ σ l=0 ∨ σ l=(π i).succ
      rw [eq]
      fin_cases x
      · exact (nz rfl).elim
      · exact ⟨Equiv.swap 2 3,Equiv.swap 1 2,by decide⟩
      · exact (xn.1 rfl).elim
      · exact ⟨Equiv.swap 2 1,Equiv.swap 1 0,by decide⟩
      · exact (xn.2 rfl).elim
    · right
      have nz := valid rfl
      unfold Twist80
      dsimp only
      refine ⟨sm,sz,?_⟩
      change ∃ (σ : Equiv.Perm V) (π : Equiv.Perm I), σ x=x ∧ J.image σ ≠ J ∧ (∃ l ∈ J, l ∈ J.image σ) ∧ ∀ i l, l=0 ∨ l=i.succ → σ l ∈ J ∨ σ l=0 ∨ σ l=(π i).succ
      rw [eq]
      fin_cases x
      · exact (nz rfl).elim
      · exact ⟨Equiv.swap 3 2,Equiv.swap 2 1,by decide⟩
      · exact ⟨Equiv.swap 3 1,Equiv.swap 2 0,by decide⟩
      · exact (xn.1 rfl).elim
      · exact (xn.2 rfl).elim

theorem ordered82 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    {p D} (shape : shape79 L) (h : DataParam79 9 T L p j D)
    {u v : V} (uv : u ≠ v) {i l : I} (ne : i ≠ l)
    (ji : j i=v) (jl : j l=v) (rest : ∀ s, s ≠ i → s ≠ l → j s=u) :
    Nonempty (T.Copy G) := by
  rcases lt_or_gt_of_ne uv with lt|lt
  · exact copyDouble82 hn med ka ac ht part many shape h lt ne ji jl rest
  have sz : (({i,l} : Finset I)ᶜ).card=2 := by simp [card_compl,ne,I]
  obtain ⟨r,s,rs,e⟩ := card_eq_two.mp sz
  have mm (t : I) : t ≠ i ∧ t ≠ l ↔ t=r ∨ t=s := by
    have b := Finset.ext_iff.mp e t
    simpa [not_or] using b
  have f (t) (m : t=r ∨ t=s) := rest t ((mm t).mpr m).1 ((mm t).mpr m).2
  apply copyDouble82 hn med ka ac ht part many shape h lt rs (f _ (.inl rfl)) (f _ (.inr rfl))
  intro t tr ts
  by_cases ti : t=i
  · rwa [ti]
  by_cases tl : t=l
  · rwa [tl]
  exact ((mm t).mp ⟨ti,tl⟩).elim (fun e' => (tr e').elim) (fun e' => (ts e').elim)

set_option maxHeartbeats 2000000 in
theorem residual82 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    (fail : ¬Nonempty (T.Copy G)) :
    (∀ i l, 3 ≤ T.degree i → 3 ≤ T.degree l → i=l) ∨
    ∃ p, ∃ j : I → V, ∃ D, DataParam79 9 T (fun _ => 0) p j D ∧ Injective j ∧
      (∀ s, j s ≠ 0) ∧ ∀ a : V → Fin n, Injective a → (∀ i, a i ∈ high G k) →
      ¬ Joint70 G (high G k) (univ.image a) (a ∘ j) (lists80 G (high G k) a (fun _ => 0)) := by
  obtain ⟨L,p,j,D,shape,h,no,deny⟩ := final80 hn med ka ac ht part two many fail
  by_cases ji : Injective j
  · have sub : ¬univ ⊆ univ.image j := by
      intro s
      have := card_le_card s
      simp [card_image_of_injective _ ji] at this
    obtain ⟨o,_,om⟩ := not_subset.mp sub
    have jo (s) : j s ≠ o := fun e => om (mem_image.mpr ⟨s,mem_univ _,e⟩)
    by_cases ok : L=(fun _ => 0) → o ≠ 0
    · exact (fail (copyFour82 hn med ka ac ht part many shape h ji jo ok)).elim
    push Not at ok
    rw [ok.1] at h deny
    exact .inr ⟨p,j,D,h,ji,ok.2 ▸ jo,deny⟩
  unfold Injective at ji
  push Not at ji
  obtain ⟨i,l,e,ne⟩ := ji
  by_cases ok : L=(fun _ => 0) → j l ≠ 0
  · exfalso
    obtain ⟨nr,nt⟩ := no (j l) ok
    let S := univ.filter fun t => j t ≠ j l
    have sub : S ⊆ ({i,l} : Finset _)ᶜ := by
      intro t m
      have d := (mem_filter.mp m).2
      simp only [mem_compl,mem_insert,mem_singleton,not_or]
      exact ⟨fun z => d (z.symm ▸ e),fun z => d (congrArg j z)⟩
    have sc : (({i,l} : Finset _)ᶜ).card=2 := by simp [card_compl,ne]
    have ss := card_le_card sub
    have sn : ¬ S.card ≤ 1 := fun z => nr (.inl z)
    have se := eq_of_subset_of_card_le sub (by omega)
    have m := card_image_le (s:=S) (f:=j)
    have pos := card_pos.mpr ((card_pos.mp (by omega : 0 < S.card)).image j)
    have neq : (S.image j).card ≠ 2 := by
      intro b
      exact (reach82 shape ok (by change S.card ≤ 2;omega) b).elim nr nt
    obtain ⟨u,ue⟩ := card_eq_one.mp (by omega : (S.image j).card=1)
    have uv : u ≠ j l := by
      obtain ⟨t,m',z⟩ := mem_image.mp (ue.symm ▸ mem_singleton_self u : u ∈ S.image j)
      exact fun l' => (mem_filter.mp m').2 (z.trans l')
    apply fail
    apply ordered82 hn med ka ac ht part many shape h uv ne e rfl
    intro s si sl
    have ms : s ∈ S := by rw [se];simp [si,sl]
    exact mem_singleton.mp (ue ▸ mem_image_of_mem j ms : j s ∈ ({u} : Finset _))
  push Not at ok
  rw [ok.1] at h
  have leaves : (univ.filter fun i => T.degree i=1).card=6 := by
    have upper : ¬ A.card ≤ (univ.filter fun i => T.degree i=1).card+2 :=
      fun z => fail (Old73LKS.Boundary.leavesPlus hn ht med part z)
    omega
  exact .inl (single82 ka ht leaves (central82 h ne (e.trans ok.2) ok.2))
end LKS.Round82

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B Y R : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))}
variable {x y z t w u v e : Fin n} {j : I → V}
def ban82 (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (j : I → V) :=
  ∀ a : V → Fin n, Injective a → (∀ i, a i ∈ H) →
    ¬Joint70 G H (univ.image a) (a ∘ j) (lists80 G H a (fun _ => 0))

omit [DecidableRel G.Adj] in
theorem perm82 {f : I → Fin n} (ji : Injective j) (jn : ∀ i, j i ≠ 0)
    (gift : Pack69 G H B f) (t : Fin n) :
    Pack69 G H B ((Fin.cons t f : V → Fin n) ∘ j) := by
  let p (i) := Fin.pred (j i) (jn i)
  have ps (i) : (p i).succ=j i := Fin.succ_pred ..
  have pi : Injective p := by
    intro i l e
    exact ji ((ps i).symm.trans ((congrArg Fin.succ e).trans (ps l)))
  obtain ⟨g,h,gi,hi,o⟩ := gift
  refine ⟨g ∘ p,h ∘ p,gi.comp pi,hi.comp pi,?_⟩
  intro i
  simp only [comp_apply,← ps i,Fin.cons_succ]
  exact o _
  
set_option maxHeartbeats 1000000 in
theorem close82 (ji : Injective j) (jn : ∀ i, j i ≠ 0) (ban : ban82 G H j)
    (ht : t ∈ H) (f b : I → Fin n) (fi : Injective f) (bi : Injective b)
    (fh : ∀ i, f i ∈ H) (ft : ∀ i, f i ≠ t)
    (sub : ∀ i, (b i ∈ B ∧ b i ∈ Hᶜ ∧ G.Adj (b i) t ∧ G.Adj (b i) (f i)) ∨ Rich82 G H t (f i))
    (tq : t ∈ Q) (fq : ∀ i, f i ∈ Q) (pack : Pack69 G H (Q ∪ B) f) : False := by
  let a : V → Fin n := Fin.cons t f
  have ai : Injective a := by
    intro i l e
    cases i using Fin.cases <;> cases l using Fin.cases <;> simp [a,ft,fun i => (ft i).symm,fi.eq_iff] at *
    assumption
  have ah (s) : a s ∈ H := by
    cases s using Fin.cases
    · exact ht
    · exact fh _
  have qs : univ.image a ⊆ Q := by
    apply image_subset_iff.mpr
    intro s _
    cases s using Fin.cases
    · exact tq
    · exact fq _
  have shrink : Pack69 G H (univ.image a ∪ B) f := by
    obtain ⟨g,h,gi,hi,o⟩ := pack
    have le : univ.image a ∪ B ⊆ Q ∪ B := union_subset_union_left qs
    refine ⟨g,h,gi,hi,fun i => ?_⟩
    obtain ⟨h1,h2,h3,h4,h5⟩ := o i
    exact ⟨h1,fun e => h2 (le e),h3,fun e => h4 (le e),h5⟩
  apply ban a ai ah
  apply fill80 (fun i _ m => ((list82 i).mp m).1) b bi _ (perm82 ji jn shrink t)
  intro i
  rcases sub i with h|h
  · exact .inl ⟨h.1,(list82 i).mpr h.2⟩
  right
  refine le_trans (by decide : Fintype.card I+4 ≤ 8) (h.trans (card_le_card ?_))
  intro s m
  obtain ⟨l,r⟩ := mem_inter.mp m
  exact (list82 i).mpr ⟨(zone69.mp l).2,(zone69.mp l).1.symm,(zone69.mp r).1.symm⟩

def vec82 (t x y z : Fin n) : I → Fin n := Fin.cons t (Fin.cons x (Fin.cons y (fun _ => z)))

theorem inj82 (tx : t ≠ x) (ty : t ≠ y) (tz : t ≠ z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Injective (vec82 t x y z) := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | rfl | exact (tx h).elim | exact (ty h).elim | exact (tz h).elim | exact (xy h).elim | exact (xz h).elim | exact (yz h).elim | exact (tx h.symm).elim | exact (ty h.symm).elim | exact (tz h.symm).elim | exact (xy h.symm).elim | exact (xz h.symm).elim | exact (yz h.symm).elim

theorem splitY82 (yc : 4 ≤ Y.card) :
    ∃ a b c d, a ∈ Y ∧ b ∈ Y ∧ c ∈ Y ∧ d ∈ Y ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a,am⟩ := card_pos.mp (by omega : 0 < Y.card)
  have ca := card_erase_of_mem am
  obtain ⟨b,bm⟩ := card_pos.mp (by omega : 0 < (Y.erase a).card)
  have cb := card_erase_of_mem bm
  obtain ⟨c,cm⟩ := card_pos.mp (by omega : 0 < ((Y.erase a).erase b).card)
  have cc := card_erase_of_mem cm
  obtain ⟨d,dm⟩ := card_pos.mp (by omega : 0 < (((Y.erase a).erase b).erase c).card)
  simp only [mem_erase] at bm cm dm
  exact ⟨a,b,c,d,am,bm.2,cm.2.2,dm.2.2.2,bm.1.symm,cm.2.1.symm,dm.2.2.1.symm,
    cm.1.symm,dm.2.1.symm,dm.1.symm⟩

set_option maxHeartbeats 3500000 in
theorem rotate82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (ji : Injective j) (jn : ∀ i, j i ≠ 0) (ban : ban82 G H j)
    (rc : R.card=7) (yc : 4 ≤ Y.card) (tr : t ∈ R) (tn : t ∉ Y)
    (data : ∀ i ∈ Y, ∃ D : Finset (Fin n), D.card ≤ 3 ∧ D ⊆ Hᶜ ∧
      (∀ e ∈ D, G.Adj e t) ∧ Cage80 G H R D {i})
    (el : e ∈ Hᶜ) (et : G.Adj e t) (avoid : ∀ i ∈ Y, ¬G.Adj e i)
    (wide : 5 ≤ (zone62 G H e).card) : False := by
  obtain ⟨size,tc,_,all⟩ := fourLeaves81 mi eq hk rc yc (fun i m => by
    obtain ⟨D,dc,_,_,a⟩ := data i m
    exact ⟨D,dc,a⟩)
  have yr : Y ⊆ R := by
    intro i m
    obtain ⟨D,_,_,_,a⟩ := data i m
    exact (mem_filter.mp (a.shut (mem_singleton_self _))).1
  obtain ⟨a,b,c,d,am,bm,cm,dm,ab,ac,ad,bc,bd,cd⟩ := splitY82 yc
  obtain ⟨U,uc,ul,ut,cg⟩ := data a am
  have rh := cg.subHigh
  have th := rh tr
  have h (i) (m : i ∈ Y) := rh (yr m)
  let Q := insert t Y
  have qs : Q ⊆ R := insert_subset tr yr
  have qc : Q.card=5 := by rw [show Q=insert t Y from rfl,card_insert_of_notMem tn,size]
  have zs : (R \ Q).card=2 := by rw [card_sdiff_of_subset qs,rc,qc]
  obtain ⟨u,v,uv,zs'⟩ := card_eq_two.mp zs
  have um := mem_sdiff.mp (show u ∈ R \ Q by rw [zs'];simp)
  have vm := mem_sdiff.mp (show v ∈ R \ Q by rw [zs'];simp)
  have full (i) (m : i ∈ Y) (D : Finset (Fin n)) (dc : D.card ≤ 3)
      (box : Cage80 G H R D {i}) : D.card=3 := by
    have l := (box.degree eq (mem_singleton_self _)).1
    rw [(all i m D dc box).2.2] at l
    have s := card_union_le D (trap70 G H R)
    omega
  have rich (i) (m : i ∈ Y) : Rich82 G H a i := by
    obtain ⟨D,dc,_,_,box⟩ := data i m
    unfold Rich82
    rw [(all i m D dc box).2.2,(all a am U uc cg).2.2]
    exact (by omega : 8 ≤ (trap70 G H R).card).trans
      (card_le_card (subset_inter subset_union_right subset_union_right))
  have us := full a am U uc cg
  obtain ⟨g,gu⟩ := card_pos.mp (by omega : 0 < U.card)
  have ga := (zone69.mp (show g ∈ zone62 G Hᶜ a by
    rw [(all a am U uc cg).2.2];exact mem_union_left _ gu)).1
  have gl := mem_compl.mp (ul gu)
  obtain ⟨D,dc,dl,_,box⟩ := data b bm
  have ds := full b bm D dc box
  obtain ⟨l,lm,lg⟩ := not_subset.mp (show ¬D ⊆ {g} by
    intro inc
    have h' := card_le_card inc
    simp [ds] at h')
  have lb := (zone69.mp (show l ∈ zone62 G Hᶜ b by
    rw [(all b bm D dc box).2.2];exact mem_union_left _ lm)).1
  obtain ⟨s,ls,sr⟩ := not_subset.mp (show ¬zone62 G H l ⊆ R from
    fun inc => disjoint_left.mp (all b bm D dc box).1 lm (mem_filter.mpr ⟨dl lm,inc⟩))
  have sh := (zone69.mp ls).2
  have lim : (R \ Y).card=3 := by rw [card_sdiff_of_subset yr,rc,size]
  have ex : ¬zone62 G H e ⊆ insert s (R \ Y) := by
    intro sub
    have h' := card_le_card sub
    have h'' := card_insert_le s (R \ Y)
    omega
  obtain ⟨r,er,ro⟩ := not_subset.mp ex
  simp only [mem_insert,not_or] at ro
  have rs := ro.1
  have rr : r ∉ R := fun m => ro.2
    (mem_sdiff.mpr ⟨m,fun ym => avoid _ ym (zone69.mp er).1⟩)
  have direct (i) (m : i ∈ Y) (z) (zm : z ∈ R) (zo : z ∉ Q) : G.Adj i z := by
    obtain ⟨B,sz,_,_,cc⟩ := data i m
    rw [← (all i m B sz cc).2.1] at zm
    exact (zone69.mp ((mem_insert.mp zm).resolve_left (fun l' => zo (l'.symm ▸ mem_insert_of_mem m)))).1
  have nt (i) (m : i ∈ Y) : t ≠ i := fun z => tn (z.symm ▸ m)
  have gn (i) (m : i ∈ Y) : g ≠ i := fun z => gl (z.symm ▸ h i m)
  have sn (i) (m : i ∈ R) : s ≠ i := fun z => sr (z.symm ▸ m)
  have rn (i) (m : i ∈ R) : r ≠ i := fun z => rr (z.symm ▸ m)
  have low (i) (il : i ∈ Hᶜ) (y) (yh : y ∈ H) : i ≠ y :=
    fun z => mem_compl.mp il (z.symm ▸ yh)
  have eg : e ≠ g := fun z => avoid a am (z.symm ▸ ga.symm)
  have le : l ≠ e := fun z => avoid b bm (z ▸ lb.symm)
  have free (i) (io : i ∉ Q) (ih : i ∈ H) : i ∉ Q ∪ ({g} : Finset _) := by
    simp [io,(low g (ul gu) i ih).symm]
  have nq (i) (il : i ∈ Hᶜ) (ng : i ≠ g) : i ∉ Q ∪ ({g} : Finset _) := by
    simp [ng,show i ∉ Q from fun m => mem_compl.mp il (rh (qs m))]
  have uf := free u um.2 (rh um.1)
  have vf := free v vm.2 (rh vm.1)
  have pack : Pack69 G H (Q ∪ {g}) (vec82 t b c d) := by
    refine ⟨vec82 e l u v,vec82 r s u v,inj82 le.symm (low _ el _ (rh um.1))
      (low _ el _ (rh vm.1)) (low _ (dl lm) _ (rh um.1)) (low _ (dl lm) _ (rh vm.1)) uv,
      inj82 rs (rn _ um.1) (rn _ vm.1) (sn _ um.1) (sn _ vm.1) uv,?_⟩
    intro i
    fin_cases i
    · exact ⟨et.symm,nq _ el eg,(zone69.mp er).2,free _ (fun m => rr (qs m)) (zone69.mp er).2,
        .inr ⟨mem_compl.mp el,(zone69.mp er).1⟩⟩
    · exact ⟨lb,nq l (dl lm) (by simpa using lg),sh,free _ (fun m => sr (qs m)) sh,
        .inr ⟨mem_compl.mp (dl lm),(zone69.mp ls).1⟩⟩
    · exact ⟨direct c cm u um.1 um.2,uf,rh um.1,uf,.inl rfl⟩
    · exact ⟨direct d dm v vm.1 vm.2,vf,rh vm.1,vf,.inl rfl⟩
  apply close82 ji jn ban (h a am) (vec82 t b c d) (vec82 g b c d)
    (inj82 (nt b bm) (nt c cm) (nt d dm) bc bd cd)
    (inj82 (gn b bm) (gn c cm) (gn d dm) bc bd cd) _ _ _ (mem_insert_of_mem am) _ pack
  · intro i
    fin_cases i
    · exact th
    · exact h b bm
    · exact h c cm
    · exact h d dm
  · intro i
    fin_cases i
    · exact nt _ am
    · exact ab.symm
    · exact ac.symm
    · exact ad.symm
  · intro i
    fin_cases i
    · exact .inl ⟨mem_singleton_self _,ul gu,ga.symm,ut g gu⟩
    · exact .inr (rich b bm)
    · exact .inr (rich c cm)
    · exact .inr (rich d dm)
  · intro i
    fin_cases i
    · exact mem_insert_self ..
    · exact mem_insert_of_mem bm
    · exact mem_insert_of_mem cm
    · exact mem_insert_of_mem dm
end LKS.Round82

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem leaves82 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    (fail : ¬Nonempty (T.Copy G)) :
    ∃ p, ∃ j : I → V, ∃ D, DataParam79 9 T (fun _ => 0) p j D ∧ Injective j ∧
      (∀ s, j s ≠ 0) ∧ ∀ a : V → Fin n, Injective a → (∀ i, a i ∈ high G k) →
      ¬ Joint70 G (high G k) (univ.image a) (a ∘ j) (lists80 G (high G k) a (fun _ => 0)) := by
  refine (residual82 hn med ka ac ht part two many fail).resolve_left fun h => fail ?_
  have bal : Aᶜ.card=A.card+1 := by rw [card_compl,Fintype.card_fin];omega
  exact Alt82.LKS.Spider.spider53 hn ht part two bal med (by omega) h
end LKS.Round82

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B Y R : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))}
variable {x y z t w u v e a b c d r : Fin n} {j : I → V} {W : Finset (Fin n)}

def Seal82 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t x : Fin n)
    (Y : Finset (Fin n)) :=
    ∃ R : Finset (Fin n), R.card=7 ∧ t ∈ R ∧ ∀ i ∈ Y, ∃ D : Finset (Fin n),
    D.card ≤ 3 ∧ D ⊆ Hᶜ ∧ (∀ e ∈ D, G.Adj e t) ∧ Cage80 G H R D {i} ∧
    ∀ e ∈ zone62 G Hᶜ i, G.Adj e t → e ∈ D ∧ ¬ G.Adj e x

set_option maxHeartbeats 3000000 in
theorem family82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (ji : Injective j) (jn : ∀ i, j i ≠ 0) (ban : ban82 G H j)
    (ws : W ⊆ H) (s : Seed79 G H W t x r a b c d)
    (ex : e ∈ row G Hᶜ W x) (et : e ∈ row G Hᶜ W t)
    (lock : ∀ P : Hub78 G H W, P.a 0=t → P.a 1=x →
      Seal82 G H t x {P.a 2,P.a 3,P.a 4}) : False := by
  obtain ⟨tx,tr,xr⟩ := s.ne
  have gen (y) (ym : y ∈ W) (yc : c ∈ row G Hᶜ W y)
      (ty : t ≠ y) (xy : x ≠ y) (ry : r ≠ y) :
      ∃ z, Seal82 G H t x {r,y,z} := by
    obtain ⟨z,zm,zd,zo⟩ := fresh78 s.td (upper77 t x r y)
    simp only [mem_insert,mem_singleton,not_or] at zo
    obtain ⟨P,pt,px,pr,py,pz⟩ := plant79 s.mt s.mx s.mr ym zm s.ba s.bb
      (bridgeRow79 s.tc yc) (bridgeRow79 s.td zd) (by grind) s.diff
    exact ⟨z,by simpa only [pr,py,pz] using lock P pt px⟩
  obtain ⟨v,vm,vc,vo⟩ := fresh78 s.tc ((three78 t x r).trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at vo
  obtain ⟨u,R,rc,tm,data⟩ := gen v vm vc (by grind) (by grind) (by grind)
  obtain ⟨B,bc,_,_,br,no⟩ := data r (by simp)
  obtain ⟨_,_,_,_,_,nv⟩ := data v (by simp)
  have col := bridgeRow79 s.tc vc
  have cx := (nv c (zone69.mpr ⟨col.2.2.symm,mem_compl.mpr col.1⟩) col.2.1).2
  let Y := insert r ((G.neighborFinset c ∩ W).erase t)
  have yc : 4 ≤ Y.card := by
    have cnt := (incident77 s.tc).2.2
    change 5 ≤ (G.neighborFinset c ∩ W).card at cnt
    have ct : t ∈ G.neighborFinset c ∩ W := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr col.2.1,s.mt⟩
    have sz := card_le_card (subset_insert r ((G.neighborFinset c ∩ W).erase t))
    rw [card_erase_of_mem ct] at sz
    exact le_trans (by omega) sz
  have tn : t ∉ Y := by simp [Y,tr]
  have avoid : ∀ i ∈ Y, ∃ D : Finset (Fin n), D.card ≤ 3 ∧ D ⊆ Hᶜ ∧
      (∀ l ∈ D, G.Adj l t) ∧ Cage80 G H R D {i} ∧ ¬G.Adj e i := by
    intro i im
    have m : ∃ z w, Seal82 G H t x {r,z,w} ∧ i ∈ ({r,z,w} : Finset _) := by
      rcases mem_insert.mp im with l|l
      · exact ⟨v,u,⟨R,rc,tm,data⟩,by simp [l]⟩
      obtain ⟨it,ic⟩ := mem_erase.mp l
      by_cases ir : i=r
      · exact ⟨v,u,⟨R,rc,tm,data⟩,by simp [ir]⟩
      have xi : x ≠ i := fun l' => cx (l'.symm ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ic).1)
      have rowi := back77 (incident77 s.tc).2.1 ic
      obtain ⟨w,h⟩ := gen i (mem_inter.mp ic).2 rowi it.symm xi (Ne.symm ir)
      exact ⟨i,w,h,by simp⟩
    obtain ⟨z,w,⟨S,sc,ts,ds⟩,im'⟩ := m
    obtain ⟨_,_,_,att,cr,_⟩ := ds r (by simp)
    have rs := jointBox81 mi eq hk rc sc tm ts bc br cr att (fun l lm adj => (no l lm adj).1)
    subst S
    obtain ⟨D,dc,dl,dt,box,n⟩ := ds i im'
    have link := bridgeRow79 et ex
    exact ⟨D,dc,dl,dt,box,fun l => (n e (zone69.mpr ⟨l.symm,mem_compl.mpr link.1⟩) link.2.1).2 link.2.2⟩
  have link := bridgeRow79 et ex
  refine rotate82 mi eq hk ji jn ban rc yc tm tn ?_ (mem_compl.mpr link.1) link.2.1 ?_ ?_
  · intro i m
    obtain ⟨D,dc,dl,dt,box,_⟩ := avoid i m
    exact ⟨D,dc,dl,dt,box⟩
  · intro i m
    obtain ⟨_,_,_,_,_,n⟩ := avoid i m
    exact n
  exact (incident77 et).2.2.trans (card_le_card (inter_subset_inter (Subset.refl _) ws))
end LKS.Round82
open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H Q B Y R : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))}
variable {x y z t w u v e a b c d r : Fin n} {j : I → V} {W : Finset (Fin n)}

structure Env82 (T : SimpleGraph (Fin (k+1))) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H Q : Finset (Fin n)) (j : I → V) : Prop where
  mi : Reduced75 T G
  eq : H=high G k
  hk : 18 ≤ k
  qh : Q ⊆ H
  qc : Q.card=5
  ji : Injective j
  jn : ∀ i, j i ≠ 0
  ban : ban82 G H j

structure Pose82 (Q : Finset (Fin n)) (t x y z w : Fin n) : Prop where
  tm : t ∈ Q
  xm : x ∈ Q
  ym : y ∈ Q
  zm : z ∈ Q
  wm : w ∈ Q
  nd : t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ t ≠ w ∧ x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

theorem Pose82.rotate (h : Pose82 Q t x y z w) : Pose82 Q t x z w y :=
  ⟨h.tm,h.xm,h.zm,h.wm,h.ym,by have := h.nd;grind⟩
theorem Pose82.turn (h : Pose82 Q t x y z w) : Pose82 Q y x t z w :=
  ⟨h.ym,h.xm,h.tm,h.zm,h.wm,by have := h.nd;grind⟩
theorem Pose82.spin (h : Pose82 Q t x y z w) : Pose82 Q z x t y w :=
  ⟨h.zm,h.xm,h.tm,h.ym,h.wm,by have := h.nd;grind⟩

theorem Pose82.inj (h : Pose82 Q t x y z w) : Injective (vec82 x y z w) := by
  obtain ⟨_,_,_,_,a',b',c',d',e',f'⟩ := h.nd
  exact inj82 a' b' c' d' e' f'
theorem Pose82.q (h : Pose82 Q t x y z w) (i) : vec82 x y z w i ∈ Q := by
  fin_cases i
  · exact h.xm
  · exact h.ym
  · exact h.zm
  · exact h.wm
theorem Pose82.out (h : Pose82 Q t x y z w) (i) : vec82 x y z w i ≠ t := by
  obtain ⟨tx,ty,tz,tw,_⟩ := h.nd
  fin_cases i
  · exact tx.symm
  · exact ty.symm
  · exact tz.symm
  · exact tw.symm

def Usable82 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H B : Finset (Fin n)) (t x a : Fin n) :=
  (a ∈ B ∧ a ∈ Hᶜ ∧ G.Adj a t ∧ G.Adj a x) ∨ Rich82 G H t x

theorem deny82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (bi : Injective (vec82 a b c d))
    (ax : Usable82 G H B t x a) (by' : Usable82 G H B t y b)
    (cz : Usable82 G H B t z c) (dw : Usable82 G H B t w d) :
    ¬ Pack69 G H (Q ∪ B) (vec82 x y z w) := by
  intro pack
  apply close82 h.ji h.jn h.ban (h.qh p.tm) _ _ p.inj bi (fun i => h.qh (p.q i)) p.out _ p.tm p.q pack
  intro i
  fin_cases i
  · exact ax
  · exact by'
  · exact cz
  · exact dw

theorem Pose82.owners (p : Pose82 Q t x y z w) :
    ({y,z,w} : Finset _).card=3 ∧
    ∀ i, vec82 x y z w i ≠ x → vec82 x y z w i ∈ ({y,z,w} : Finset _) := by
  obtain ⟨_,_,_,_,_,_,_,yz,yw,zw⟩ := p.nd
  refine ⟨by simp [yz,yw,zw],?_⟩
  intro i f
  fin_cases i
  · exact (f rfl).elim
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_insert_self ..)
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))

theorem lowNe82 (h : Q ⊆ H) (l : a ∈ Hᶜ) (m : x ∈ Q) : a ≠ x :=
  fun e' => mem_compl.mp l (e'.symm ▸ h m)

theorem one82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (al : a ∈ Hᶜ) (at' : G.Adj a t) (ax : G.Adj a x)
    (gift : Pack69 G H (Q ∪ {a}) (fun _ : I => x))
    (ty : Rich82 G H t y) (tz : Rich82 G H t z) (tw : Rich82 G H t w) : False := by
  obtain ⟨_,_,_,_,_,_,_,yz,yw,zw⟩ := p.nd
  have no := deny82 h p (inj82 (lowNe82 h.qh al p.ym) (lowNe82 h.qh al p.zm)
    (lowNe82 h.qh al p.wm) yz yw zw)
    (B:={a}) (.inl ⟨mem_singleton_self _,al,at',ax⟩) (.inr ty) (.inr tz) (.inr tw)
  rcases cut82 h.mi h.eq h.hk h.qh h.qc (singleton_subset_iff.mpr al) (by simp) p.inj p.q
    p.owners.1 p.owners.2 gift no with ⟨e',_⟩|⟨_,e',_⟩ <;> simp at e'

theorem symmetric82 (h : Rich82 G H x y) : Rich82 G H y x := by
  unfold Rich82 at *
  rwa [inter_comm]

theorem two82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (al : a ∈ Hᶜ) (at' : G.Adj a t) (ax : G.Adj a x)
    (bl : b ∈ Hᶜ) (bt : G.Adj b t) (by' : G.Adj b y) (ab : a ≠ b)
    (gift : Pack69 G H (Q ∪ {a,b}) (fun _ : I => x))
    (tz : Rich82 G H t z) (tw : Rich82 G H t w) : False := by
  have le : ({a,b} : Finset _) ⊆ Hᶜ := insert_subset al (singleton_subset_iff.mpr bl)
  have no := deny82 h p (inj82 ab (lowNe82 h.qh al p.zm) (lowNe82 h.qh al p.wm)
    (lowNe82 h.qh bl p.zm) (lowNe82 h.qh bl p.wm) (by have := p.nd;grind))
    (B:={a,b}) (.inl ⟨by simp,al,at',ax⟩) (.inl ⟨by simp,bl,bt,by'⟩) (.inr tz) (.inr tw)
  have sz : ({a,b} : Finset _).card=2 := by simp [ab]
  rcases cut82 h.mi h.eq h.hk h.qh h.qc le (by omega) p.inj p.q p.owners.1 p.owners.2 gift no with
    ⟨e',_⟩|⟨rich,_,ex⟩
  · omega
  obtain ⟨_,_,_,all,_⟩ := ex sz
  have za := (zone69.mp (show a ∈ zone62 G Hᶜ z by rw [all _ (by simp)];simp)).1
  exact one82 h p.spin al za.symm ax (narrow82 (by simp) gift) (symmetric82 tz)
    (rich _ (by simp) _ (by simp)) (rich _ (by simp) _ (by simp))

structure Rays82 (G : SimpleGraph (Fin n)) (H Q B : Finset (Fin n)) (t x y z w a b c d : Fin n) : Prop where
  size : B.card=4
  low : B ⊆ Hᶜ
  am : a ∈ B
  bm : b ∈ B
  cm : c ∈ B
  dm : d ∈ B
  diff : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  ax : G.Adj a x
  by' : G.Adj b y
  cz : G.Adj c z
  dw : G.Adj d w
  mid : ∀ e ∈ B, G.Adj e t
  gift : Pack69 G H (Q ∪ B) (fun _ : I => x)

omit [DecidableRel G.Adj] in
theorem Rays82.rot (s : Rays82 G H Q B t x y z w a b c d) : Rays82 G H Q B t x z w y a c d b :=
  ⟨s.size,s.low,s.am,s.cm,s.dm,s.bm,by have := s.diff;grind,s.ax,s.cz,s.dw,s.by',s.mid,s.gift⟩

theorem Rays82.no (s : Rays82 G H Q B t x y z w a b c d)
    (h : Env82 T G H Q j) (p : Pose82 Q t x y z w) :
    ¬Pack69 G H (Q ∪ B) (vec82 x y z w) := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := s.diff
  exact deny82 h p (inj82 ab ac ad bc bd cd)
    (.inl ⟨s.am,s.low s.am,s.mid _ s.am,s.ax⟩)
    (.inl ⟨s.bm,s.low s.bm,s.mid _ s.bm,s.by'⟩)
    (.inl ⟨s.cm,s.low s.cm,s.mid _ s.cm,s.cz⟩)
    (.inl ⟨s.dm,s.low s.dm,s.mid _ s.dm,s.dw⟩)

theorem pair82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (s : Rays82 G H Q B t x y z w a b c d)
    (duo : Duo80 G H Q B Y) (uy : y ∈ Y) (uz : z ∈ Y) : False := by
  obtain ⟨R,_,_,_,_,tc,_,all⟩ := duo.box
  have see (i) (m : i ∈ Y) (g) (l : g ∈ B) : G.Adj g i :=
    (zone69.mp (show g ∈ zone62 G Hᶜ i by rw [(all _ m).2];exact mem_union_left _ l)).1.symm
  have yz : Rich82 G H y z := by
    unfold Rich82
    rw [(all _ uy).2,(all _ uz).2,inter_self]
    exact le_trans (by omega : 8 ≤ (trap70 G H R).card) (card_le_card subset_union_right)
  let S := B.erase c
  have sub : S ⊆ B := erase_subset ..
  have sc : S.card=3 := by rw [show S=B.erase c from rfl,card_erase_of_mem s.cm,s.size]
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := s.diff
  have inj := inj82 ab (lowNe82 h.qh (s.low s.am) p.zm) ad
    (lowNe82 h.qh (s.low s.bm) p.zm) bd (lowNe82 h.qh (s.low s.dm) p.zm).symm
  have no := deny82 h p.turn inj (B:=S)
    (.inl ⟨mem_erase.mpr ⟨ac,s.am⟩,s.low s.am,see _ uy _ s.am,s.ax⟩)
    (.inl ⟨mem_erase.mpr ⟨bc,s.bm⟩,s.low s.bm,s.by',s.mid _ s.bm⟩) (.inr yz)
    (.inl ⟨mem_erase.mpr ⟨cd.symm,s.dm⟩,s.low s.dm,see _ uy _ s.dm,s.dw⟩)
  rcases cut82 h.mi h.eq h.hk h.qh h.qc (sub.trans s.low) (by omega)
    p.turn.inj p.turn.q p.turn.owners.1 p.turn.owners.2 (narrow82 sub s.gift) no with
    ⟨e',_⟩|⟨rich,_⟩
  · omega
  exact one82 h p.spin (s.low s.am) (see _ uz _ s.am) s.ax
    (narrow82 (singleton_subset_iff.mpr s.am) s.gift) (rich _ (by simp) _ (by simp))
    (symmetric82 yz) (rich _ (by simp) _ (by simp))

theorem allRich82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (s : Rays82 G H Q B t x y z w a b c d) :
    ∀ u ∈ ({y,z,w} : Finset _), ∀ v ∈ ({y,z,w} : Finset _), Rich82 G H u v := by
  rcases cut82 h.mi h.eq h.hk h.qh h.qc s.low s.size.le p.inj p.q
    p.owners.1 p.owners.2 s.gift (s.no h p) with ⟨_,U,us,duo⟩|⟨rich,_⟩
  · exfalso
    have sz := duo.size
    have m : y ∈ U ∧ z ∈ U ∨ z ∈ U ∧ w ∈ U ∨ w ∈ U ∧ y ∈ U := by
      by_contra no
      have l : U.card ≤ 1 := card_le_one.mpr fun a' am b' bm => by
        have f := us am
        have g := us bm
        simp only [mem_insert,mem_singleton] at f g
        grind
      omega
    rcases m with ⟨u',v'⟩|⟨u',v'⟩|⟨u',v'⟩
    · exact pair82 h p s duo u' v'
    · exact pair82 h p.rotate s.rot duo u' v'
    · exact pair82 h p.rotate.rotate s.rot.rot duo u' v'
  exact rich

theorem free82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (s : Rays82 G H Q B t x y z w a b c d)
    (ul : u ∈ Hᶜ) (ux : G.Adj u x) (uy : G.Adj u y)
    (vm : v ∈ B) (vy : G.Adj v y) (uv : u ≠ v)
    (gift : Pack69 G H (Q ∪ {u,v}) (fun _ : I => x)) : False := by
  have rich := allRich82 h p s
  exact two82 h p.turn ul uy ux (s.low vm) vy (s.mid _ vm) uv gift
    (rich _ (by simp) _ (by simp)) (rich _ (by simp) _ (by simp))

theorem Rays82.avoid (s : Rays82 G H Q B t x y z w a b c d)
    (h : Env82 T G H Q j) (p : Pose82 Q t x y z w) : ¬G.Adj a y :=
  fun ay => free82 h p s (s.low s.am) s.ax ay s.bm s.by' s.diff.1
    (narrow82 (insert_subset s.am (singleton_subset_iff.mpr s.bm)) s.gift)
variable {D : Finset I} {C Z U F : Finset (Fin n)} {f : I → Fin n}

theorem thin82 (box : Cage80 G H R (B ∪ C) U) (sub : U ⊆ Y)
    (avoid : ∀ i ∈ Y, ¬G.Adj a i) : Cage80 G H R (B.erase a ∪ C) U := by
  refine ⟨box.subHigh,box.shut,?_⟩
  intro i im l lm
  apply (mem_union.mp (box.near i im lm)).elim _ (mem_union_right _)
  intro m
  exact mem_union_left _ ((mem_union.mp m).elim
    (fun z' => mem_union_left _ (mem_erase.mpr ⟨fun e' => avoid i (sub im)
      (e' ▸ (zone69.mp lm).1.symm),z'⟩)) (mem_union_right _))

theorem tight82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (am : a ∈ B) (bl : B ⊆ Hᶜ) (bc : B.card=4)
    (avoid : ∀ i ∈ ({y,z,w} : Finset _), ¬G.Adj a i)
    (s : Shortage69 G H (Q ∪ B) (vec82 x y z w) D C Z)
    (out : x ∉ D.image (vec82 x y z w)) :
    (Q ∪ Z).card=7 ∧ Cage80 G H (Q ∪ Z) (B.erase a) {y,z,w} := by
  have sub : D.image (vec82 x y z w) ⊆ ({y,z,w} : Finset _) := by
    apply image_subset_iff.mpr
    intro i m
    exact p.owners.2 i (fun eq => out (mem_image.mpr ⟨i,m,eq⟩))
  have cage := thin82 (cage80 h.qh bl p.q s) sub avoid
  have dc := card_image_of_injective D p.inj
  have yc := p.owners.1
  have db := card_le_card sub
  have q := h.qc
  have k' := h.hk
  have bd := s.2.2.1
  have u := card_union_le Q Z
  have l := card_erase_of_mem am
  have m := card_union_le (B.erase a) C
  have highs := minHigh75 h.mi h.eq
  have cost := cage.cost h.mi h.eq (by omega) (card_pos.mp (by omega))
  have ce : C=∅ := card_eq_zero.mp (by omega)
  have ue := eq_of_subset_of_card_le sub (by omega)
  rw [ue,ce,union_empty] at cage
  exact ⟨by omega,cage⟩

theorem initial82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (s : Rays82 G H Q B t x y z w a b c d) :
    ∃ R, R.card=7 ∧ Q ⊆ R ∧ Cage80 G H R (B.erase a) {y,z,w} := by
  obtain ⟨D,C,Z,f⟩ := (shortage69 _).mp (s.no h p)
  have av : ∀ i ∈ ({y,z,w} : Finset _), ¬G.Adj a i := by
    intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact s.avoid h p
    · exact s.rot.avoid h p.rotate
    · exact s.rot.rot.avoid h p.rotate.rotate
  have ox : x ∉ D.image (vec82 x y z w) := by
    intro m
    obtain ⟨i,im,e⟩ := mem_image.mp m
    exact (mem_filter.mp (avoid80 f s.gift im)).2 e
  obtain ⟨sz,cg⟩ := tight82 h p s.am s.low s.size av f ox
  exact ⟨_,sz,subset_union_left,cg⟩

theorem extCost82 (h : Env82 T G H Q j)
    (gift : Pack69 G H (Q ∪ B) (fun _ : I => x))
    (qr : Q ⊆ R) (rc : R.card=7) (wt : v ∈ trap70 G H R)
    (s : Shortage69 G H (Q ∪ F) f D C Z)
    (sub : F ⊆ insert v B) (m : x ∈ D.image f) :
    2 ≤ (C \ trap70 G H R).card + (Z \ R).card := by
  obtain ⟨i,im,ix⟩ := mem_image.mp m
  obtain ⟨l,g,li,gi,o⟩ := gift
  let J := univ.filter fun i => g i ∉ R
  have small : Jᶜ.image g ⊆ R \ Q := by
    apply image_subset_iff.mpr
    intro r rm
    have gr : g r ∈ R := by simpa [J] using rm
    exact mem_sdiff.mpr ⟨gr,fun z' => (o r).2.2.2.1 (mem_union_left _ z')⟩
  have sz := card_le_card small
  rw [card_image_of_injective _ gi,card_compl,card_sdiff_of_subset qr,rc,h.qc] at sz
  have card : Fintype.card I=4 := rfl
  let K := J.filter fun i => l i ∈ C
  have left : K.image l ⊆ C \ trap70 G H R := by
    apply image_subset_iff.mpr
    intro r rm
    obtain ⟨p,q⟩ := mem_filter.mp rm
    refine mem_sdiff.mpr ⟨q,?_⟩
    intro low
    obtain ⟨el,le⟩ := mem_filter.mp low
    rcases (o r).2.2.2.2 with d|d
    · exact mem_compl.mp el (d.symm ▸ (o r).2.2.1)
    exact (mem_filter.mp p).2 (le (zone69.mpr ⟨d.2,(o r).2.2.1⟩))
  have right : (J \ K).image g ⊆ Z \ R := by
    apply image_subset_iff.mpr
    intro r rm
    obtain ⟨jr,nk⟩ := mem_sdiff.mp rm
    have nr := (mem_filter.mp jr).2
    have notc : l r ∉ C := fun a' => nk (mem_filter.mpr ⟨jr,a'⟩)
    have ln : l r ≠ v := by
      intro eq'
      have low : l r ∈ trap70 G H R := eq'.symm ▸ wt
      obtain ⟨el,le⟩ := mem_filter.mp low
      rcases (o r).2.2.2.2 with d|d
      · exact mem_compl.mp el (d.symm ▸ (o r).2.2.1)
      exact nr (le (zone69.mpr ⟨d.2,(o r).2.2.1⟩))
    have sh : Q ∪ F ⊆ insert v (Q ∪ B) := by
      rw [← union_insert]
      exact union_subset_union_right sub
    have ofr : Offer57 G H (Q ∪ F) (f i) (l r) (g r) := by
      rw [ix]
      obtain ⟨a',b',c',d',e'⟩ := o r
      exact ⟨a',fun f' => b' ((mem_insert.mp (sh f')).resolve_left ln),c',
        fun f' => d' ((mem_insert.mp (sh f')).resolve_left fun z' =>
          mem_compl.mp (mem_filter.mp wt).1 (z' ▸ c')),e'⟩
    exact mem_sdiff.mpr ⟨(s.2.2.2 i im _ _ ofr).resolve_left notc,nr⟩
  have le := card_le_card left
  have re := card_le_card right
  rw [card_image_of_injective _ li] at le
  rw [card_image_of_injective _ gi,card_sdiff_of_subset (show K ⊆ J from filter_subset _ _)] at re
  omega

theorem meet82 (h : Env82 T G H Q j) (rc : R.card=7)
    (av : ∀ i ∈ Y, ¬G.Adj a i) (am : a ∈ B) (bc : B.card=4)
    (box : Cage80 G H R (B.erase a) Y)
    (new : Cage80 G H U F W) (wy : W ⊆ Y) (ne : W.Nonempty)
    (sub : F ⊆ insert v B ∪ C) :
    20 + W.card ≤ 3*(R ∩ U).card + 4 + (C ∩ trap70 G H R).card := by
  let M := insert v (B.erase a) ∪ (C ∩ trap70 G H R)
  have inter : Cage80 G H (R ∩ U) M W := by
    refine ⟨inter_subset_left.trans box.subHigh,?_,?_⟩
    · intro i im
      obtain ⟨m,l⟩ := mem_filter.mp (box.shut (wy im))
      obtain ⟨m',l'⟩ := mem_filter.mp (new.shut im)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨m,m'⟩,subset_inter l l'⟩
    intro i im g gm
    have ga : g ≠ a := fun e' => av _ (wy im) (e' ▸ (zone69.mp gm).1.symm)
    rcases mem_union.mp (box.near _ (wy im) gm) with old|old
    · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem old))
    rcases mem_union.mp (new.near _ im gm) with c'|c'
    · apply mem_union_left
      rcases mem_union.mp (sub c') with l|l
      · apply mem_union_left
        exact mem_insert.mpr ((mem_insert.mp l).imp_right fun m => mem_erase.mpr ⟨ga,m⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨l,old⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp old).1,
      subset_inter (mem_filter.mp old).2 (mem_filter.mp c').2⟩)
  have k' := h.hk
  have hi := minHigh75 h.mi h.eq
  have mr : (R ∩ U).card ≤ R.card := card_le_card inter_subset_left
  have cost := inter.cost h.mi h.eq (by omega) ne
  have bs := card_erase_of_mem am
  have m : M.card ≤ (insert v (B.erase a)).card + (C ∩ trap70 G H R).card := card_union_le .. 
  have i := card_insert_le v (B.erase a)
  omega

set_option maxHeartbeats 2000000 in
theorem change82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (s : Rays82 G H Q B t x y z w a b c d)
    (qr : Q ⊆ R) (rc : R.card=7)
    (box : Cage80 G H R (B.erase a) {y,z,w})
    (wt : v ∈ trap70 G H R) (vb : v ∉ B)
    (esc : b ∉ trap70 G H R) (vy : G.Adj v y) (vt : G.Adj v t) : False := by
  let F := insert v (B.erase b)
  have vb' : v ∉ B.erase b := fun m => vb (mem_erase.mp m).2
  have fc : F.card=4 := by simp [F,card_insert_of_notMem vb',card_erase_of_mem s.bm,s.size]
  have sub : F ⊆ insert v B := insert_subset_insert _ (erase_subset ..)
  have fl : F ⊆ Hᶜ := insert_subset (mem_filter.mp wt).1 ((erase_subset ..).trans s.low)
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := s.diff
  have va : v ≠ a := fun e' => vb (e'.symm ▸ s.am)
  have vc : v ≠ c := fun e' => vb (e'.symm ▸ s.cm)
  have vd : v ≠ d := fun e' => vb (e'.symm ▸ s.dm)
  have am : a ∈ F := mem_insert_of_mem (mem_erase.mpr ⟨ab,s.am⟩)
  have cm : c ∈ F := mem_insert_of_mem (mem_erase.mpr ⟨bc.symm,s.cm⟩)
  have dm : d ∈ F := mem_insert_of_mem (mem_erase.mpr ⟨bd.symm,s.dm⟩)
  have av : ∀ i ∈ ({y,z,w} : Finset _), ¬G.Adj a i := by
    intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact s.avoid h p
    · exact s.rot.avoid h p.rotate
    · exact s.rot.rot.avoid h p.rotate.rotate
  have no := deny82 h p (inj82 va.symm ac ad vc vd cd) (B:=F)
    (.inl ⟨am,fl am,s.mid _ s.am,s.ax⟩)
    (.inl ⟨mem_insert_self ..,(mem_filter.mp wt).1,vt,vy⟩)
    (.inl ⟨cm,fl cm,s.mid _ s.cm,s.cz⟩)
    (.inl ⟨dm,fl dm,s.mid _ s.dm,s.dw⟩)
  obtain ⟨D,C,Z,f⟩ := (shortage69 _).mp no
  let M := D.image (vec82 x y z w)
  by_cases mx : x ∈ M
  · have cost := extCost82 h s.gift qr rc wt f sub mx
    have other : M.erase x ⊆ ({y,z,w} : Finset _) := by
      intro i im
      obtain ⟨ne,m⟩ := mem_erase.mp im
      obtain ⟨r',_,rfl⟩ := mem_image.mp m
      exact p.owners.2 _ ne
    have new := cage80 h.qh fl p.q f
    have new' : Cage80 G H (Q ∪ Z) (F ∪ C) (M.erase x) :=
      ⟨new.subHigh,fun i m => new.shut (mem_erase.mp m).2,
        fun i m => new.near i (mem_erase.mp m).2⟩
    have dsz : M.card=D.card := card_image_of_injective _ p.inj
    have e' := card_erase_of_mem mx
    have lim := f.2.2.1
    have le := card_le_univ D
    change D.card ≤ 4 at le
    have cc := card_sdiff_add_card_inter C (trap70 G H R)
    have zc := card_sdiff_add_card_inter Z R
    have mc := meet82 (C:=C) h rc av s.am s.size box new' other
      (card_pos.mp (by omega)) (union_subset_union sub (Subset.refl _))
    rw [inter_union_distrib_left,inter_eq_right.mpr qr,inter_comm R Z] at mc
    have u' := card_union_le Q (Z ∩ R)
    have := h.qc
    omega
  obtain ⟨sz,more⟩ := tight82 h p am fl fc av f mx
  have mc := meet82 (C:=∅) h rc av s.am s.size box more (Subset.refl _)
    (by simp) ((erase_subset ..).trans (sub.trans subset_union_left))
  rw [p.owners.1,empty_inter,card_empty] at mc
  have eq' : R=Q ∪ Z := by
    have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁:=R) (s₂:=Q ∪ Z)) (by omega)
    have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁:=R) (s₂:=Q ∪ Z)) (by omega)
    exact e1.symm.trans e2
  have bn : b ∉ F := by
    have bv : b ≠ v := fun e' => vb (e' ▸ s.bm)
    simp [F,bv]
  rw [← eq'] at more
  exact esc ((mem_union.mp (more.near _ (mem_insert_self ..)
    (zone69.mpr ⟨s.by'.symm,s.low s.bm⟩))).resolve_left fun m => bn (mem_erase.mp m).2)

set_option maxHeartbeats 2000000 in
theorem sealed82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (s : Rays82 G H Q B t x y z w a b c d)
    (qr : Q ⊆ R) (rc : R.card=7)
    (box : Cage80 G H R (B.erase a) {y,z,w})
    (m : v ∈ zone62 G Hᶜ y) (vt : G.Adj v t) :
    v ∈ B.erase a ∧ ¬G.Adj v x := by
  have vy := (zone69.mp m).1.symm
  have vm : v ∈ B.erase a := by
    by_contra no
    have vb : v ∉ B := fun vb => no (mem_erase.mpr ⟨fun e' => s.avoid h p (e' ▸ vy),vb⟩)
    have wt := (mem_union.mp (box.near y (mem_insert_self ..) m)).resolve_left no
    by_cases esc : b ∈ trap70 G H R
    · let M := (B.erase a).erase b
      have bm : b ∈ B.erase a := mem_erase.mpr ⟨s.diff.1.symm,s.bm⟩
      have mc : M.card=2 := by simp [M,card_erase_of_mem bm,card_erase_of_mem s.am,s.size]
      have alt : Cage80 G H R M {y,z,w} := by
        refine ⟨box.subHigh,box.shut,?_⟩
        intro i im l lm
        rcases mem_union.mp (box.near i im lm) with q|q
        · by_cases lb : l=b
          · exact mem_union_right _ (lb.symm ▸ esc)
          exact mem_union_left _ (mem_erase.mpr ⟨lb,q⟩)
        exact mem_union_right _ q
      have hi := minHigh75 h.mi h.eq
      have hk := h.hk
      have sz := p.owners.1
      obtain ⟨_,_,dis,all⟩ := alt.sharp h.mi h.eq (by omega) (by simp) (by omega)
      have cm : c ∈ M := mem_erase.mpr ⟨s.diff.2.2.2.1.symm,
        mem_erase.mpr ⟨s.diff.2.1.symm,s.cm⟩⟩
      have vz : G.Adj v z := (zone69.mp (show v ∈ zone62 G Hᶜ z by
        rw [(all z (by simp)).2.2];exact mem_union_right _ wt)).1.symm
      have box' : Cage80 G H R (B.erase a) {z,w,y} := by
        have e' : ({z,w,y} : Finset _)={y,z,w} := by ext; simp; tauto
        rwa [e']
      exact change82 h p.rotate s.rot qr rc box' wt vb (disjoint_left.mp dis cm) vz vt
    exact change82 h p s qr rc box wt vb esc vy vt
  refine ⟨vm,?_⟩
  intro vx
  have hi := minHigh75 h.mi h.eq
  have hk := h.hk
  have sz := p.owners.1
  have tc := box.bound h.mi h.eq (by omega) (by simp)
  have lo := (box.degree h.eq (mem_insert_self ..)).1
  obtain ⟨u,um,uo⟩ := not_subset.mp (show ¬zone62 G Hᶜ y ⊆ insert v (trap70 G H R) by
    intro le
    have bound := card_le_card le
    have ins := card_insert_le v (trap70 G H R)
    omega)
  simp only [mem_insert,not_or] at uo
  have ub := (mem_erase.mp ((mem_union.mp (box.near y (mem_insert_self ..) um)).resolve_right uo.2)).2
  exact free82 h p s (zone69.mp m).2 vx vy ub (zone69.mp um).1.symm  (Ne.symm uo.1)
    (narrow82 (insert_subset (mem_erase.mp vm).2 (singleton_subset_iff.mpr ub)) s.gift)

theorem seal82 (h : Env82 T G H Q j) (p : Pose82 Q t x y z w)
    (s : Rays82 G H Q B t x y z w a b c d) :
    Seal82 G H t x {y,z,w} := by
  obtain ⟨R,rc,qr,box⟩ := initial82 h p s
  refine ⟨R,rc,qr p.tm,?_⟩
  intro i im
  refine ⟨B.erase a,by rw [card_erase_of_mem s.am,s.size],
    (erase_subset ..).trans s.low,fun e' m => s.mid _ (mem_erase.mp m).2,
    ⟨box.subHigh,(singleton_subset_iff.mpr (box.shut im)),?_⟩,?_⟩
  · intro l lm
    rw [mem_singleton.mp lm]
    exact box.near i im
  simp only [mem_insert,mem_singleton] at im
  rcases im with h1|h1|h1 <;> subst i
  · exact fun _ => sealed82 h p s qr rc box
  · have e' : ({z,w,y} : Finset _)={y,z,w} := by ext; simp; tauto
    exact fun _ => sealed82 h p.rotate s.rot qr rc (by rwa [e'])
  · have e' : ({w,y,z} : Finset _)={y,z,w} := by ext; simp; tauto
    exact fun _ => sealed82 h p.rotate.rotate s.rot.rot qr rc (by rwa [e'])

theorem paid82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (ji : Injective j) (jn : ∀ i, j i ≠ 0) (ban : ban82 G H j)
    (ws : W ⊆ H) (P : Hub78 G H W)
    (pay : Joint70 G H P.q (fun _ : Fin 4 => P.a 1) (rays78 G H P.a)) :
    Seal82 G H (P.a 0) (P.a 1) {P.a 2,P.a 3,P.a 4} := by
  obtain ⟨f,fi,fm,gift⟩ := pay
  let B := univ.image f
  have bb (i) : f i ∈ B := mem_image_of_mem _ (mem_univ _)
  have hit (i) := (mem_filter.mp (fm i)).2
  have h : Env82 T G H P.q j := ⟨mi,eq,hk,image_subset_iff.mpr (fun i _ => ws (P.ah i)),
    by change (univ.image P.a).card=5;rw [card_image_of_injective _ P.ai];rfl,ji,jn,ban⟩
  have p : Pose82 P.q (P.a 0) (P.a 1) (P.a 2) (P.a 3) (P.a 4) :=
    ⟨P.mem 0,P.mem 1,P.mem 2,P.mem 3,P.mem 4,by simp only [ne_eq,P.ai.eq_iff];decide⟩
  apply seal82 h p (B:=B) (a:=f 0) (b:=f 1) (c:=f 2) (d:=f 3)
  exact ⟨by unfold B;rw [card_image_of_injective _ fi];rfl,
    image_subset_iff.mpr (fun i _ => (mem_filter.mp (fm i)).1),bb _,bb _,bb _,bb _,
    by simp only [ne_eq,fi.eq_iff];decide,
    (hit 0).2,(hit 1).2,(hit 2).2,(hit 3).2,
    fun _ m => by obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact (hit i).1,gift⟩

-- Especialização de turn80 com pivô fixo.
variable {F : Finset (Fin n)}
theorem turn82 (P : Hub78 G H W) (low : F ⊆ Hᶜ) (fc : 5 ≤ F.card)
    (ad : ∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ))
    :
    ∃ R : Hub78 G H W, R.q=P.q ∧ R.a 0=P.a 2 ∧ R.a 1=P.a 1 ∧ R.a 3=P.a 3 ∧
      5 ≤ (univ.biUnion (rays78 G H R.a)).card := by
  let j : Fin 4 := 1
  let σ := Equiv.swap (0 : Fin 5) j.succ
  let a := P.a ∘ σ
  let M := rays78 G H a
  have old : P.c j ∈ M j := by
    apply mem_filter.mpr
    exact ⟨mem_compl.mpr (P.cl j),by simpa [a,σ] using (P.ed j).2,by simpa [a,σ] using (P.ed j).1⟩
  have many (i : Fin 4) (ne : i ≠ j) : F ⊆ M i := by
    intro u m
    have dif : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
    apply mem_filter.mpr
    refine ⟨low m,?_,?_⟩
    · simpa [a,σ] using (ad u m).2 j
    simpa only [a,comp_apply,σ,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) dif] using (ad u m).2 i
  have large (D : Finset (Fin 4)) (l : ¬D ⊆ {j}) : 5 ≤ (D.biUnion M).card := by
    obtain ⟨i,t,o⟩ := not_subset.mp l
    apply le_trans fc
    exact card_le_card fun _ m => mem_biUnion.mpr ⟨i,t,many i (by simpa using o) m⟩
  have hall (D : Finset (Fin 4)) : D.card ≤ (D.biUnion M).card := by
    by_cases sub : D ⊆ {j}
    · have b := card_le_card sub
      rw [card_singleton] at b
      by_cases z : D.card=0
      · omega
      obtain ⟨i,im⟩ := card_pos.mp (by omega : 0 < D.card)
      have ji := mem_singleton.mp (sub im)
      subst i
      exact b.trans (card_pos.mpr ⟨_,mem_biUnion.mpr ⟨j,im,old⟩⟩)
    exact (show D.card ≤ 4 by simpa using card_le_univ D).trans ((by decide : 4 ≤ 5).trans (large D sub))
  obtain ⟨c,ci,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let R : Hub78 G H W := ⟨a,c,P.ai.comp σ.injective,ci,fun i => P.ah (σ i),
    fun i => mem_compl.mp (mem_filter.mp (m i)).1,fun i => (mem_filter.mp (m i)).2⟩
  refine ⟨R,?_,rfl,rfl,rfl,large univ ?_⟩
  · change univ.image (P.a ∘ σ)=univ.image P.a
    rw [←image_image,image_univ_of_surjective σ.surjective]
  intro sub
  have := card_le_card sub
  rw [card_univ,Fintype.card_fin,card_singleton] at this
  omega

theorem lock82 (mi : Reduced75 T G) (eq : H=high G k) (hk : 18 ≤ k)
    (ji : Injective j) (jn : ∀ i, j i ≠ 0) (ban : ban82 G H j)
    (ws : W ⊆ H) (el : (shared79 G H W x).card ≤ 3 ∨
       price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (P : Hub78 G H W) (pt : P.a 0=t) (px : P.a 1=x) :
    Seal82 G H t x {P.a 2,P.a 3,P.a 4} := by
  subst t x
  apply paid82 mi eq hk ji jn ban ws P
  have hi := hk.trans (mem_filter.mp (eq ▸ ws (P.ah 1) : P.a 1 ∈ high G k)).2
  rcases el with few|cheap
  · exact sparseParam79 (by decide : 1 ≤ 4) mi eq P ws (P.mem 1) (by omega)
  by_contra bad
  obtain ⟨F,low,fc,ad,_⟩ := hubFail80 P ws (P.mem 1) hi cheap bad
  obtain ⟨R,qr,r0,r1,r3,large⟩ := turn82 P low fc ad
  have pay : Joint70 G H R.q (fun _ : Fin 4 => R.a 1) (rays78 G H R.a) := by
    rw [r1]
    by_contra bad'
    obtain ⟨_,_,_,_,small⟩ := hubFail80 R ws (qr.symm ▸ P.mem 1) hi cheap bad'
    omega
  obtain ⟨_,_,_,all⟩ := paid82 mi eq hk ji jn ban ws R pay
  obtain ⟨_,_,_,_,_,no⟩ := all (R.a 3) (by simp)
  rw [r3,r0,r1] at no
  obtain ⟨l,lm⟩ := card_pos.mp (by omega : 0<F.card)
  have adj := (ad l lm).2
  exact (no l (zone69.mpr ⟨(adj 2).symm,low lm⟩) (adj 1)).2 (adj 0)
end LKS.Round82

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {T : SimpleGraph (Fin (k+1))} [DecidableRel T.Adj] {A : Finset (Fin (k+1))}

theorem universal82 (hn : 0 < n) (med : n ≤ 2*(high G k).card) (ka : k=18)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card)
    : Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨_,j,_,_,ji,jn,ban⟩ := leaves82 mi.1.1 mi.1.2.1 ka ac ht part two many mi.1.2.2
  obtain ⟨W,ws,ok,x,mx,cheap⟩ := choose80 (by decide : 8 ≤ 9) (by decide) ka ac mi.1 ht rfl part (by omega)
  obtain ⟨y,my,el,t,mt,yt,h,a,ya,ta⟩ := pair80 ok mx cheap
  obtain ⟨r,p,q,b,c,seed⟩ := seed79 ok my mt yt ya ta h
  exact family82 mi rfl ka.ge ji jn ban ws seed ya ta (lock82 mi rfl ka.ge ji jn ban ws el)

theorem nine82 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin 19)) [DecidableRel T.Adj] (A : Finset (Fin 19))
    (hn : 0 < n) (med : n ≤ 2*(high G 18).card)
    (ac : A.card=9) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (two : ∀ i ∉ A, T.degree i ≤ 2)
    (many : 6 ≤ (univ.filter fun i => T.degree i=1).card) : Nonempty (T.Copy G) :=
  universal82 (k:=18) hn med rfl ac ht part two many
end LKS.Round82

open SimpleGraph Finset Function LKS_H2 LKS.Minimal LKS.Spider LKS.Round80 LKS.Round78 LKS.Round81 LKS.Round77
namespace LKS.Round82
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)}
variable {H W : Finset (Fin n)} {T : SimpleGraph (Fin (k+1))}
variable {x w : Fin n} {A : Finset (Fin (k+1))}
theorem renew82 {m : ℕ} (P : Rail69 G H W)
    (reserve : ∀ R : Rail69 G H W, x ∈ R.q →
      Joint70 G H R.q (fun _ : Fin m => x) (links71 G H R.a))
    (mx : x ∈ P.q) (wl : w ∉ H) (w1 : G.Adj w (P.a 1)) (w3 : G.Adj w (P.a 3))
    (wo : ∀ i, i ≠ 0 → w ≠ P.c i)
    (u : G.Adj (P.c 2) (P.a 0)) (v : G.Adj (P.c 3) (P.a 0)) :
    ∃ R : Rail69 G H W, R.a = P.a ∘ Equiv.swap 0 3 ∧ R.q=P.q ∧
      Joint70 G H R.q (fun _ : Fin m => x) (links71 G H R.a) := by
  let a := P.a ∘ Equiv.swap 0 3
  let b := update P.c 0 w
  have bi : Injective b := by
    intro i j
    by_cases h : i=0 <;> by_cases g : j=0 <;> simp [b,h,g,wo, P.ci.eq_iff]; grind
  have bl (i) : b i ∉ H := by
    by_cases h : i=0
    · simpa [b,h] using wl
    simpa [b,h] using P.cl i
  have ed (i j) (h : near67 i j) : G.Adj (b i) (a j) := by
    rcases h with rfl|rfl <;> fin_cases i
    · exact w3
    · exact P.ed 1 1 (by unfold near67;decide)
    · exact P.ed 2 2 (by unfold near67;decide)
    · exact v
    · exact w1
    · exact P.ed 1 2 (by unfold near67;decide)
    · exact u
    · exact P.ed 3 4 (by unfold near67;decide)
  let R : Rail69 G H W := ⟨a,b,P.ai.comp (Equiv.swap 0 3).injective,bi,
    fun i => P.ah _,bl,ed⟩
  have qr : R.q=P.q := flip82 P.a (Equiv.swap 0 3)
  exact ⟨R,rfl,qr,reserve R (qr.symm ▸ mx)⟩
theorem extract82 {a : Fin 5 → Fin n} {i : Fin 4} (m : w ∈ links71 G H a i) :
    w ∈ Hᶜ ∧ ∀ l, near67 i l → G.Adj w (a l) := mem_filter.mp m
variable [DecidableRel G.Adj]
variable [DecidableRel T.Adj]
theorem pathScale82 {a : ℕ} (lo : 10 ≤ a) (hi : a ≤ 11)
    (hn : 0<n) (med : n ≤ 2*(high G k).card) (ka : k=2*a)
    (ac : A.card=a) (ht : T.IsTree) (part : ∀ i l, T.Adj i l → (i ∈ A ↔ l ∉ A))
    (many : A.card-3 ≤ (univ.filter fun i => T.degree i=1).card)
    {p j D} (h : DataParam79 a T Fin.castSucc p j D)
    (o : Fin 5) (few : (univ.filter fun i => j i ≠ o).card ≤ 2) :
    Nonempty (T.Copy G) := by
  by_contra bad
  obtain ⟨N,F,dec,_,_,mi⟩ := local75 (G:=G) (T:=T) ⟨hn,med,bad⟩
  obtain ⟨W,ws,x,_,pose,reserve⟩ := select77 (α:=Fin (a-5)) (by rw [Fintype.card_fin];omega)
    (by omega) hi ka ac mi.1 ht rfl part many
  obtain ⟨P,px⟩ := pose o
  obtain ⟨b,bi,bm,gift⟩ := reserve P (px ▸ mem_image_of_mem P.a (mem_univ o))
  have ah (i) := ws (P.ah i)
  have bl (i) := (extract82 (bm i)).1
  apply mi.1.2.2
  apply graftParam79 ht rfl Fin.castSucc (fun _ => le_rfl) p h.pi h.edges j D h.arms
    h.apart h.sep h.cover P.a b P.ai bi ah (fun i => mem_compl.mp (bl i))
    (fun i => (extract82 (bm i)).2)
  have q : P.q.card=5 := by change (univ.image P.a).card=_;rw [card_image_of_injective _ P.ai];rfl
  have bc : (univ.image b).card=4 := by rw [card_image_of_injective _ bi];rfl
  refine scalePack81 mi rfl (Q:=P.q) (B:=univ.image b) (t:=2)
    (image_subset_iff.mpr fun i _ => ah i) (image_subset_iff.mpr fun i _ => bl i)
    (fun i => mem_image_of_mem _ (mem_univ _)) gift ?_ (by omega) (.inl (by omega))
  apply le_trans _ few
  exact card_le_card fun i m => mem_filter.mpr ⟨mem_univ _,fun e =>
    (mem_filter.mp m).2 (by simp [comp_apply,e,px])⟩

omit [DecidableRel T.Adj] in
theorem triplePair82 (mi : Reduced75 T G) (eq : H=high G k) (ka : k=22)
    {Q B C Z : Finset (Fin n)} {r : Fin 6 → Fin n} {D : Finset (Fin 6)}
    (qh : Q ⊆ H) (qc : Q.card=5) (bl : B ⊆ Hᶜ) (bc : B.card ≤ 4)
    (qr : ∀ i, r i ∈ Q) (dc : D.card=4) (hc : (D.image r).card=2)
    (s : Shortage69 G H (Q ∪ B) r D C Z) :
    ((Z.card=3 ∧ C.card=0 ∧ 2+(2*H.card-n) ≤ B.card) ∨
     (Z.card=2 ∧ C.card=1 ∧ B.card=4 ∧ 2*H.card=n)) ∧
    ∀ u ∈ D.image r, ∀ v ∈ D.image r,
      13+(2*H.card-n) ≤ (zone62 G Hᶜ u ∩ zone62 G Hᶜ v).card := by
  obtain ⟨bound,rich⟩ := scaleCut81 mi eq qh bl qr s (by omega)
  have small := s.2.2.1
  have med : n ≤ 2*H.card := eq.symm ▸ mi.1.2.1
  constructor
  · omega
  intro u um v vm
  have := rich u um v vm
  omega
end LKS.Round82
-- Adaptação de priceTable80, later80 e forkDonor80 para a=10.
namespace LKS.Round82
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W F : Finset (Fin n)} {x : Fin n}
set_option maxHeartbeats 4000000 in
theorem priceTable82 (a r c : ℕ) (a8 : 10 ≤ a) (a11 : a ≤ 10) (hr : r ≤ 4) (hc : c ≤ a-6) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 105 ∧ (a-1-c-(if r=4 then 2 else if r=0 then 0 else 1))*p ≤ 420 ∧
    105*(4+c) ≤ (a+2-r)*p ∧ (105*(4+c) < (a+2-r)*p ∨ 3 ≤ r) := by
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  have h : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
  have t : a=10 := by omega
  rcases t with rfl; rcases e with rfl|rfl|rfl|rfl|rfl <;>
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact ⟨105,by decide⟩ | omega |
      exact ⟨84,by decide⟩ | exact ⟨70,by decide⟩ | exact ⟨60,by decide⟩ |
      exact ⟨52,by decide⟩ | exact ⟨46,by decide⟩

theorem later82 (a r c : ℕ) (a8 : 10 ≤ a) (a11 : a ≤ 10) (hr : r ≤ 4) (hc : c ≤ a-6)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : a+2 ≤ F.card+r)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c+(if r=4 then 2 else if r=0 then 0 else 1) ≤ a-1)
    (xc : x ∈ W) (total : a+2 ≤ degIn G Hᶜ x) : False := by
  obtain ⟨p,hp,p1,p2,p4,p3⟩ := priceTable82 a r c a8 a11 hr hc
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
  have lo : 105*(n+1)*(4+c) ≤ ∑ y ∈ F, val y := by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right (n+1) base).trans (by rw [mul_assoc]; exact b)
  have inc : (∑ y ∈ F, val y) ≤ price G Hᶜ W x := sum_le_sum_of_subset sub
  rcases p3 with k|rr
  · have g := Nat.mul_le_mul_right p (show a+2-r ≤ F.card by omega)
    have z := Nat.mul_lt_mul_of_pos_right (k.trans_le g) (show 0 < n+1 by omega)
    rw [mul_assoc F.card] at z
    rw [mul_right_comm 105] at cheap
    exact z.not_ge (b.trans (inc.trans cheap))
  obtain ⟨y,ym,no⟩ : ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F := by
    by_contra! cover
    have lb := total.trans (card_le_card cover)
    have strict := Nat.mul_lt_mul_of_pos_right (show a+2-r < F.card by omega) (show 0<p by omega)
    have z := Nat.mul_lt_mul_of_pos_right (p4.trans_lt strict) (show 0<n+1 by omega)
    rw [mul_assoc F.card] at z
    rw [mul_right_comm 105] at cheap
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
theorem forkDonor82 {a : ℕ} (a8 : 10 ≤ a) (a11 : a ≤ 10) {α : Type} [Fintype α] (sz : Fintype.card α+5 ≤ a)
    (P : Fork78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 2*a ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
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
  refine later82 (G := G) (H := H) (W := W) (x := x) a J.card A.card a8 a11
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
end LKS.Round82
-- Adaptação de five80, hubFail80, turn80 e starDonor80 para a=10.
namespace LKS.Round82
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W F : Finset (Fin n)} {x : Fin n}
set_option maxHeartbeats 4000000 in
theorem fourCheap82 (c : ℕ) (hc : c ≤ 4)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+c))
    (sub : F ⊆ G.neighborFinset x ∩ Hᶜ) (large : 8 ≤ F.card)
    (pos : ∀ y ∈ F, 1 ≤ degIn G W y)
    (cap : ∀ y ∈ F, degIn G W y+c ≤ 8)
    (outside : ∃ y ∈ G.neighborFinset x ∩ Hᶜ, y ∉ F ∧ 1 ≤ degIn G W y) :

    4 ≤ (F.filter fun y => 8 ≤ degIn G W y+c).card := by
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

  let U := F.filter fun y => 8 ≤ degIn G W y+c
  by_contra! bad
  change U.card < 4 at bad
  have us : U ⊆ F := filter_subset _ _
  have r : 5 ≤ (F \ U).card := by rw [card_sdiff_of_subset us]; omega
  have strict (i) (m : i ∈ F \ U) : degIn G W i+c < 8 :=
    lt_of_not_ge fun t => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,t⟩)
  have extra (p q : ℕ) (h : p ≤ 105) (l : p+q ≤ 105)
      (t : ∀ i ∈ F, degIn G W i*p ≤ 420)
      (v : ∀ i ∈ F \ U, degIn G W i*(p+q) ≤ 420) :
      (8*p+5*q)*(n+1) ≤ ∑ i ∈ F, val i := by
    have b := Nat.add_le_add (bound _ sdiff_subset (p+q) l v) (bound _ us p h (fun i m => t i (us m)))
    rw [sum_sdiff us,← mul_assoc,← mul_assoc,← add_mul] at b
    apply le_trans _ b
    apply Nat.mul_le_mul_right
    rw [mul_add,add_right_comm,←add_mul,card_sdiff_add_card_eq_card us]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ large) (Nat.mul_le_mul_right _ r)
  rcases (by omega : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4) with rfl|rfl|rfl|rfl|rfl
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
theorem hubFail82 (ws : W ⊆ H) (mx : x ∈ P.q) (hi : 20 ≤ G.degree x)
    (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    (bad0 : ¬Joint70 G H P.q (fun _ : Fin 5 => x) (rays78 G H P.a)) :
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
  change Z.card+B.card < J.card+5 at bad
  let E := Z ∪ (B ∩ H)
  let D := B ∩ Hᶜ
  have paid : J.card ≤ D.card := by
    apply (hall J).trans
    apply card_le_card
    intro u hu
    obtain ⟨i,_,t⟩ := mem_biUnion.mp hu
    exact mem_inter.mpr ⟨mem_union_left _ hu,mh i t⟩
  have bound : E.card+D.card ≤ J.card+4 := by
    have := card_union_le Z (B ∩ H)
    have e : (B ∩ H).card+D.card = B.card := by
      unfold D
      rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
    unfold E
    omega
  have ec : E.card ≤ 4 := by omega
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
  have fc : 12 ≤ F.card+J.card := by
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
  have cap (u) (hu : u ∈ F) : degIn G W u+A.card+(if J.card=0 then 0 else 1) ≤ 9 := by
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
    exact later82 (G:=G) (H:=H) (W:=W) (x:=x) 10 J.card A.card (by decide) (by decide)
      sz (by omega) cheap fsub fc pos (fun u m => by have := cap u m; rw [if_neg no];omega) xc (by have := LKS.Nine.splitDegree G H x;omega)
  have rigid := fourCheap82 A.card (by omega) cheap fsub (by omega) pos
    (fun u m => by have := cap u m; rw [jc] at this;norm_num at this;omega) (outside jc)
  let U := F.filter fun y => 8 ≤ degIn G W y + A.card
  have us : U ⊆ F := filter_subset _ _
  have all := full jc
  have see (u) (um : u ∈ U) : 4 ≤ degIn G P.q u ∧ 4 ≤ E.card := by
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

end LKS.Round82
-- Adaptação de five80, hubFail80, turn80 e starDonor80 para a=10.
namespace LKS.Round82
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {H W F : Finset (Fin n)} {x : Fin n}
set_option maxHeartbeats 4000000 in
theorem turnTen82 (P : Hub78 G H W) (low : F ⊆ Hᶜ) (fc : 4 ≤ F.card)
    (ad : ∀ y ∈ F, ¬G.Adj y (P.a 0) ∧ ∀ i : Fin 4, G.Adj y (P.a i.succ))
    (x : Fin n) :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      5 ≤ (univ.biUnion (rays78 G H R.a)).card := by
  obtain ⟨j,d⟩ : ∃ j : Fin 4, x ≠ P.a j.succ := by
    by_cases h : x=P.a (0 : Fin 4).succ
    · exact ⟨1,h ▸ P.ai.ne (by decide)⟩
    exact ⟨0,h⟩
  let σ := Equiv.swap (0 : Fin 5) j.succ
  let a := P.a ∘ σ
  have e : x ≠ a 0 := by simpa [a,σ] using d
  let M := rays78 G H a
  have old : P.c j ∈ M j := by
    apply mem_filter.mpr
    exact ⟨mem_compl.mpr (P.cl j),by simpa [a,σ] using (P.ed j).2,by simpa [a,σ] using (P.ed j).1⟩
  have many (i : Fin 4) (ne : i ≠ j) : F ⊆ M i := by
    intro u m
    have dif : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
    apply mem_filter.mpr
    refine ⟨low m,?_,?_⟩
    · simpa [a,σ] using (ad u m).2 j
    simpa only [a,comp_apply,σ,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) dif] using (ad u m).2 i
  have large (D : Finset (Fin 4)) (l : ¬D ⊆ {j}) : 4 ≤ (D.biUnion M).card := by
    obtain ⟨i,t,o⟩ := not_subset.mp l
    apply le_trans fc
    exact card_le_card fun _ m => mem_biUnion.mpr ⟨i,t,many i (by simpa using o) m⟩
  have hall (D : Finset (Fin 4)) : D.card ≤ (D.biUnion M).card := by
    by_cases sub : D ⊆ {j}
    · have b := card_le_card sub
      rw [card_singleton] at b
      by_cases z : D.card=0
      · omega
      obtain ⟨i,im⟩ := card_pos.mp (by omega : 0 < D.card)
      have ji := mem_singleton.mp (sub im)
      subst i
      exact b.trans (card_pos.mpr ⟨_,mem_biUnion.mpr ⟨j,im,old⟩⟩)
    exact (show D.card ≤ 4 by simpa using card_le_univ D).trans ((by decide : 4 ≤ 4).trans (large D sub))
  obtain ⟨c,ci,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let R : Hub78 G H W := ⟨a,c,P.ai.comp σ.injective,ci,fun i => P.ah (σ i),
    fun i => mem_compl.mp (mem_filter.mp (m i)).1,fun i => (mem_filter.mp (m i)).2⟩
  refine ⟨R,?_,e,?_⟩
  · change univ.image (P.a ∘ σ)=univ.image P.a
    rw [←image_image,image_univ_of_surjective σ.surjective]
  have no : P.c j ∉ F := fun m => (ad _ m).1 (P.ed j).1
  have sm : insert (P.c j) F ⊆ univ.biUnion M := by
    apply insert_subset (mem_biUnion.mpr ⟨j,mem_univ _,old⟩)
    obtain ⟨i,di⟩ : ∃ i : Fin 4, i ≠ j := exists_ne _
    exact fun _ m => mem_biUnion.mpr ⟨i,mem_univ _,many i di m⟩
  apply le_trans _ (card_le_card sm)
  rw [card_insert_of_notMem no]
  omega
set_option maxHeartbeats 3000000 in
theorem starDonor82 (P : Hub78 G H W) (ws : W ⊆ H) (mx : x ∈ P.q) (away : x ≠ P.a 0)
    (hi : 20 ≤ G.degree x) (cheap : price G Hᶜ W x ≤ 105*(n+1)*(4+degIn G (H \ W) x))
    :
    ∃ R : Hub78 G H W, R.q=P.q ∧ x ≠ R.a 0 ∧
      Joint70 G H R.q (fun _ : Fin 5 => x) (rays78 G H R.a) := by
  by_cases old : Joint70 G H P.q (fun _ : Fin 5 => x) (rays78 G H P.a)
  · exact ⟨P,rfl,away,old⟩
  obtain ⟨F,l,c,t,_⟩ := hubFail82 P ws mx hi cheap old
  obtain ⟨R,e,d,b⟩ := turnTen82 P l c t x
  refine ⟨R,e,d,?_⟩
  by_contra bad
  obtain ⟨_,_,_,_,small⟩ := hubFail82 R ws (e.symm ▸ mx) hi cheap bad
  omega
end LKS.Round82

