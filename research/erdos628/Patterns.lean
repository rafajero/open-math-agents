import Lists
/- Erdős 628 P44. Rafael Jerônimo (@rafajero) with Codex. -/
namespace E628.Patterns
open Finset E628.Block E628.Partners E628.Second E628.NoThird E628.CoreClass
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W S H L T F X : Finset V} {v x : V} {f : V → ℕ} {c i : ℕ}

noncomputable def hole (T : Finset V) (z : V) := T \ nb G T z

variable [Fintype V]
theorem missing (xt : x ∈ T) (z : V) (h : z ∈ common G L (T.erase x))
    (zt : z ∉ T) (miss : z ∉ common G L T) : hole G T z = {x} := by
  obtain ⟨zl,adj⟩ := (commonMem G).mp h
  have no : ¬ G.Adj z x := by
    intro a
    apply miss
    apply (commonMem G).mpr
    refine ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp zl).1,zt⟩,fun y yt => ?_⟩
    by_cases e : y = x
    · exact e ▸ a
    exact adj _ (mem_erase.mpr ⟨e,yt⟩)
  ext u
  rw [hole,mem_sdiff,nbMem,mem_singleton]
  constructor
  · rintro ⟨ut,n⟩
    by_contra ne
    exact n ⟨ut,adj _ (mem_erase.mpr ⟨ne,ut⟩)⟩
  · rintro rfl
    exact ⟨xt,fun h => no h.2⟩

omit [Fintype V] in
theorem count {D : Finset ℕ}
    (hit : ∀ x ∈ X, ∀ i ∈ D, ∃ z ∈ F ∩ L, hole G T z = {x} ∧ f z = i) :
    X.card * D.card ≤ (F ∩ L).card := by
  have sub : (X.image (fun x => ({x} : Finset V))) ×ˢ D ⊆
      (F ∩ L).image (fun z => (hole G T z,f z)) := by
    rintro ⟨a,b⟩ m
    obtain ⟨u,w⟩ := mem_product.mp m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    obtain ⟨z,hz,e,d⟩ := hit x hx b w
    exact mem_image.mpr ⟨z,hz,Prod.ext e d⟩
  have a := (card_le_card sub).trans card_image_le
  rw [card_product,card_image_of_injective _ (by intro x y eq; simpa using eq)] at a
  exact a
#print axioms missing
#print axioms count

theorem witness (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (tl : T ⊆ layer G S H)
    (cl : G.IsClique (T : Set V)) (three : T.card = 3) (ef : F = H \ T)
    (hf : Proper G F f) (sz : (F.image f).card ≤ 5)
    (xt : x ∈ T) (free : Lists.Free G F f x c) (used : i ∈ F.image f)
    (ne : i ≠ c) (out : i ∉ (common G (layer G S H) T).image f) :
    ∃ z ∈ F ∩ layer G S H, hole G T z = {x} ∧ f z = i := by
  have xh := ((Second.mem G).mp (tl xt)).1
  have e : insert x F = H \ T.erase x := by
    rw [ef]
    ext z
    simp only [mem_insert,mem_sdiff,mem_erase]
    grind
  let g := fun u => if u = x then c else f u
  obtain ⟨a,b⟩ := Lists.extend G hf free
  have h : i ∈ (insert x F).image g := by
    obtain ⟨u,uf,rfl⟩ := mem_image.mp used
    have uo : u ∉ T := (mem_sdiff.mp (ef ▸ uf : u ∈ H \ T)).2
    exact mem_image.mpr ⟨u,mem_insert_of_mem uf,if_neg (fun (m : u = x) => uo (m ▸ xt))⟩
  rw [e] at h a b
  have cl' : G.IsClique (↑(T.erase x) : Set V) :=
    fun _ p _ q d => cl (mem_erase.mp p).2 (mem_erase.mp q).2 d
  have z := localPalette G rank hs st he cl' (a:=6) (by rw [card_erase_of_mem xt,three])
    (f:=g) a ((card_le_card b).trans_lt (by omega)) h
  obtain ⟨u,um,ui⟩ := mem_image.mp z
  have ux : u ≠ x := by intro m; apply ne; rw [← ui,m]; exact if_pos rfl
  have eq : f u = i := (show g u = f u from if_neg ux).symm.trans ui
  obtain ⟨ul,no⟩ := mem_sdiff.mp ((commonMem G).mp um).1
  have ut : u ∉ T := fun p => no (mem_erase.mpr ⟨ux,p⟩)
  have uf : u ∈ F := ef ▸ mem_sdiff.mpr ⟨((Second.mem G).mp ul).1,ut⟩
  exact ⟨u,mem_inter.mpr ⟨uf,ul⟩,missing G xt u um ut
    (fun p => out (mem_image.mpr ⟨u,p,eq⟩)),eq⟩

theorem multiple (rank : rk G W = 8) (hs : S = nb G W v) (st : Stable G S)
    (he : H = W \ insert v S) (tl : T ⊆ layer G S H)
    (cl : G.IsClique (T : Set V)) (three : T.card = 3) (ef : F = H \ T)
    (hf : Proper G F f) (sz : (F.image f).card = 5)
    (lin : Linear G (layer G S H)) (sub : X ⊆ T)
    (ok : ∀ x ∈ X, Lists.Free G F f x c) :
    3 * X.card ≤ (F ∩ layer G S H).card := by
  let E := (common G (layer G S H) T).image f
  let D := F.image f \ insert c E
  have a : E.card ≤ 1 := card_image_le.trans (one G lin tl cl three)
  have b := card_insert_le c E
  have low : 3 ≤ D.card := by
    have h := card_sdiff_add_card_inter (F.image f) (insert c E)
    have j := card_le_card (inter_subset_right (s₁:=F.image f) (s₂:=insert c E))
    unfold D; omega
  rw [Nat.mul_comm]
  apply (Nat.mul_le_mul_left X.card low).trans
  apply count G (f:=f) (T:=T)
  intro u m j p
  obtain ⟨used,out⟩ := mem_sdiff.mp p
  exact witness G rank hs st he tl cl three ef hf sz.le (sub m) (ok _ m) used
    (fun e => out (mem_insert.mpr (Or.inl e))) (fun h => out (mem_insert_of_mem h))
#print axioms witness
#print axioms multiple
end E628.Patterns
