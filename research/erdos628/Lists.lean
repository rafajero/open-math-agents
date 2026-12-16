import CoreProfile

/- Erdős 628 P44. Rafael Jerônimo (@rafajero) with Codex.
   Available colours for one- and two-vertex extensions. Adapted from
   Partners.absorb and Partners.lowIffAvoidSig (P3) using the R2
   colouring interface of @aptimass. -/
namespace E628.Lists
open Finset E628.Block
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {F : Finset V} {x y : V} {c d : ℕ} {f : V → ℕ}

def Free (F : Finset V) (f : V → ℕ) (x : V) (c : ℕ) : Prop :=
  c ∈ F.image f ∧ ∀ t ∈ F, G.Adj x t → f t ≠ c

omit [Fintype V] in
/-- Extending or recolouring at x does not introduce a new label. -/
theorem extend (hf : Proper G F f) (xc : Free G F f x c) :
    Proper G (insert x F) (fun u => if u = x then c else f u) ∧
    (insert x F).image (fun u => if u = x then c else f u) ⊆ F.image f := by
  constructor
  · intro u hu v hv uv
    by_cases ux : u = x
    · subst u
      have vx := uv.ne.symm
      simpa only [if_pos rfl,if_true,if_neg vx] using
        (xc.2 v ((mem_insert.mp hv).resolve_left vx) uv).symm
    have uf := (mem_insert.mp hu).resolve_left ux
    by_cases vx : v = x
    · subst v
      simpa only [if_neg ux,if_pos rfl,if_true] using xc.2 u uf uv.symm
    simpa only [if_neg ux,if_neg vx] using hf u uf v ((mem_insert.mp hv).resolve_left vx) uv
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    split
    · exact xc.1
    · rename_i ne
      exact mem_image_of_mem _ ((mem_insert.mp hu).resolve_left ne)

/-- Distinct available labels suffice for a joint extension, even for
adjacent vertices. The hypotheses do not require x and y to be new. -/
theorem joint (hf : Proper G F f) (xc : Free G F f x c) (yd : Free G F f y d)
    (ne : c ≠ d) : rk G (insert x (insert y F)) ≤ (F.image f).card := by
  let g := fun u => if u = y then d else f u
  obtain ⟨pg,sub⟩ := extend G hf yd
  by_cases yf : y ∈ F
  · rw [insert_eq_of_mem yf]
    obtain ⟨ph,inc⟩ := extend G hf xc
    exact ((color_minimum G _).2 ⟨_,ph,rfl⟩).trans (card_le_card inc)
  have next : Free G (insert y F) g x c := by
    constructor
    · obtain ⟨z,zf,ze⟩ := mem_image.mp xc.1
      have zy : z ≠ y := fun e => yf (e ▸ zf)
      exact mem_image.mpr ⟨z,mem_insert_of_mem zf,by simpa only [g,if_neg zy] using ze⟩
    · intro t ht xt
      by_cases ty : t = y
      · simpa only [g,if_pos ty] using ne.symm
      simpa only [g,if_neg ty] using xc.2 t ((mem_insert.mp ht).resolve_left ty) xt
  obtain ⟨ph,inc⟩ := extend G pg next
  exact ((color_minimum G _).2 ⟨_,ph,rfl⟩).trans (card_le_card (inc.trans sub))

/-- For a fixed colouring, a rank jump above its palette forces any
available labels at the two vertices to agree. -/
theorem same {k : ℕ} (hf : Proper G F f) (low : (F.image f).card ≤ k)
    (high : k + 1 ≤ rk G (insert x (insert y F)))
    (xc : Free G F f x c) (yd : Free G F f y d) : c = d := by
  by_contra ne
  exact (Nat.not_succ_le_self k) (high.trans ((joint G hf xc yd ne).trans low))

/-- If adding x preserves rank, some optimal colouring already offers x
an available label. The colouring may depend on x. -/
theorem existsFree {k : ℕ} (base : rk G F = k) (extra : rk G (insert x F) = k) :
    ∃ f : V → ℕ, Proper G F f ∧ (F.image f).card = k ∧ Free G F f x (f x) := by
  obtain ⟨f,hf,eq⟩ := (color_minimum G (insert x F)).1
  change ((insert x F).image f).card = rk G (insert x F) at eq
  have pf : Proper G F f := fun u hu v hv => hf u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
  have lo : rk G F ≤ (F.image f).card := (color_minimum G F).2 ⟨f,pf,rfl⟩
  have sub : F.image f ⊆ (insert x F).image f := image_mono f (subset_insert _ _)
  have pal := eq_of_subset_of_card_le sub (by omega)
  refine ⟨f,pf,by rw [pal,eq,extra],?_,?_⟩
  · rw [pal]
    exact mem_image_of_mem f (mem_insert_self _ _)
  · exact fun t ht xt => hf t (mem_insert_of_mem ht) x (mem_insert_self _ _) xt.symm

#print axioms Free
#print axioms extend
#print axioms joint
#print axioms same
#print axioms existsFree
end E628.Lists
