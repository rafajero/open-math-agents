import Detour
/- Erdős 628 P47. Rafael Jerônimo (@rafajero) with Codex.
   A five-colour trace at a prescribed first-layer vertex. Uses
   Partners.forcedColors and cliquePalette, Escape.cliqueAdd and the
   colouring interface of @aptimass in R2. -/
namespace E628.Mark
open Finset E628.Block E628.Partners E628.Second
open OMA.R_Erdos628_erdos_628_R2 (color_minimum)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W S H T : Finset V} {v s z : V}

/-- A common neighbour of T adjacent to the marked point is in L.
Use nonemptiness of T to exclude the centre itself. -/
theorem locate (hs : S = nb G W v) (st : Stable G S) (he : H = W \ insert v S)
    (tl : T ⊆ layer G S H) (non : T.Nonempty) (ss : s ∈ S)
    (zw : z ∈ common G W T) (sz : G.Adj s z) : z ∈ common G (layer G S H) T := by
  obtain ⟨mem,all⟩ := (commonMem G).mp zw
  obtain ⟨w,no⟩ := mem_sdiff.mp mem
  have zh : z ∈ H := by
    rw [he]
    refine mem_sdiff.mpr ⟨w,fun h => ?_⟩
    rcases mem_insert.mp h with zv|zs
    · obtain ⟨x,xt⟩ := non
      have xh := ((Second.mem G).mp (tl xt)).1
      rw [he] at xh
      have e : G.Adj v x := zv ▸ all x xt
      have xs : x ∈ S := hs ▸ (nbMem G).mpr ⟨(mem_sdiff.mp xh).1,e⟩
      exact (mem_sdiff.mp xh).2 (mem_insert_of_mem xs)
    · exact st s ss z zs sz
  exact (commonMem G).mpr ⟨mem_sdiff.mpr ⟨(Second.mem G).mpr ⟨zh,s,ss,sz⟩,no⟩,all⟩

/-- All five colours used off the triangle occur on neighbours of s
among the common neighbours of the edge in the second layer. -/
theorem palette (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (hs : S = nb G W v) (st : Stable G S) (he : H = W \ insert v S)
    (tl : T ⊆ layer G S H) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    (ss : s ∈ S) (touch : ∀ x ∈ T, G.Adj s x) :
    let D := W \ insert s T
    let P := common G (layer G S H) T
    ∃ f : V → ℕ, Proper G D f ∧ (D.image f).card = 5 ∧
      P ⊆ D ∧ (nb G P s).image f = D.image f := by
  intro D P
  have sw := ((nbMem G).mp (hs ▸ ss)).1
  have sn : s ∉ T := fun h => (touch s h).ne rfl
  have hw : H ⊆ W := he ▸ sdiff_subset
  have tw : T ⊆ W := fun _ h => hw ((Second.mem G).mp (tl h)).1
  have co : s ∈ common G W T := (commonMem G).mpr ⟨mem_sdiff.mpr ⟨sw,sn⟩,touch⟩
  have rt : rk G (insert s T) = 3 := by
    rw [clRank G (Escape.cliqueAdd G cl co),card_insert_of_notMem sn,two]
  have sub := insert_subset sw tw
  have low : rk G D < 6 := lowOutside G ns sub rt.ge
  have up := runion G (insert s T) D
  rw [show insert s T ∪ D = W from union_sdiff_of_subset sub] at up
  obtain ⟨f,hf,eq⟩ := (color_minimum G D).1
  change (D.image f).card = rk G D at eq
  have pd : P ⊆ D := by
    intro x hx
    obtain ⟨xl,nt⟩ := mem_sdiff.mp ((commonMem G).mp hx).1
    have xh := ((Second.mem G).mp xl).1
    have xn : x ≠ s := by
      rw [he] at xh
      exact fun e => (mem_sdiff.mp xh).2 (mem_insert_of_mem (e.symm ▸ ss))
    exact mem_sdiff.mpr ⟨hw xh,fun h => nt ((mem_insert.mp h).resolve_left xn)⟩
  refine ⟨f,hf,by omega,pd,Subset.antisymm ?_ ?_⟩
  · exact image_mono _ (fun _ h => pd ((nbMem G).mp h).1)
  obtain ⟨g,hg,rg⟩ := (color_minimum G T).1
  change (T.image g).card = rk G T at rg
  rw [clRank G cl,two] at rg
  intro c hc
  obtain ⟨z,zr,sz,zc⟩ := forcedColors G (x:=s) (K:=T) (f:=f) (g:=g)
    (by omega : 6 + 3 = rk G W + 1) hf (eq.trans_lt low) hg (by omega) hc
  rw [(cliquePalette G cl rfl (g:=g) hg).1] at zr
  have zp := locate G hs st he tl (card_pos.mp (by omega)) ss zr sz
  exact mem_image.mpr ⟨z,(nbMem G).mpr ⟨zp,sz⟩,zc⟩

theorem marked (rank : rk G W = 8) (ns : ¬ Split G W 6 3) (vw : v ∈ W)
    (hs : S = nb G W v) (st : Stable G S) (he : H = W \ insert v S)
    (tl : T ⊆ layer G S H) (cl : G.IsClique (T : Set V)) (two : T.card = 2)
    (ss : s ∈ S) (touch : ∀ x ∈ T, G.Adj s x) :
    let P := common G (layer G S H) T
    ∃ f : V → ℕ, ∃ R : Finset ℕ, R.card = 5 ∧ f v ∈ R ∧ P.image f ⊆ R ∧ (nb G P s).image f = R ∧
      ∀ t ∈ S, t ≠ s → f t ∈ R ∧ f t ≠ f v ∧ f t ∉ (nb G P t).image f := by
  intro P
  let D := W \ insert s T
  obtain ⟨f,hf,sz,pd,pal⟩ := palette G rank ns hs st he tl cl two ss touch
  have out {x : V} (m : x ∈ insert v S) : x ∉ T := by
    intro xt
    have xh := ((Second.mem G).mp (tl xt)).1
    rw [he] at xh
    exact (mem_sdiff.mp xh).2 m
  have vs := ((nbMem G).mp (hs ▸ ss)).2
  have vd : v ∈ D := mem_sdiff.mpr ⟨vw,fun h =>
    (mem_insert.mp h).elim vs.ne (out (mem_insert_self _ _))⟩
  refine ⟨f,D.image f,sz,mem_image_of_mem _ vd,image_subset_image pd,pal,?_⟩
  intro t ts ne
  obtain ⟨tw,vt⟩ := (nbMem G).mp (hs ▸ ts)
  have td : t ∈ D := mem_sdiff.mpr ⟨tw,fun h =>
    (mem_insert.mp h).elim ne (out (mem_insert_of_mem ts))⟩
  refine ⟨mem_image_of_mem _ td,hf _ td _ vd vt.symm,?_⟩
  intro hit
  obtain ⟨x,hx,e⟩ := mem_image.mp hit
  obtain ⟨xp,tx⟩ := (nbMem G).mp hx
  exact hf _ (pd xp) _ td tx.symm e

#print axioms locate
#print axioms palette
#print axioms marked
end E628.Mark
