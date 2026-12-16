import Side
import NoTri

/- Erdős 628 P28. Rafael Jerônimo (@rafajero) with Codex.
   Stability of the forced contact set. The colour interface is from
   @rautej1's proof of the R3.H2 reduction of @yuka30240. -/
namespace E628.Quiet
open Finset E628.Block E628.Partners E628.Rigid E628.Side
open TihanySeparator (paint lower)
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W A B S Y H R J : Finset V} {k : ℕ} {f : V → Fin 2} {i : Fin 2} {u v : V}

/-- A stable block seeing fewer than k points of a k-colourable set
can reuse one label on the whole block. -/
theorem spare (low : rk G Y ≤ k) (st : Stable G H)
    (contact : ∀ x ∈ H, ∀ y ∈ Y, G.Adj x y → y ∈ J) (small : J.card < k) :
    rk G (Y ∪ H) ≤ k := by
  have pos := lt_of_le_of_lt (Nat.zero_le _) small
  obtain ⟨g,hg,_,_⟩ := paint G pos univ (S:=Y) (by simpa [rk] using low)
  have room : (J.image g).card < (univ : Finset (Fin k)).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt small
  obtain ⟨c,_,miss⟩ := exists_mem_notMem_of_card_lt_card room
  have diff {x y : V} (xh : x ∈ H) (yy : y ∈ Y) (e : G.Adj x y) : g y ≠ c :=
    fun eq => miss (mem_image.mpr ⟨y,contact x xh y yy e,eq⟩)
  apply lower G (f:=fun x => if x ∈ H then c else g x)
  intro x hx y hy e
  by_cases xh : x ∈ H <;> by_cases yh : y ∈ H
  · exact False.elim (st x xh y yh e)
  · simpa only [if_pos xh,if_neg yh] using (diff xh ((mem_union.mp hy).resolve_right yh) e).symm
  · simpa only [if_neg xh,if_pos yh] using diff yh ((mem_union.mp hx).resolve_right xh) e.symm
  · simpa only [if_neg xh,if_neg yh] using
      hg x ((mem_union.mp hx).resolve_right xh) y ((mem_union.mp hy).resolve_right yh) e

omit [Fintype V] in
theorem addStable (st : Stable G R) (no : ∀ x ∈ R, ¬ G.Adj x u) :
    Stable G (insert u R) := by
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
  · exact e.ne rfl
  · exact no y b e.symm
  · exact no x a e
  · exact st x a y b e

/-- A stable block and two vertices with no common neighbour in that
block form a bipartite set, even if the two vertices are adjacent. -/
theorem pairLow (st : Stable G R)
    (no : ∀ r ∈ R, G.Adj r u → ¬ G.Adj r v) :
    rk G (R ∪ {u,v}) ≤ 2 := by
  classical
  let P := R.filter fun r => ¬ G.Adj r u
  let Q := R.filter fun r => G.Adj r u
  have small {T : Finset V} (tr : T ⊆ R) : Stable G T :=
    fun x hx y hy => st x (tr hx) y (tr hy)
  have hp : Stable G (insert u P) := addStable G (small (filter_subset _ _))
    (fun _ h => (mem_filter.mp h).2)
  have hq : Stable G (insert v Q) := addStable G (small (filter_subset _ _))
    (fun r h => no r (mem_filter.mp h).1 (mem_filter.mp h).2)
  have cover : R ∪ {u,v} ⊆ insert u P ∪ insert v Q := by
    intro x hx
    simp only [P,Q,mem_union,mem_insert,mem_singleton,mem_filter] at hx ⊢
    tauto
  exact ((rmono G cover).trans (runion G _ _)).trans
    (Nat.add_le_add (stableLow G hp) (stableLow G hq))

/-- An edge between two contacts with the same fixed class blocks
every two-colouring of A with those endpoints. -/
theorem pairHigh (fx : Fixed G A) (hf : TihanySeparator.Proper G A f)
    (hu : u ∈ U G A S f i) (hv : v ∈ U G A S f i) (e : G.Adj u v) :
    3 ≤ rk G (A ∪ {u,v}) := by
  by_contra! low
  obtain ⟨g,hg,_,_⟩ := paint G (by decide : 0 < 2) univ (S:=A ∪ {u,v})
    (by rw [card_univ,Fintype.card_fin]; exact Nat.le_of_lt_succ low)
  have eq := same G fx hf i hg u (mem_inter.mpr ⟨hu,mem_insert_self _ _⟩)
    v (mem_inter.mpr ⟨hv,mem_insert_of_mem (mem_singleton_self _)⟩)
  exact hg u (mem_union_right _ (mem_insert_self _ _))
    v (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) e eq

#print axioms spare
#print axioms addStable
#print axioms pairLow
#print axioms pairHigh

/-- At least seven contacts at a boundary of order at most eleven
leave at most four points for contacts from the opposite class. -/
theorem stable (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (aw : A ⊆ W) (anti : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (high : 7 ≤ rk G (W \ A)) (sz : (W \ (A ∪ B)).card ≤ 11)
    (fx : Fixed G A) (hf : TihanySeparator.Proper G A f)
    (nt : ∀ r ∈ A, ∀ u ∈ W, ∀ v ∈ W, G.Adj r u → G.Adj r v → ¬ G.Adj u v)
    (i : Fin 2) (large : 7 ≤ (U G A (W \ (A ∪ B)) f i).card) :
    Stable G (U G A (W \ (A ∪ B)) f i) := by
  let S := W \ (A ∪ B)
  let P := U G A S f i
  let R := A.filter fun x => f x = i
  let H := A.filter fun x => f x ≠ i
  have ps : P ⊆ S := sub G
  have sx : S ⊆ W \ A := by
    intro x hx
    simp only [S,mem_sdiff,mem_union] at hx ⊢
    tauto
  have pw : P ⊆ W := ps.trans sdiff_subset
  have small : (S \ P).card < 5 := by
    rw [card_sdiff_of_subset ps]
    change S.card ≤ 11 at sz
    change 7 ≤ P.card at large
    omega
  intro x hx y hy e
  have big := pairHigh G fx hf hx hy e
  have inc : A ∪ {x,y} ⊆ W :=
    union_subset aw (insert_subset (pw hx) (singleton_subset_iff.mpr (pw hy)))
  let T := W \ (A ∪ {x,y})
  have low : rk G T ≤ 5 := Nat.le_of_lt_succ (lowOutside G ns inc big)
  have sr : Stable G R := by
    intro r hr t ht edge
    obtain ⟨ra,ri⟩ := mem_filter.mp hr
    obtain ⟨ta,ti⟩ := mem_filter.mp ht
    exact hf r ra t ta edge (ri.trans ti.symm)
  have sh : Stable G H := by
    intro r hr t ht edge
    obtain ⟨ra,ri⟩ := mem_filter.mp hr
    obtain ⟨ta,ti⟩ := mem_filter.mp ht
    have ne := hf r ra t ta edge
    omega
  have contact : ∀ r ∈ H, ∀ z ∈ T, G.Adj r z → z ∈ S \ P := by
    intro r hr z hz edge
    obtain ⟨ra,ri⟩ := mem_filter.mp hr
    obtain ⟨zw,no⟩ := mem_sdiff.mp hz
    have zs : z ∈ S := mem_sdiff.mpr ⟨zw,fun m =>
      (mem_union.mp m).elim (fun a => no (mem_union_left _ a)) (fun b => anti r ra z b edge)⟩
    have sep := separate G ns aw high sx fx hf ri
    have seen : z ∈ U G A S f (f r) := (memU G).mpr ⟨zs,r,ra,rfl,edge⟩
    exact mem_sdiff.mpr ⟨zs,disjoint_left.mp sep seen⟩
  have l := spare G low sh contact small
  have r : rk G (R ∪ {x,y}) ≤ 2 := pairLow G sr
    (fun t ht tx ty => nt t (mem_filter.mp ht).1 x (pw hx) y (pw hy) tx ty e)
  have cover : W ⊆ (T ∪ H) ∪ (R ∪ {x,y}) := by
    intro z hz
    simp only [T,H,R,mem_sdiff,mem_union,mem_filter]
    tauto
  have bound := (rmono G cover).trans (runion G _ _)
  omega

#print axioms stable
end E628.Quiet
