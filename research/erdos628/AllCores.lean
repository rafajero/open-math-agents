import PinnedEdge
/- Erdős 628 P57. Rafael Jerônimo (@rafajero) with Codex.
   A single family of colourings works simultaneously on every core. -/
namespace E628.AllCores
open Finset E628.Block E628.Partners E628.Escape E628.EdgeHull E628.PinnedEdge
open E628.ExchangeRoute
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W K J D I : Finset V} {u v : V} {f g : V → Fin 5}

theorem robust (rank : rk G W = 8) (two : K.card = 2)
    (iy : I ⊆ far G W K) (si : Stable G I)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f)
    (hg : TihanySeparator.Proper G ((W \ K).erase v) g)
    (π : Equiv.Perm (Fin 5)) :
    Relation.ReflTransGen (Step G ((W \ K) \ I) u v f (π ∘ g)) u v :=
  route G sdiff_subset (shield G (a:=6) rank two iy si) hf hg π

/-- No pair of such five-colourings can be disconnected by a cut of
agreement vertices after restricting to an arbitrary induced six-core. -/
theorem family (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2) :
    ∃ F : V → V → Fin 5,
      (∀ u ∈ common G W K, TihanySeparator.Proper G ((W \ K).erase u) (F u)) ∧
      ∀ C ⊆ W \ K, 6 ≤ rk G C → common G W K ⊆ C ∧
        ∀ u ∈ common G W K, ∀ v ∈ common G W K, ∀ π : Equiv.Perm (Fin 5),
          Relation.ReflTransGen (Step G C u v (F u) (π ∘ F v)) u v := by
  obtain ⟨F,hf⟩ := prepare G rank ns kw ck two
  exact ⟨F,hf,fun _ cj high => ⟨pinned G ns kw ck two cj high,
    fun u ur v vr π => route G cj high (hf u ur) (hf v vr) π⟩⟩

theorem inside (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ D ⊆ W, G.IsClique (D : Set V) → D.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (iy : I ⊆ far G W K) (si : Stable G I) :
    ∃ C ⊆ W \ K, Critical G C 6 ∧ common G W K ⊆ C ∧ Disjoint C I ∧
      3 ≤ rk G (C ∩ far G W K) := by
  obtain ⟨C,cj,cc,d⟩ := CoreIntersection.extract G (shield G (a:=6) rank two iy si)
  have sub : C ⊆ common G W K ∪ (C ∩ far G W K) := by
    intro t tc
    by_cases x : t ∈ common G W K
    · exact mem_union_left _ x
    exact mem_union_right _ (mem_inter.mpr ⟨tc,mem_sdiff.mpr ⟨cj tc,x⟩⟩)
  have big := (rmono G sub).trans (runion G _ _)
  have sm := (EdgeThree.three G rank ns cap kw ck two).1
  rw [cc.1] at big
  exact ⟨C,cj,cc,pinned G ns kw ck two cj cc.1.ge,d,by omega⟩

theorem full (high : 5 ≤ rk G D) (hf : TihanySeparator.Proper G D f) :
    D.image f = univ := by
  have lo : rk G D ≤ (D.image f).card := TihanyCompression.lower G hf
  exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; omega)

theorem force (rank : rk G W = 8) (kw : K ⊆ W) (ck : G.IsClique (K : Set V))
    (two : K.card = 2) (ur : u ∈ common G W K)
    (hf : TihanySeparator.Proper G ((W \ K).erase u) f) (i : Fin 5) :
    ∃ x ∈ common G W K, G.Adj u x ∧ f x = i := by
  obtain ⟨s,t⟩ := triple G kw ck two ur
  have lo := runion G (insert u K) (W \ insert u K)
  rw [union_sdiff_of_subset s,t,← remove] at lo
  have eq := full G (by omega) hf
  obtain ⟨y,hy,ey⟩ := mem_image.mp (show i ∈ ((W \ K).erase u).image f by rw [eq];simp)
  rw [remove] at hf hy
  let h := fun x => (f x).val
  have ph : Proper G (W \ insert u K) h :=
    fun _ z _ p e k => hf _ z _ p e (Fin.ext k)
  have sz : ((W \ insert u K).image h).card < 6 := by
    have l := card_image_le (s:= (W \ insert u K).image f) (f:=Fin.val)
    rw [image_image] at l
    have up := card_le_univ ((W \ insert u K).image f)
    rw [Fintype.card_fin] at up
    exact Nat.lt_succ_of_le (l.trans up)
  obtain ⟨p,hp,n⟩ := (OMA.R_Erdos628_erdos_628_R2.color_minimum G K).1
  change (K.image p).card = rk G K at n
  rw [clRank G ck,two] at n
  obtain ⟨x,hx,ux,ex⟩ := forcedColors G (a:=6) (b:=3) (by omega) ph sz hp (by omega)
    (mem_image_of_mem h hy)
  rw [(cliquePalette G (b:=3) ck (by omega) hp).1] at hx
  exact ⟨x,hx,ux,(Fin.ext ex).trans ey⟩
#print axioms robust
#print axioms family
#print axioms inside
#print axioms full
#print axioms force
end E628.AllCores
