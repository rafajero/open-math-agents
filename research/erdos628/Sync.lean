import Partners

/- Erdős 628 P16. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary partition criteria using the colour interface of @aptimass
   and E628-25 (Partners.forcedColors). -/
namespace E628.Sync

open Finset E628.Block E628.Partners OMA.R_Erdos628_erdos_628_R2
  OMA.R_Erdos628_erdos_628_R2_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {W C F : Finset V} {a : ℕ} {t s x : V} {f g h : V → ℕ}

def Profile (C : Finset V) (t : V) (g : V → ℕ) : Prop :=
  t ∈ C ∧ Proper G (C.erase t) g ∧ ((C.erase t).image g).card < 3

/-- Outside neighbours of the deleted vertex seeing the entire remaining palette. -/
noncomputable def R (W C : Finset V) (t : V) (g : V → ℕ) : Finset V :=
  nb G (sig G (C.erase t) (W \ C) g) t

def HitsAll (W C I : Finset V) : Prop :=
  ∀ t g, Profile G C t g → ∃ x ∈ I, x ∈ R G W C t g

omit [Fintype V] in
theorem rSub : R G W C t g ⊆ W \ C :=
  fun _ hz => ((sigMem G).mp ((nbMem G).mp hz).1).1

theorem profileRank (hi : 3 ≤ rk G C) (p : Profile G C t g) : rk G C = 3 := by
  have upper := runion G {t} (C.erase t)
  rw [singleton_union,insert_erase p.1] at upper
  have one := rankSmall G (rk G) (color_minimum G) {t}
  rw [card_singleton] at one
  have small : rk G (C.erase t) < 3 :=
    lt_of_le_of_lt ((color_minimum G _).2 ⟨g,p.2.1,rfl⟩) p.2.2
  omega

/-- The same outside colouring works for every profile, including
different colourings of a single deletion. -/
theorem profileImage (bal : a + 3 = rk G W + 1)
    (hf : Proper G (W \ C) f) (size : ((W \ C).image f).card < a)
    (p : Profile G C t g) : (R G W C t g).image f = (W \ C).image f := by
  refine Subset.antisymm (image_subset_image (rSub G)) ?_
  intro c hc
  have restore := insert_erase p.1
  obtain ⟨z,hz,tz,fc⟩ := forcedColors G (x := t) (K := C.erase t) (f := f) (c := c)
    bal (by rw [restore]; exact hf) (by rw [restore]; exact size) p.2.1 p.2.2
    (by rw [restore]; exact hc)
  obtain ⟨zo,hit⟩ := (sigMem G).mp hz
  have zx : z ∈ W \ C := by
    rw [← restore]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp zo).1,fun m =>
      (mem_insert.mp m).elim tz.symm.ne (mem_sdiff.mp zo).2⟩
  exact mem_image.mpr ⟨z,(nbMem G).mpr ⟨(sigMem G).mpr ⟨zx,hit⟩,tz⟩,fc⟩

/-- Every colour is a stable transversal, even with the rank saving of a Class. -/
theorem synchronized (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (cw : C ⊆ W) (rc : rk G C = 3) :
    ∃ f : V → ℕ, Proper G (W \ C) f ∧ ((W \ C).image f).card = a - 1 ∧
      ∀ c ∈ (W \ C).image f, let I := (W \ C).filter fun x => f x = c
                            Class G (W \ C) I a ∧ HitsAll G W C I := by
  have lo := lowOutside G ns cw rc.ge
  have bound := runion G (W \ C) C
  rw [sdiff_union_of_subset cw,rc] at bound
  obtain ⟨f,hf,eq⟩ := (color_minimum G (W \ C)).1
  change ((W \ C).image f).card = rk G (W \ C) at eq
  refine ⟨f,hf,by omega,?_⟩
  intro c hc
  refine ⟨colorClass G hf (eq.trans_lt lo) hc,?_⟩
  intro t g p
  rw [← profileImage G bal hf (eq.trans_lt lo) p] at hc
  obtain ⟨z,hz,fc⟩ := mem_image.mp hc
  exact ⟨z,mem_filter.mpr ⟨rSub G hz,fc⟩,hz⟩

#print axioms Profile
#print axioms R
#print axioms HitsAll
#print axioms rSub
#print axioms profileRank
#print axioms profileImage
#print axioms synchronized

/-- Deleting F leaves at least a−1−|F| pairwise disjoint stable transversals.
They are whole classes of the original colouring, so the rank saving persists. -/
theorem packAway (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (cw : C ⊆ W) (rc : rk G C = 3) (F : Finset V) :
    ∃ (D : Finset ℕ) (I : ℕ → Finset V), a - 1 - F.card ≤ D.card ∧
      (D : Set ℕ).PairwiseDisjoint I ∧
      ∀ c ∈ D, (I c).Nonempty ∧ Disjoint (I c) F ∧
        Class G (W \ C) (I c) a ∧ HitsAll G W C (I c) := by
  obtain ⟨f,_,eq,all⟩ := synchronized G bal ns cw rc
  let D := (W \ C).image f \ F.image f
  let I := fun c => (W \ C).filter fun x => f x = c
  refine ⟨D,I,?_,?_,?_⟩
  · have bound := le_card_sdiff (F.image f) ((W \ C).image f)
    rw [eq] at bound
    exact (Nat.sub_le_sub_left card_image_le _).trans bound
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj =>
      ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  · intro c hc
    obtain ⟨used,free⟩ := mem_sdiff.mp hc
    refine ⟨?_,disjoint_left.mpr ?_,all c used⟩
    · obtain ⟨x,hx,ex⟩ := mem_image.mp used
      exact ⟨x,mem_filter.mpr ⟨hx,ex⟩⟩
    · exact fun x hx xf => free (mem_image.mpr ⟨x,xf,(mem_filter.mp hx).2⟩)

theorem classAway (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (cw : C ⊆ W) (rc : rk G C = 3) (small : F.card < a - 1) :
    ∃ I, Disjoint I F ∧ Class G (W \ C) I a ∧ HitsAll G W C I := by
  obtain ⟨D,I,bound,_,all⟩ := packAway G bal ns cw rc F
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ⟨I c,(all c hc).2⟩

/-- A small set meeting every stable transversal certifies the partition. -/
theorem splitBottleneck (bal : a + 3 = rk G W + 1) (cw : C ⊆ W)
    (rc : rk G C = 3) (small : F.card < a - 1)
    (block : ∀ I ⊆ W \ C, Stable G I → HitsAll G W C I → ¬ Disjoint I F) :
    Split G W a 3 := by
  by_contra ns
  obtain ⟨I,d,cl,all⟩ := classAway G bal ns cw rc small
  exact block I cl.1 cl.2.1 all d

/-- In particular the two remaining sets cannot be completely joined.
No assumption of disjointness, or of distinct deleted vertices, is needed. -/
theorem splitPair (bal : a + 3 = rk G W + 1) (cw : C ⊆ W)
    (hi : 3 ≤ rk G C) (p : Profile G C t g) (q : Profile G C s h)
    (small : F.card < a - 1)
    (block : ∀ u ∈ R G W C t g \ F, ∀ v ∈ R G W C s h \ F, G.Adj u v) :
    Split G W a 3 := by
  apply splitBottleneck G bal cw (profileRank G hi p) small
  intro I _ st all d
  obtain ⟨u,ui,ur⟩ := all t g p
  obtain ⟨v,vi,vr⟩ := all s h q
  exact st u ui v vi (block u (mem_sdiff.mpr ⟨ur,disjoint_left.mp d ui⟩)
    v (mem_sdiff.mpr ⟨vr,disjoint_left.mp d vi⟩))

#print axioms packAway
#print axioms classAway
#print axioms splitBottleneck
#print axioms splitPair

/-- For an extremal profile each outside colour has a unique representative. -/
theorem tightInj (bal : a + 3 = rk G W + 1) (p : Profile G C t g)
    (hf : Proper G (W \ C) f) (size : ((W \ C).image f).card < a)
    (eq : ((W \ C).image f).card = a - 1)
    (tight : (R G W C t g).card = a - 1) :
    Set.InjOn f (R G W C t g : Set V) := by
  apply injOn_of_card_image_eq
  rw [profileImage G bal hf size p,eq,tight]

/-- Each tight representative extends to a stable transversal for *all*
profiles, with every other representative from its own profile excluded. -/
theorem tightClass (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (cw : C ⊆ W) (hi : 3 ≤ rk G C) (p : Profile G C t g)
    (tight : (R G W C t g).card = a - 1) (hx : x ∈ R G W C t g) :
    ∃ I, Class G (W \ C) I a ∧ HitsAll G W C I ∧ I ∩ R G W C t g = {x} := by
  have small : ((R G W C t g).erase x).card < a - 1 := by
    rw [← tight]
    exact card_erase_lt_of_mem hx
  obtain ⟨I,d,cl,all⟩ := classAway G bal ns cw (profileRank G hi p) small
  have sub : I ∩ R G W C t g ⊆ {x} := by
    intro y hy
    obtain ⟨yi,yr⟩ := mem_inter.mp hy
    exact mem_singleton.mpr (by
      by_contra ne
      exact disjoint_left.mp d yi (mem_erase.mpr ⟨ne,yr⟩))
  obtain ⟨y,yi,yr⟩ := all t g p
  have mem := mem_inter.mpr ⟨yi,yr⟩
  have e := mem_singleton.mp (sub mem)
  exact ⟨I,cl,all,Subset.antisymm sub (singleton_subset_iff.mpr (e ▸ mem))⟩

theorem tightCompatible (bal : a + 3 = rk G W + 1) (ns : ¬ Split G W a 3)
    (cw : C ⊆ W) (hi : 3 ≤ rk G C) (p : Profile G C t g)
    (tight : (R G W C t g).card = a - 1) (hx : x ∈ R G W C t g)
    (q : Profile G C s h) : ∃ y ∈ R G W C s h, ¬ G.Adj x y := by
  obtain ⟨I,cl,all,eq⟩ := tightClass G bal ns cw hi p tight hx
  have xi : x ∈ I := (mem_inter.mp (eq.symm ▸ mem_singleton_self x :
    x ∈ I ∩ R G W C t g)).1
  obtain ⟨y,yi,yr⟩ := all s h q
  exact ⟨y,yr,cl.2.1 x xi y yi⟩

#print axioms tightInj
#print axioms tightClass
#print axioms tightCompatible
end E628.Sync
