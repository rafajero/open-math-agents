import TrioGlobal
/- Erdős 628, P62. Rafael Jerônimo (@rafajero) with Codex.
   Auxiliary lemmas, no claim to the general conjecture. -/
namespace E628.Trio
open Finset E628.Cross E628.Block E628.Partners E628.Escape E628.EdgeHull E628.ShortSide
open E628.SameRow E628.Sync
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
variable {W K J R Y D A B C T I U Q H X L Z : Finset V} {u v x y z a b : V} {s t : ℕ}
variable {g h : V → ℕ} {P : Finset V → V → ℕ} {B₀ : Finset V → Finset V}
variable {f : V → Fin 5} {i j k : Fin 5} {S : Finset (Fin 5)} {M : Finset (Finset V)}
variable [Fintype V]

open ActiveLayer

noncomputable def outSide (G : SimpleGraph V) (W K : Finset V) (a : V) :=
  active G W a ∩ far G W K

theorem sideLarge (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (aw : a ∈ W) (bw : b ∈ W) (adj : G.Adj a b) (ur : u ∈ common G W {a,b}) :
    26 ≤ (outSide G W {a,b} a).card + (common G W {a,b}).card := by
  have uc := (commonMem G).mp ur
  have act : b ∈ active G W a := (ActiveLayer.mem G).mpr
    ⟨bw,adj,u,(mem_sdiff.mp uc.1).1,(uc.2 a (by simp)).symm,uc.2 b (by simp)⟩
  have big := Link.twentySeven G (Link.systemOf G rank ns cap aw) ⟨b,act⟩
  have sub : (active G W a).erase b ⊆ outSide G W {a,b} a ∪ common G W {a,b} := by
    intro x i
    obtain ⟨xb,h⟩ := mem_erase.mp i
    obtain ⟨xw,ax,_⟩ := (ActiveLayer.mem G).mp h
    by_cases m : x ∈ common G W {a,b}
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_inter.mpr ⟨h,mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨xw,by simp [ax.ne.symm,xb]⟩,m⟩⟩)
  have n := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem act] at n
  omega

def Floor (W : Finset V) (s : ℕ) : Prop :=
  ∀ t ∈ W, ∀ y ∈ active G W t, s ≤ (nb G (active G W t) y).card

theorem baseline (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4) : Floor G W 14 :=
  fun _ tw _ ya => (Link.edgeInfo G rank ns cap tw ya).1

theorem sides (fl : Floor G W s) (rank : rk G W = 8) (ns : ¬ Split G W 6 3)
    (cap : ∀ T ⊆ W, G.IsClique (T : Set V) → T.card ≤ 4)
    (kw : K ⊆ W) (ck : G.IsClique (K : Set V)) (two : K.card = 2)
    (ur : u ∈ common G W K) :
    ∃ A ⊆ far G W K, 52 ≤ A.card + 2*(common G W K).card ∧
      ∀ y ∈ A, s - 1 ≤ (aligned G K ((common G W K).erase u) y).card +
        (aligned G K (far G W K) y).card := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  have ma : a ∈ ({a,b} : Finset V) := by simp
  have mb : b ∈ ({a,b} : Finset V) := by simp
  have ab := ck ma mb ne
  have l := sideLarge G rank ns cap (kw ma) (kw mb) ab ur
  have r := sideLarge G rank ns cap (kw mb) (kw ma) ab.symm (u:=u) (by rw [pair_comm];exact ur)
  rw [pair_comm b a] at r
  let K : Finset V := {a,b}
  let M := outSide G W K
  have dis : Disjoint (M a) (M b) := by
    apply disjoint_left.mpr
    intro y i j
    have aa := ((ActiveLayer.mem G).mp (mem_inter.mp i).1).2.1
    have bb := ((ActiveLayer.mem G).mp (mem_inter.mp j).1).2.1
    have h := mem_sdiff.mp (mem_inter.mp i).2
    apply h.2
    refine (commonMem G).mpr ⟨h.1,?_⟩
    intro v m
    rcases mem_insert.mp m with e|e
    · rw [e];exact aa.symm
    rw [mem_singleton.mp e];exact bb.symm
  refine ⟨M a ∪ M b,union_subset inter_subset_right inter_subset_right,?_,?_⟩
  · rw [card_union_of_disjoint dis];unfold M K;omega
  intro y i
  have get : ∃ t ∈ K, y ∈ M t := (mem_union.mp i).elim
    (fun h => ⟨a,ma,h⟩) (fun h => ⟨b,mb,h⟩)
  obtain ⟨t,tk,p⟩ := get
  obtain ⟨ya,yy⟩ := mem_inter.mp p
  have ty := ((ActiveLayer.mem G).mp ya).2.1
  let L := nb G (active G W t) y
  have n : s ≤ L.card := fl t (kw tk) y ya
  have sub : L.erase u ⊆ aligned G K ((common G W K).erase u) y ∪ aligned G K (far G W K) y := by
    intro x h
    obtain ⟨xu,j⟩ := mem_erase.mp h
    obtain ⟨xa,yx⟩ := (nbMem G).mp j
    obtain ⟨xw,tx,_⟩ := (ActiveLayer.mem G).mp xa
    by_cases m : x ∈ common G W K
    · exact mem_union_left _ ((entry G).mpr ⟨mem_erase.mpr ⟨xu,m⟩,yx,t,tk,ty.symm,tx.symm⟩)
    have xk : x ∉ K := by
      intro k
      have eq := eq_of_subset_of_card_le (insert_subset tk (singleton_subset_iff.mpr k))
        (show K.card ≤ ({t,x} : Finset V).card by rw [two,card_pair tx.ne])
      refine (mem_sdiff.mp yy).2 ((commonMem G).mpr ⟨(mem_sdiff.mp yy).1,?_⟩)
      rw [← eq]
      intro v k'
      rcases mem_insert.mp k' with e|e
      · rw [e];exact ty.symm
      rwa [mem_singleton.mp e]
    exact mem_union_right _ ((entry G).mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xw,xk⟩,m⟩,
      yx,t,tk,ty.symm,tx.symm⟩)
  have c := (card_le_card sub).trans (card_union_le _ _)
  by_cases h : u ∈ L
  · rw [card_erase_of_mem h] at c
    unfold K at c;omega
  rw [erase_eq_of_notMem h] at c
  unfold K at c;omega

#print axioms sideLarge
#print axioms baseline
#print axioms sides
end E628.Trio
