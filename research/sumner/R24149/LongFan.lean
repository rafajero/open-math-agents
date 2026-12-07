import FanPath
import Dominate
import RouteBase
import MajorSeed
open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Short
open private adj_or_rev_tourn from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open private tour from CopyHall
namespace Sumner.Round49
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : Digraph V} [DecidableRel G.Adj] {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj]
def SixSupply : Prop :=
  ∀ (A : Digraph (Fin 6)) [DecidableRel A.Adj], A.IsTournament → ∀ bits : ℕ → Bool,
    ∃ f : Routes.Path6, ∀ k : Fin 5, step A (bits k.val) (f k.castSucc) (f k.succ)
theorem tailSix (route6 : SixSupply) (t : G.IsTournament) (H : Finset V) (sz : 6≤H.card) (bits : ℕ → Bool) :
    ∃ f : ℕ → V, (∀ k<6, f k∈H) ∧ (∀ k<6, ∀ l<6, f k=f l → k=l) ∧
      ∀ k<5, step G (bits k) (f k) (f (k+1)) := by
  classical
  let take : Fin 6 ↪ V := (Fin.castLEEmb (show 6≤Fintype.card ↥H by simpa using sz)).trans
      ((Fintype.equivFin ↥H).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have inH (i : Fin 6) : take i∈H := ((Fintype.equivFin ↥H).symm (Fin.castLE (by simpa using sz) i)).property
  let A : Digraph (Fin 6) := ⟨fun x y => G.Adj (take x) (take y)⟩
  let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.Adj _ _))
  have atour : A.IsTournament := ⟨fun x => t.1 _,fun x y h => t.2 _ _ (take.injective.ne h)⟩
  obtain ⟨route,steps⟩ := route6 A atour bits
  let f (k : ℕ) := take (route ⟨k%6,Nat.mod_lt _ (by decide)⟩)
  have finH (k) (_ : k<6) : f k∈H := inH _
  have fi (k) (hk : k<6) (l) (hl : l<6) (e : f k=f l) : k=l := by
    have q := congrArg Fin.val (route.injective (take.injective e))
    simpa [Nat.mod_eq_of_lt,hk,hl] using q
  have fe (k) (hk : k<5) : Sumner.Short.step G (bits k) (f k) (f (k+1)) := by
    have v := steps ⟨k,hk⟩
    have e1 : (⟨k%6,Nat.mod_lt _ (by decide)⟩ : Fin 6)=(⟨k,hk⟩ : Fin 5).castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(k+1)%6,Nat.mod_lt _ (by decide)⟩ : Fin 6)=(⟨k,hk⟩ : Fin 5).succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    cases eq : bits k <;> simpa [Sumner.Short.step,f,e1,e2,A,eq] using v
  exact ⟨f,finH,fi,fe⟩
theorem tailSeven (route6 : SixSupply) (t : G.IsTournament) (H : Finset V) (sz : 9≤H.card) (bits : ℕ → Bool) :
    ∃ f : ℕ → V, (∀ k<7, f k∈H) ∧ (∀ k<7, ∀ l<7, f k=f l → k=l) ∧
      ∀ k<6, step G (bits k) (f k) (f (k+1)) := by
  classical
  obtain ⟨A,sub,szA⟩ := exists_subset_card_eq sz
  obtain ⟨R,subR,small,hit⟩ := dominateNine (tour t (bits 5)) A szA
  have rem : 6≤(A\R).card := by rw [card_sdiff_of_subset subR,szA]; omega
  obtain ⟨g,mem,inj,edges⟩ := tailSix route6 t _ rem bits
  obtain ⟨z,hz,edge⟩ := hit (g 5) (mem 5 (by decide))
  let f (k : ℕ) := if k<6 then g k else z
  have ne (k) (hk : k<6) : g k≠z := fun eq => (mem_sdiff.mp (mem k hk)).2 (eq ▸ hz)
  refine ⟨f,?_,?_,?_⟩
  · intro k hk
    by_cases a : k<6 <;> simp only [f,a,↓reduceIte]
    · exact sub (mem_sdiff.mp (mem k a)).1
    · exact sub (subR hz)
  · intro k hk l hl h
    by_cases a : k<6 <;> by_cases b : l<6 <;> simp only [f,a,b,↓reduceIte] at h
    · exact inj _ a _ b h
    · exact (ne k a h).elim
    · exact (ne l b h.symm).elim
    · omega
  · intro k hk
    by_cases a : k<5
    · simpa [f,show k<6 by omega,show k+1<6 by omega] using edges k a
    · have eq : k=5 := by omega
      subst k
      cases b : bits 5 <;> simpa [step,f,signed,b] using edge
theorem growLongFan (route6 : SixSupply) (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (hs : semi G (Fintype.card W)) (i j : W) (ij : i≠j) (close : T.dist i j≤7)
    (b : Bool) (aligned : ∀ q, T.Adj i q → (signed D b).Adj i q)
    (x : V) (H : Finset V) (sz : 9≤H.card) (fans : ∀ y∈H, (signed G b).Adj x y) :
    ∃ F : D →g G, Function.Injective F ∧ F i=x ∧ F j∈H := by
  classical
  obtain ⟨p,_,len⟩ := ht.connected.exists_path_of_dist i j
  have pos : 0<p.length := by
    by_contra! h
    have zero : p.length=0 := by omega
    exact ij (SimpleGraph.Walk.eq_of_length_eq_zero zero)
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  obtain ⟨q,mem,inj,edges⟩ := tailSeven route6 t H sz (fun k => bits (k+1))
  let f : ℕ → V := fun k => match k with | 0 => x | j+1 => q j
  have out (k) (h : k<7) : x≠q k := by
    intro eq
    exact (tour t b).1 _ (eq ▸ fans _ (mem k h))
  have fi (k) (hk : k≤p.length) (l) (hl : l≤p.length) (eq : f k=f l) : k=l := by
    cases k with
    | zero => cases l with
      | zero => rfl
      | succ l => exact (out l (by omega) eq).elim
    | succ k => cases l with
      | zero => exact (out k (by omega) eq.symm).elim
      | succ l => exact congrArg Nat.succ (inj k (by omega) l (by omega) eq)
  have fe (k) (hk : k<p.length) : step G (bits k) (f k) (f (k+1)) := by
    cases k with
    | succ k => exact edges k (by omega)
    | zero =>
      have adj : T.Adj i (p.getVert 1) := by simpa using p.adj_getVert_succ pos
      have a := aligned _ adj
      have e := fans _ (mem 0 (by decide))
      cases b
      · have na : ¬D.Adj i (p.getVert 1) := fun h => (ho.2 _ _ adj).mp h a
        simpa [bits,step,f,na] using e
      · simpa [bits,step,f,show D.Adj i (p.getVert 1) from a] using e
  obtain ⟨F,injF,root,last⟩ := growRoute ht ho hs i j p len f fi fe
  refine ⟨F,injF,root,?_⟩
  rw [last]
  cases z : p.length with
  | zero => omega
  | succ k => exact mem k (by omega)
end Sumner.Round49
