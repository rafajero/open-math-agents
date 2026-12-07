import Routes
import GrowPairSix
import SeedCore
open private supply5 from SeedCore
open SimpleGraph Digraph Finset SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Short
open private adj_or_rev_tourn not_adj_rev_tourn from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Seven.Repair
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]

open Sumner.Repeated
theorem seedMajorSix (ht : T.IsTree) (ho : D.IsOrientation T) (t : G.IsTournament)
    (sign : Bool) (M : Finset W) (hm : M.card=4) (hw : Fintype.card W≤8)
    (H : Finset V) (sz : 6≤H.card) (hs : semi G (Fintype.card W+1)) :
    ∃ i∈M, ∃ j∈M, i≠j ∧ ∃ a∈M, ∃ b∈M, a≠i ∧ a≠j ∧ b≠i ∧ b≠j ∧ a≠b ∧
      ∃ f : D →g G, Function.Injective f ∧ f i∈H ∧ f j∈H ∧ (f a∈H ∨ ¬Block (signed G sign) (f a) (f b)) := by
  classical
  obtain ⟨i,hi,j,hj,ij,d⟩ := packPins ht.connected M 2 (by omega) (by omega)
  obtain ⟨p,_,len⟩ := ht.connected.exists_path_of_dist i j
  let bits (k : ℕ) := decide (D.Adj (p.getVert k) (p.getVert (k+1)))
  let take : Fin 6 ↪ V := (Fin.castLEEmb (show 6≤Fintype.card ↥H by simpa using sz)).trans
      ((Fintype.equivFin ↥H).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have inH (i : Fin 6) : take i∈H := ((Fintype.equivFin ↥H).symm (Fin.castLE (by simpa using sz) i)).property
  let A : Digraph (Fin 6) := ⟨fun x y => G.Adj (take x) (take y)⟩
  let _ : DecidableRel A.Adj := fun x y => inferInstanceAs (Decidable (G.Adj _ _))
  have atour : A.IsTournament := ⟨fun x => t.1 _,fun x y h => t.2 _ _ (take.injective.ne h)⟩
  obtain ⟨route,steps⟩ := Sumner.Six.Paths.finiteRoute A atour bits
  let f (k : ℕ) := take (route ⟨k%5,Nat.mod_lt _ (by decide)⟩)
  have finH (k) (_ : k<5) : f k∈H := inH _
  have fi (k) (hk : k<5) (l) (hl : l<5) (e : f k=f l) : k=l := by
    have q := congrArg Fin.val (route.injective (take.injective e))
    simpa [Nat.mod_eq_of_lt,hk,hl] using q
  have fe (k) (hk : k<4) : Sumner.Short.step G (bits k) (f k) (f (k+1)) := by
    have v := steps ⟨k,hk⟩
    have e1 : (⟨k%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=(⟨k,hk⟩ : Fin 4).castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have e2 : (⟨(k+1)%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)=(⟨k,hk⟩ : Fin 4).succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    cases eq : bits k <;> simpa [Sumner.Short.step,f,e1,e2,A,eq] using v
  let S := p.support.toFinset
  let g (w : W) := f (T.dist i w)
  have recov (w : W) (hw : w ∈ S) : p.getVert (T.dist i w) = w ∧ T.dist i w ≤ p.length := by
    obtain ⟨k,eq,bnd⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hw)
    subst w; rw [radial ht.connected p len bnd]; exact ⟨rfl,bnd⟩
  have inj : Set.InjOn g (↑S : Set W) := by
    intro x hx y hy h
    obtain ⟨rx,bx⟩ := recov x hx
    obtain ⟨ry,by'⟩ := recov y hy
    rw [←rx,←ry,fi _ (by omega) _ (by omega) h]
  have edges : ∀ x ∈ S, ∀ y ∈ S, D.Adj x y → G.Adj (g x) (g y) := by
    intro x hx y hy arc
    obtain ⟨rx,bx⟩ := recov x hx
    obtain ⟨ry,by'⟩ := recov y hy
    rcases ht.dist_eq_dist_add_one_of_adj i (ho.1 _ _ arc) with h|h
    · have na := (ho.2 _ _ (ho.1 _ _ arc)).mp arc
      have dirs : bits (T.dist i y) = false := by simp [bits,←h,rx,ry,na]
      have edge := fe (T.dist i y) (by omega)
      rw [dirs,←h] at edge; exact edge
    · have dirs : bits (T.dist i x) = true := by simp [bits,←h,rx,ry,arc]
      have edge := fe (T.dist i x) (by omega)
      rw [dirs,←h] at edge; exact edge
  have si : i ∈ S := List.mem_toFinset.mpr p.start_mem_support
  have sj : j ∈ S := List.mem_toFinset.mpr p.end_mem_support
  have conn : ∀ w ∈ S, ∃ q : T.Walk i w, ∀ z∈q.support, z∈S :=
    fun w h => ⟨p.takeUntil w (List.mem_toFinset.mp h),fun _ hz => List.mem_toFinset.mpr (p.support_takeUntil_subset_support _ hz)⟩
  have pins (F : D →g G) (ext : ∀ w∈S, F w=g w) : F i∈H ∧ F j∈H := by
    rw [ext i si,ext j sj]
    exact ⟨finH _ (by have := (recov i si).2; omega),finH _ (by omega)⟩
  let rest := (M.erase i).erase j
  have rc : rest.card=2 := by simp [rest,card_erase_of_mem,hi,hj,Ne.symm ij,hm]
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1<rest.card by omega)
  obtain ⟨aj,ha'⟩ := mem_erase.mp ha
  obtain ⟨bj,hb'⟩ := mem_erase.mp hb
  obtain ⟨ai,am⟩ := mem_erase.mp ha'
  obtain ⟨bi,bm⟩ := mem_erase.mp hb'
  refine ⟨i,hi,j,hj,ij,a,am,b,bm,ai,aj,bi,bj,ab,?_⟩
  by_cases aa : a∈S
  · obtain ⟨F,inj,ext⟩ := regrow ht ho (fun v => ⟨Nat.le_trans (by omega) (hs v).1,Nat.le_trans (by omega) (hs v).2⟩) i S si conn g inj edges
    exact ⟨F,inj,(pins F ext).1,(pins F ext).2,Or.inl (ext a aa ▸ finH _ (by have := (recov a aa).2; omega))⟩
  · obtain ⟨F,inj,ext,safe⟩ := growPair sign ht ho hs t a b ab i S si conn g inj (fun ha => (aa ha).elim) edges
    exact ⟨F,inj,(pins F ext).1,(pins F ext).2,Or.inr safe⟩
end Sumner.Seven.Repair
