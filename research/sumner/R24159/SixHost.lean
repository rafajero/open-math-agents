import TwoRoots
import SixCut
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49 Sumner.Round54 Sumner.Round55 Sumner.Round56
open private exists_outDeg_ge_n_sub_one degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
open Sumner.Round58
open private highExists from SelectCore
namespace Sumner.Round59
def InPolar (E : Edges) (v : Nat) := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V=20 → G.IsTournament → Polar G → Embeds (sixGraph 5 E v) G
def AtFive (E : Edges) (v : Nat) := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V=20 → G.IsTournament → semi G 5 → ¬semi G 6 → Embeds (sixGraph 5 E v) G
theorem atDegree {E v} {c : Cut} {d : Nat} (cert : cut6 c 5 E v d=true) {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (sz : Fintype.card V=20) (t : G.IsTournament)
    (x : V) (deg : degreeS G true x=d) : Embeds (sixGraph 5 E v) G := by
  obtain ⟨a,b,⟨p⟩⟩ := sound6 cert
  have q := degree_sum_finset t univ x (mem_univ _)
  rw [card_univ,sz] at q
  change degreeS G true x+degreeS G false x=19 at q
  apply splitEmbedding _ G t p.root x p.side p.same p.incoming p.outgoing
  intro bit
  let N := univ.filter ((signed G bit).Adj x)
  have room : (if bit then c.right.h else c.left.h)≤Fintype.card ↥N := by
    rw [Fintype.card_coe]; cases bit
    · change c.left.h≤degreeS G false x; omega
    · change c.right.h≤degreeS G true x; omega
  exact monoBound (p.branches bit) room (restrict G N) (subTour t N) rfl
theorem extraCut {E v} (c : Cut) (b : Bool) (ok : cut6 c 5 E v (if b then 14 else 5)=true) : InPolar E v := by
  intro V _ _ G _ sz t p
  obtain ⟨x,y,dx,dy,_⟩ := bridge G sz t p
  cases b
  · exact atDegree ok G sz t x dx
  · exact atDegree ok G sz t y dy
instance (E : Edges) (v : Nat) : DecidableRel (sixGraph 5 E v).Adj := by
  rintro (i|i) (j|j) <;> first | exact isFalse id | exact (inferInstanceAs (Decidable (_ ∈ E))) | exact (inferInstanceAs (Decidable (_ = _)))
theorem finish {U : Type} {D : Digraph U} {l r : U} {E v} (f : (Fin 5 ⊕ Fin 6) → U)
    (inj : ∀ i j,f i=f j → i=j) (maps : ∀ i j,(sixGraph 5 E v).Adj i j → D.Adj (f i) (f j))
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} {x y n} (p : Placed D G x y l r n) :
    Embeds (sixGraph 5 E v) G := ⟨⟨fun i => p.f (f i),fun {i j} a => p.f.map_adj' (maps i j a)⟩,p.inj.comp (fun _ _ => inj _ _)⟩
def band : Nat → List Nat
  | 0 => [5,14]
  | 1 => [10,11,12,13,14]
  | 2 => [5,6,7,8,9]
  | _ => [6,7,8,9,10,11,12,13]
def useCuts (E : Edges) (v mode : Nat) (cs : List Cut) :=
  cs.all (fun c => cut6 c 5 E v c.right.h) &&
  (band mode).all (fun d => cs.any (fun c => decide (c.left.h+d<20 ∧ c.right.h≤d)))
theorem useRows {E v m cs} (ok : useCuts E v m cs=true) (pol : 2<m → InPolar E v) : AtFive E v := by
  intro V _ _ G _ sz t lo ex
  obtain ⟨checked,good⟩ := Bool.and_eq_true_iff.mp ok
  have total (x : V) : degreeS G true x+degreeS G false x=19 := by
    have h := degree_sum_finset t univ x (mem_univ _); rwa [card_univ,sz] at h
  have rg (x : V) : 5≤degreeS G true x ∧ degreeS G true x≤14 := by
    have a := lo x; change 5≤degreeS G true x ∧ 5≤degreeS G false x at a
    have := total x; omega
  have run (x : V) (mem : degreeS G true x ∈ band m) : Embeds (sixGraph 5 E v) G := by
    obtain ⟨c,hc,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp good _ mem)
    have hold := List.all_eq_true.mp checked _ hc
    apply atDegree (c:=c) (d:=degreeS G true x) _ G sz t x rfl
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hold).1,h⟩
  rcases m with _|m
  · by_contra no
    apply ex; intro x
    have hn : degreeS G true x≠5 := fun h => no (run x (by simp [h,band]))
    have hm : degreeS G true x≠14 := fun h => no (run x (by simp [h,band]))
    have := rg x; have := total x
    change 6≤degreeS G true x ∧ 6≤degreeS G false x; omega
  rcases m with _|m
  · obtain ⟨x,h⟩ := highExists (n:=11) (by decide) sz t true
    change 10≤degreeS G true x at h
    apply run x; have := rg x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  rcases m with _|m
  · obtain ⟨x,h⟩ := highExists (n:=11) (by decide) sz t false
    change 10≤degreeS G false x at h
    apply run x; have := rg x; have := total x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega
  by_cases h : Polar G
  · exact pol (by omega) G sz t h
  · unfold Polar at h; push_neg at h
    obtain ⟨x,l,r⟩ := h
    apply run x; have := rg x; simp only [band,List.mem_cons,List.not_mem_nil,or_false]; omega

structure Verified (E : Edges) where
  keys : Keys
  proof : ∀ v,keys.find v=some v → AtFive E v
def empty (E : Edges) : Verified E := ⟨.nil,by intro v h; simp [Keys.find] at h⟩
def insert {E} (v m : Nat) (cs : List Cut) (ok : useCuts E v m cs=true) (pol : 2<m → InPolar E v)
    (l r : Verified E) : Verified E := ⟨.node v l.keys r.keys,by
  intro j h
  simp only [Keys.find] at h
  split at h
  · rename_i eq; subst j; intro V _ _ G _ sz t lo ex; exact useRows ok pol G sz t lo ex
  · split at h
    · intro V _ _ G _ sz t lo ex; exact l.proof _ h G sz t lo ex
    · intro V _ _ G _ sz t lo ex; exact r.proof _ h G sz t lo ex⟩
end Sumner.Round59
