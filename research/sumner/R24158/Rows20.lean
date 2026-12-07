import TwoRoots
import RowSound
open Finset Digraph SumnerUniversalTournamentConjecture Sumner.Eight.Helpers Sumner.Repeated Sumner.Round49 Sumner.Round54 Sumner.Round55 Sumner.Round56
open private exists_outDeg_ge_n_sub_one degree_sum_finset from OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1
namespace Sumner.Round58
def InPolar (E : Edges) (v : Nat) := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V=20 → G.IsTournament → Polar G → Embeds (rowGraph 6 E v) G
def AtFive (E : Edges) (v : Nat) := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V=20 → G.IsTournament → semi G 5 → ¬semi G 6 → Embeds (rowGraph 6 E v) G
theorem atDegree {E v} {c : Cut} {d : Nat} (cert : c.check 6 E v d=true) {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (sz : Fintype.card V=20) (t : G.IsTournament)
    (x : V) (deg : degreeS G true x=d) : Embeds (rowGraph 6 E v) G := by
  obtain ⟨a,b,⟨p⟩⟩ := c.sound cert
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
theorem extraCut {E v} (c : Cut) (b : Bool) (ok : c.check 6 E v (if b then 14 else 5)=true) : InPolar E v := by
  intro V _ _ G _ sz t p
  obtain ⟨x,y,dx,dy,_⟩ := bridge G sz t p
  cases b
  · exact atDegree ok G sz t x dx
  · exact atDegree ok G sz t y dy
instance (E : Edges) (v : Nat) : DecidableRel (rowGraph 6 E v).Adj := by
  rintro (i|i) (j|j) <;> first | exact isFalse id | exact (inferInstanceAs (Decidable (_ ∈ E))) | exact (inferInstanceAs (Decidable (_ = _)))
theorem finish {U : Type} {D : Digraph U} {l r : U} {E v} (f : (Fin 6 ⊕ Fin 5) → U)
    (inj : ∀ i j,f i=f j → i=j) (maps : ∀ i j,(rowGraph 6 E v).Adj i j → D.Adj (f i) (f j))
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} {x y n} (p : Placed D G x y l r n) :
    Embeds (rowGraph 6 E v) G := ⟨⟨fun i => p.f (f i),fun {i j} a => p.f.map_adj' (maps i j a)⟩,p.inj.comp (fun _ _ => inj _ _)⟩
def alternatives : Witness → List (Nat × Cut)
  | .ends a b => [(6,a),(13,b)]
  | .upper a b c d => [(10,a),(11,b),(12,c),(13,d)]
def fits20 (w : Witness) (d : Nat) := (alternatives w).any fun z => decide (z.2.left.h+d<20 ∧ z.2.right.h≤d)
theorem original {w : Witness} {E v} (ok : w.check 6 E v=true) {z} (hz : z∈alternatives w) :
    z.2.check 6 E v z.1=true := by
  cases w <;> simp only [Witness.check,Bool.and_eq_true] at ok <;> simp [alternatives] at hz
  · rcases hz with rfl|rfl <;> first | exact ok.1 | exact ok.2
  · rcases hz with rfl|rfl|rfl|rfl <;> first | exact ok.1.1.1 | exact ok.1.1.2 | exact ok.1.2 | exact ok.2
def pass20 (hard : List Nat) (v : Nat) (w : Witness) :=
  (fits20 w 5 && fits20 w 14) || ([10,11,12,13,14] : List Nat).all (fits20 w) ||
  (([6,7,8,9,10,11,12,13] : List Nat).all (fits20 w) &&
    (fits20 w 5 || fits20 w 14 || hard.contains v))
theorem row20 {hard E v w} (ok : w.check 6 E v=true) (pass : pass20 hard v w=true)
    (extra : ∀ j∈hard, InPolar E j) : AtFive E v := by
  intro V _ _ G _ sz t lo ex
  have total (x : V) : degreeS G true x+degreeS G false x=19 := by
    have a := degree_sum_finset t univ x (mem_univ _); rwa [card_univ,sz] at a
  have rangeD (x : V) : 5≤degreeS G true x ∧ degreeS G true x≤14 := by
    have a := lo x
    change 5≤degreeS G true x ∧ 5≤degreeS G false x at a
    have := total x; omega
  have useAt (x : V) (fits : fits20 w (degreeS G true x)=true) : Embeds (rowGraph 6 E v) G := by
    obtain ⟨z,hz,room⟩ := List.any_eq_true.mp fits
    have old := original ok hz
    simp only [Cut.check,Bool.and_eq_true] at old
    apply atDegree (c:=z.2) (d:=degreeS G true x) _ G sz t x rfl
    simp only [Cut.check,Bool.and_eq_true]; exact ⟨old.1,room⟩
  simp only [pass20,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
  rcases pass with (ends|high)|⟨mid,other⟩
  · by_contra no
    apply ex; intro x
    have n5 : degreeS G true x≠5 := fun h => no (useAt x (h ▸ ends.1))
    have n14 : degreeS G true x≠14 := fun h => no (useAt x (h ▸ ends.2))
    have := rangeD x; have := total x
    change 6≤degreeS G true x ∧ 6≤degreeS G false x; omega
  · obtain ⟨x,a⟩ := exists_outDeg_ge_n_sub_one (n:=11) (by decide) G sz t
    change 10≤degreeS G true x at a
    exact useAt x (high _ (by have := rangeD x; simp only [List.mem_cons,List.not_mem_nil,or_false];omega))
  · by_cases p : Polar G
    · obtain ⟨x,y,a,b,_⟩ := bridge G sz t p
      rcases other with (u|u)|h
      · exact useAt x (a ▸ u)
      · exact useAt y (b ▸ u)
      · exact extra v h G sz t p
    · unfold Polar at p
      push_neg at p
      obtain ⟨x,a,b⟩ := p
      exact useAt x (mid _ (by have := rangeD x; simp only [List.mem_cons,List.not_mem_nil,or_false];omega))
def check20 (hard : List Nat) : Evidence → Keys → Bool
  | .nil,.nil => true
  | .node w l r,.node v a b => pass20 hard v w && check20 hard l a && check20 hard r b
  | _,_ => false
theorem entire {hard E} (ev : Evidence) {k : Keys} (ok : ev.check 6 E k=true) (pass : check20 hard ev k=true)
    (extra : ∀ j∈hard,InPolar E j) {v} (hit : k.find v=some v) : AtFive E v := by
  induction ev generalizing k with
  | nil => cases k <;> simp_all [Keys.find,Evidence.check]
  | node w l r il ir =>
    cases k with
    | nil => simp [Keys.find] at hit
    | node x a b =>
      simp only [Evidence.check,check20,Bool.and_eq_true] at ok pass
      by_cases eq : v=x
      · subst v; exact row20 ok.1.1 pass.1.1 extra
      · simp only [Keys.find,if_neg eq] at hit
        split at hit
        · exact il ok.1.2 pass.1.2 hit
        · exact ir ok.2 pass.2 hit
end Sumner.Round58
