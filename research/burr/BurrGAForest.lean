import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum

/- Forest counting for oriented tree embeddings.
   Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Lean 4.33.1.
   This is a partial result on Burr's conjecture.

   The two digraph predicates follow @LAPRAI's statement in
   lefttosolve2/open-math-agents (opg-oriented-trees-in-n-chromatic-digraphs).
   TournamentInput is precisely the tournament statement R3.H1 (#287158),
   proved separately via Sumner (#299317, see that file for full credits).
   The proof of forestTrials is independent of the tournament theorem.

   Let U be a tournament on 2k-5 vertices. Take m directed three-vertex
   paths outside U. Each column of this array has distinct entries.
   For each u in U all contacts with these sites have the same direction
   except possibly at one site, and at most m-3 vertices of U use an exception.
   Then every oriented tree of order k embeds. For a directed pentagon,
   take the five paths in cyclic order. Two vertices may have one exception each.

   Use three virtual vertices in a directed triangle. The tree misses
   one of its edges. Rotate to use a subpath, then try the m paths.
   Each actual tree arc can fail in at most one trial. All such arcs lie
   on at most m roles. Their forest has fewer than m edges. -/
namespace BurrGA
open Finset SimpleGraph
open scoped Classical
def IsOrientedTree {W : Type} (T : Digraph W) : Prop :=
  (∀ a b, T.Adj a b → ¬ T.Adj b a) ∧ (SimpleGraph.fromRel T.Adj).IsTree

/-- `D` contains `T` as a subdigraph. -/
def ContainsSubdigraph {V W : Type} (D : Digraph V) (T : Digraph W) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ a b, T.Adj a b → D.Adj (f a) (f b)

def TournamentInput : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (R : Fin (2*k-2) → Fin (2*k-2) → Prop),
    (∀ i, ¬R i i) → (∀ i j, i ≠ j → R i j ∨ R j i) →
    (∀ i j, R i j → ¬R j i) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      ∃ f, Function.Injective f ∧ ∀ a b, T.Adj a b → R (f a) (f b)

variable {V I : Type} {k : ℕ} {T : Digraph (Fin k)} {D : Digraph V}
def Tour (R : V → V → Prop) (H : Finset V) : Prop :=
  (∀ u ∈ H, ∀ v ∈ H, R u v → ¬R v u) ∧
  (∀ u ∈ H, ∀ v ∈ H, u ≠ v → R u v ∨ R v u)

private theorem place (hs : TournamentInput) {H : Finset V} {R : V → V → Prop} (hk : 2 ≤ k)
    (ht : IsOrientedTree T) (sz : H.card = 2*k-2) (tr : Tour R H) :
    ∃ f : Fin k → V, Function.Injective f ∧ (∀ i, f i ∈ H) ∧
      ∀ i j, T.Adj i j → R (f i) (f j) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥H = 2*k-2 by simpa)).symm
  let v : Fin (2*k-2) → V := fun i => e i
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have hv (i) : v i ∈ H := (e i).property
  obtain ⟨g,gi,ge⟩ := hs k hk (fun i j => R (v i) (v j))
    (fun i e => tr.1 _ (hv i) _ (hv i) e e)
    (fun i j ne => tr.2 _ (hv i) _ (hv j) (inj.ne ne))
    (fun i j => tr.1 _ (hv i) _ (hv j)) T ht
  exact ⟨v ∘ g,inj.comp gi,fun _ => hv _,ge⟩

/-- A failed trial needs a different edge of the induced forest for every index. -/
theorem forestTrials [Fintype I] [Nonempty I] (ht : IsOrientedTree T)
    (A : Finset (Fin k)) (size : A.card ≤ Fintype.card I)
    (g : I → Fin k → V) 
    (localize : ∀ i j, T.Adj i j → ∀ s, ¬ D.Adj (g s i) (g s j) →
      i ∈ A ∧ j ∈ A ∧ ∀ t, ¬ D.Adj (g t i) (g t j) → t = s) :
    ∃ s, ∀ i j, T.Adj i j → D.Adj (g s i) (g s j) := by
  by_contra! h
  choose x y e bad using h
  have z (s) := localize _ _ (e s) s (bad s)
  let a (s) : ↥A := ⟨x s,(z s).1⟩
  let b (s) : ↥A := ⟨y s,(z s).2.1⟩
  have : Nonempty ↥A := ⟨a (Classical.arbitrary I)⟩
  let G := (fromRel T.Adj).induce (A : Set (Fin k))
  obtain ⟨F,sub,_,tree⟩ := (connected_top (V := ↥A)).exists_isTree_le_of_le_of_isAcyclic
    (show G ≤ ⊤ from le_top) (ht.2.2.induce _)
  have edge (s) : F.Adj (a s) (b s) := sub (show (fromRel T.Adj).Adj (x s) (y s) from
    (fromRel_adj _ _ _).mpr ⟨fun eq => ht.1 _ _ (e s) (eq ▸ e s),Or.inl (e s)⟩)
  let f (s) : ↥F.edgeFinset := ⟨s(a s,b s), mem_edgeFinset.mpr (edge s)⟩
  have fi : Function.Injective f := by
    intro s t st
    have same := Sym2.eq_iff.mp (show s(a s,b s) = s(a t,b t) from congrArg Subtype.val st)
    rcases same with ⟨xx,yy⟩|⟨xy,yx⟩
    · have ex : x s = x t := congrArg Subtype.val xx
      have ey : y s = y t := congrArg Subtype.val yy
      apply (z t).2.2 s
      rw [← ex,← ey]; exact bad s
    have ex : x s = y t := congrArg Subtype.val xy
    have ey : y s = x t := congrArg Subtype.val yx
    exact (ht.1 _ _ (e s) (by rw [ex,ey]; exact e t)).elim
  have bound := Fintype.card_le_of_injective f fi
  rw [Fintype.card_coe] at bound
  have ec := tree.card_edgeFinset
  rw [Fintype.card_coe] at ec
  omega

private def cyc (x y : Fin 3) := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
private def lin (x y : Fin 3) := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

private theorem shifts {L : Type} (ht : IsOrientedTree T)
    (f : Fin k → L ⊕ Fin 3) (fi : Function.Injective f) :
    ∃ r : Fin 3, ∀ i j, T.Adj i j → ∀ x y, f i = .inr x → f j = .inr y → cyc x y →
      lin (x+r) (y+r) := by
  by_contra! h
  have hit (r x y : Fin 3) (cut : ∀ u v, cyc u v → ¬ lin (u+r) (v+r) → u = x ∧ v = y) :
      ∃ i j, f i = .inr x ∧ f j = .inr y ∧ (fromRel T.Adj).Adj i j := by
    obtain ⟨i,j,ij,u,v,iu,jv,c,n⟩ := h r
    obtain ⟨rfl,rfl⟩ := cut u v c n
    exact ⟨i,j,iu,jv,(fromRel_adj _ _ _).mpr
      ⟨by rintro rfl; exact ht.1 _ _ ij ij,Or.inl ij⟩⟩
  obtain ⟨a,b,ha,hb,ab⟩ := hit 2 0 1 (by unfold cyc lin; decide)
  obtain ⟨b',c,hb',hc,bc⟩ := hit 1 1 2 (by unfold cyc lin; decide)
  obtain ⟨c',a',hc',ha',ca⟩ := hit 0 2 0 (by unfold cyc lin; decide)
  obtain rfl := fi (hb'.trans hb.symm)
  obtain rfl := fi (hc'.trans hc.symm)
  obtain rfl := fi (ha'.trans ha.symm)
  exact ht.2.2.cliqueFree (by decide : 3 ≤ 3) _ (is3Clique_triple_iff.mpr ⟨ab,ca.symm,bc⟩)

private def virtual (D : Digraph V) (U : Finset V) (B : V → Prop) :
    (↥U ⊕ Fin 3) → (↥U ⊕ Fin 3) → Prop
  | .inl u, .inl v => D.Adj u v
  | .inl u, .inr _ => B u
  | .inr _, .inl u => ¬ B u
  | .inr x, .inr y => cyc x y

private theorem virtualTour (U : Finset V) (B : V → Prop)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (cl : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (fromRel D.Adj).Adj u v) :
    Tour (virtual D U B) univ := by
  constructor
  · rintro (u|x) _ (v|y) _ e
    · exact o _ _ e
    · exact fun p => p e
    · exact e
    · exact (show ∀ x y, cyc x y → ¬cyc y x by unfold cyc; decide) x y e
  rintro (u|x) _ (v|y) _ ne
  · exact ((fromRel_adj _ _ _).mp (cl u u.property v v.property
      (fun eq => ne (congrArg Sum.inl (Subtype.ext eq))))).2
  · exact em _
  · exact (em _).symm
  · exact (show ∀ x y, x ≠ y → cyc x y ∨ cyc y x by unfold cyc; decide) x y
      (fun eq => ne (congrArg Sum.inr eq))

/-- Three abstract slots on a cycle. Every tree uses a subpath after rotation.
Each exceptional contact vertex can disagree at one site of the path system. -/
theorem pathPacking (hs : TournamentInput) [Fintype I] [Nonempty I] (hk : 2 ≤ k) (ht : IsOrientedTree T)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (U S : Finset V) (sz : U.card + 3 = 2*k-2)
    (cl : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (fromRel D.Adj).Adj u v)
    (P : I → Fin 3 → V) (outside : ∀ s j, P s j ∉ U)
    (row : ∀ s, Function.Injective (P s)) (col : ∀ j, Function.Injective (fun s => P s j))
    (arcs : ∀ s, D.Adj (P s 0) (P s 1) ∧ D.Adj (P s 1) (P s 2))
    (B : V → Prop) (err : V → V)
    (contact : ∀ u ∈ U, ∀ s j, (u ∈ S → P s j ≠ err u) →
      (B u → D.Adj u (P s j)) ∧ (¬ B u → D.Adj (P s j) u))
    (cost : S.card + 3 ≤ Fintype.card I) : ContainsSubdigraph D T := by
  obtain ⟨f,fi,_,fe⟩ := place hs hk ht (by simpa using sz :
    (univ : Finset (↥U ⊕ Fin 3)).card = 2*k-2) (virtualTour U B o cl)
  obtain ⟨r,shift⟩ := shifts ht f fi
  let img (s : I) : (↥U ⊕ Fin 3) → V := Sum.elim Subtype.val (fun x => P s (x+r))
  have ii (s) : Function.Injective (img s) := by
    rintro (u|x) (v|y) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · change u.val = P s (y+r) at e; exact (outside s (y+r) (e ▸ u.property)).elim
    · change P s (x+r) = v.val at e; exact (outside s (x+r) (e.symm ▸ v.property)).elim
    · have eq := row s (show P s (x+r) = P s (y+r) from e)
      exact congrArg Sum.inr ((show ∀ i j l : Fin 3, i+l = j+l → i = j by decide) x y r eq)
  let g (s : I) := img s ∘ f
  let active : ↥U ⊕ Fin 3 → Prop := Sum.elim (fun u => u.val ∈ S) (fun _ => True)
  let A := univ.filter (fun i => active (f i))
  have size : A.card ≤ Fintype.card I := by
    obtain ⟨s⟩ := (inferInstance : Nonempty I)
    have c : A.card ≤ (S ∪ univ.image (P s)).card := by
      apply card_le_card_of_injOn (g s) _ (ii s |>.comp fi |>.injOn)
      intro i hi
      have ah := (mem_filter.mp hi).2
      change active (f i) at ah
      change img s (f i) ∈ S ∪ univ.image (P s)
      cases e : f i with
      | inl u => rw [e] at ah; exact mem_union_left _ ah
      | inr x => exact mem_union_right _ (mem_image_of_mem _ (mem_univ (x+r)))
    have l := c.trans (card_union_le _ _)
    rw [card_image_of_injective _ (row s),card_univ,Fintype.card_fin] at l
    exact l.trans cost
  have good (s) := (ii s).comp fi
  suffices ∃ s, ∀ i j, T.Adj i j → D.Adj (g s i) (g s j) by
    obtain ⟨s,h⟩ := this
    exact ⟨g s,good s,h⟩
  apply forestTrials ht A size g
  intro i j e s bad
  have edge := fe i j e
  simp only [A,mem_filter,mem_univ,true_and,g,Function.comp_apply] at bad ⊢
  cases hi : f i <;> cases hj : f j <;> rw [hi,hj] at edge bad
  · exact (bad edge).elim
  · rename_i u y
    have fail (t) (d : ¬ D.Adj u (P t (y+r))) : u.val ∈ S ∧ P t (y+r) = err u := by
      by_contra p
      exact d ((contact u u.property t (y+r) (fun h eq => p ⟨h,eq⟩)).1 edge)
    have fs := fail s bad
    exact ⟨fs.1,trivial,fun t h => col _ ((fail t h).2.trans fs.2.symm)⟩
  · rename_i x u
    have fail (t) (d : ¬ D.Adj (P t (x+r)) u) : u.val ∈ S ∧ P t (x+r) = err u := by
      by_contra p
      exact d ((contact u u.property t (x+r) (fun h eq => p ⟨h,eq⟩)).2 edge)
    have fs := fail s bad
    exact ⟨trivial,fs.1,fun t h => col _ ((fail t h).2.trans fs.2.symm)⟩
  · rename_i x y
    change ¬D.Adj (P s (x+r)) (P s (y+r)) at bad
    rcases shift i j e x y hi hj edge with ⟨z,l⟩|⟨z,l⟩ <;> rw [z,l] at bad
    · exact (bad (arcs s).1).elim
    · exact (bad (arcs s).2).elim

theorem cycleFive (hs : TournamentInput) (hk : 2 ≤ k) (ht : IsOrientedTree T)
    (o : ∀ i j, D.Adj i j → ¬D.Adj j i)
    (U S : Finset V) (sz : U.card + 3 = 2*k-2)
    (cl : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (fromRel D.Adj).Adj u v)
    (C : Fin 5 → V) (inj : Function.Injective C)
    (out : ∀ s, C s ∉ U) (arc : ∀ s, D.Adj (C s) (C (s+1)))
    (B : V → Prop) (err : V → V)
    (contact : ∀ u ∈ U, ∀ t, (u ∈ S → C t ≠ err u) →
      (B u → D.Adj u (C t)) ∧ (¬ B u → D.Adj (C t) u))
    (cost : S.card ≤ 2) : ContainsSubdigraph D T := by
  let off (j : Fin 3) : Fin 5 := ⟨j.val,by omega⟩
  apply pathPacking hs hk ht o U S sz cl (fun s j => C (s + off j))
    (fun _ _ => out _) _ _ _ B err (fun u hu _ _ => contact u hu _) (by simp; omega)
  · intro s a b e
    have cancel : ∀ x y z : Fin 5, x+y = x+z → y = z := by decide
    exact Fin.ext (congrArg (@Fin.val 5) (cancel _ _ _ (inj e)))
  · intro j a b e
    exact (show ∀ x y z : Fin 5, x+z = y+z → x = y by decide) _ _ _ (inj e)
  · intro s
    have h : ∀ t : Fin 5, t + off 0 = t ∧ t + off 1 = t+1 ∧ t + off 2 = t+1+1 := by
      change ∀ t : Fin 5, t+0=t ∧ t+1=t+1 ∧ t+2=t+1+1; decide
    rw [(h s).1,(h s).2.1,(h s).2.2]
    exact ⟨arc s,arc _⟩

end BurrGA
