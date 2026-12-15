import BNMove
import BNPaint

/- Maximização por estágio adaptada de BDRank. O primeiro estágio
   já contém as alturas das bifurcações da ordenação anterior. -/
namespace BurrP1.Twin.Spine.Fresh
open Ascent Finset SimpleGraph Thirteen
open scoped Classical
variable {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A]
  {c m a r s j : ℕ} {K f L G : V → ℕ} {H : V → Prop}
set_option maxHeartbeats 4800000

theorem launch (f : V → ℕ) (r c m : ℕ) :
    Layers A (P A f r) (C A f r) f c m 0 (P A f r) := by
  refine ⟨fun _ _ => Iff.rfl,fun _ h => h.2,fun _ _ e _ lt py => rise A e lt py,
    ?_,?_,?_,?_,?_⟩
  · intro x y _ z pos _
    have := high A pos
    omega
  · intro x pos
    rcases (show 1≤P A f r x by omega).eq_or_lt with h|h
    · obtain ⟨y,w,e,g,ne,cy,cw,_,_⟩ := two A h.symm
      exact .inl ⟨by omega,y,w,e,g,ne,cy,cw⟩
    obtain ⟨y,e,_,eq⟩ := prev A h
    exact .inr ⟨by omega,y,e,by omega⟩
  · intro x z pos
    have := high A pos
    omega
  · intros;omega
  intros;omega
#print axioms launch

theorem advance (irr : ∀ v, ¬ A v v) (hp : ∀ x,H x → 0<f x)
    (peak : Maximal A K H f c m s L) : Layers A K H f c m (s+1) L := by
  have old := peak.1
  refine ⟨old.base,old.freeze,old.descent,old.fresh,old.link,?_,?_,?_⟩
  · intro x z pos
    obtain ⟨j,js,lt,b⟩ := old.bill x z pos
    exact ⟨j,by omega,lt,b⟩
  · intro x y xy pos bound eq
    by_cases l : L x≤s
    · exact old.sep _ _ xy pos l eq
    exact untie A irr peak xy (by omega) eq
  intro x z l j bound ok
  by_cases early : j<s
  · exact old.fee x z l j early ok
  rw [show j=s by omega] at ok ⊢
  exact enroll A irr hp peak z l ok
#print axioms advance

/-- Se todas as alturas são limitadas, obtemos tantos estágios
    consecutivos quantos forem necessários. -/
theorem stages (irr : ∀ v, ¬ A v v) (hp : ∀ x,H x → 0<f x)
    (start : ∃ K', Layers A K H f c m 0 K')
    (bd : ∀ s L, Layers A K H f c m s L → ∀ v, L v≤a) (n : ℕ) :
    ∃ L, Layers A K H f c m n L := by
  induction n with
  | zero => exact start
  | succ n ih =>
    obtain ⟨L,l⟩ := ih
    let R := (univ : Finset (V → Fin (a+1))).filter fun g =>
      Layers A K H f c m n (fun v => (g v).val)
    have ne : R.Nonempty :=
      ⟨fun v => ⟨L v,Nat.lt_succ_of_le (bd n L l v)⟩,mem_filter.mpr ⟨mem_univ _,l⟩⟩
    obtain ⟨g,hg,top⟩ := R.exists_max_image (fun k => ∑ x, (k x).val) ne
    refine ⟨fun v => (g v).val,advance A irr hp (s:=n) ⟨(mem_filter.mp hg).2,?_⟩⟩
    intro G ok
    exact top (fun v => ⟨G v,Nat.lt_succ_of_le (bd n G ok v)⟩) (mem_filter.mpr ⟨mem_univ _,ok⟩)
#print axioms stages

/-- Na ausência de bifurcação na primeira ordenação, a segunda
    necessariamente atinge um nível acima de a. -/
theorem reach (ori : ∀ x y,A x y → ¬ A y x)
    (peak : DownCut.Peak A r a m (r-1) f)
    (hr : 4≤r) (arm : 2≤a) (sz : r+a+1=c) (bd : c≤m+2)
    (no : ¬∃ x y w, Ascent.Forked A f r a x y w)
    (chi : ((2*(m+1)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (s : ℕ) (L : V → ℕ) (x : V), Layers A (P A f r) (C A f r) f c m s L ∧ a<L x := by
  by_contra miss
  have limit (s L) (ok : Layers A (P A f r) (C A f r) f c m s L) (x) : L x≤a :=
    le_of_not_gt (fun h => miss ⟨s,L,x,ok,h⟩)
  have hp (x) (h : C A f r x) : 0<f x := lt_of_le_of_lt (Nat.zero_le _) h.1
  obtain ⟨L,ok⟩ := stages A (fun _ e => ori _ _ e e) hp ⟨_,launch A f r c m⟩ limit (a+1)
  have cap := limit _ _ ok
  apply paint A ori peak hr arm sz bd no chi ok.base cap
  · exact fun x y e p => ok.sep x y e p (Nat.le.step (cap x))
  exact fun x z l j b e => ok.fee x z l j (Nat.lt_succ_of_le b) e
#print axioms reach
end BurrP1.Twin.Spine.Fresh
