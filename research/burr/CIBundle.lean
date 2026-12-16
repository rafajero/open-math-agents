import CHBundle
/- Burr • P02.1.4 L13.5 • CI • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- CIPlain
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  {b c s j n : ℕ}
set_option maxHeartbeats 2000000

/-- At the junction an external offer is mandatory only at the
extreme values. The auxiliary reserve is then inactive. -/
theorem junctionFacts (Z F H U : Finset V) (group : Collective A Z F H (b+c-1) s j)
    (x : V) (low : b+c-5 ≤ (inc A U x).card) (thin : (out A univ x).card≤b+c-1)
    (long : 0<excess A U x → s+7≤n)
    (atJoin : j=n) (short : n-4<excess A U x) :
    s=0 ∧ n=7 ∧ excess A U x=4 ∧ H=∅ := by
  have pos : 0<excess A U x := by omega
  have len := long pos
  have bound : excess A U x ≤ 4 := by
    have := liftOut A x U
    unfold excess
    omega
  exact ⟨by omega,by omega,by omega,group.inactive (by omega)⟩
#print axioms junctionFacts

/-- Convert an ordinary prefix to an entry, including the offer
at the first internal vertex when its surplus requires one. -/
theorem plainEntry (Z F H U : Finset V) (group : Collective A Z F H (b+c-1) s j)
    (su : U⊆Z \ F) (hc : s+9≤c)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F) (x : V)
    (low : b+c-5 ≤ (inc A U x).card) (thin : (out A univ x).card≤b+c-1)
    (cr : 4≤excess A U x → 1≤credit A F H x)
    (lo : s+5≤n) (hi : n≤s+8) (long : 0<excess A U x → s+7≤n)
    (pr : Plain A Z F U x j n) : Entry A Z F U x j b c s := by
  obtain ⟨q,pre,parent⟩ := pr
  refine ⟨n,lo,hi,long,q,pre,?_⟩
  intro need
  apply offerF A Z F U su exp x q pre (by omega) (by omega)
  rcases need with early|⟨atJoin,short⟩
  · rw [dif_pos early]
    exact parent _ rfl
  rw [dif_neg (by omega : ¬ j<n)]
  obtain ⟨_,_,four,empty⟩ := junctionFacts A Z F H U group x low thin long atJoin short
  apply onlyF A F H x (cr four.ge)
  simp [empty,inc]
#print axioms plainEntry
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- CIFront
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬ A y x) {c b k m n t j r s l : ℕ}
set_option maxHeartbeats 3200000
include ori in
theorem frontOfPaint (Z F H : Finset V) (f : V→ℕ) (P6 P7 P8 : Finset V)
    (p : V→Fin (2*(b+c-1)+5+s)) (paint : Painted A Z F H f P6 P7 P8 b c s j p)
    (bad : ¬ Density.colours A Z (2*(b+c-1)+5+s))
    (thin : ∀ x∉F,(out A univ x).card≤b+c-1)
    (hc : s+9≤c) (exp : Expand (Thirteen.flip A) (b+c-1) 2 F) :
    ∃ U, FrontNine A Z F U j b c s := by
  obtain ⟨U,sub,ne,off,each⟩ := extractNine A ori Z F H f P6 P7 P8 p paint bad thin
  have su : U⊆Z \ F := by
    intro x h
    obtain ⟨m,k⟩ := mem_sdiff.mp (sub h)
    exact mem_sdiff.mpr ⟨m,fun e => k (mem_union_left _ e)⟩
  refine ⟨U,su,ne,?_⟩
  intro x hx
  have small := thin x (mem_sdiff.mp (su hx)).2
  obtain ⟨low,go⟩ := each x hx
  refine ⟨small,low,?_⟩
  intro short
  obtain ⟨cr,y,e,lo,hi,long⟩ := go short
  rcases readClass A Z F H U f P6 P7 P8 p paint off x y e lo hi long with
    ⟨n,minn,maxn,extra,pr⟩|⟨eq,sp⟩
  · exact plainEntry A Z F H U paint.group su hc exp x low small cr minn maxn extra pr
  subst j
  exact specialEntry A Z F H U f P6 P7 P8 p paint off sub hc exp x sp
#print axioms frontOfPaint

include ori in
theorem colourFinish (Z F H : Finset V)
    (a : Fin 2 → Fin c) (w : Fin b → Fin 2) (ai : Function.Injective a)
    (onto : Function.Surjective w) (u v : Fin 2) (ne : u≠v)
    (lt : (a u).val < (a v).val) (last : (a v).val=s+8)
    (exp : Expand (Thirteen.flip A) (b+c-1) 2 F)
    (high : ∀ v∈Z \ F,c+b+2 ≤ (inc A univ v).card)
    (thin : ∀ x∉F,(out A univ x).card≤b+c-1)
    (bad : ¬ Density.colours A Z (2*(b+c-1)+5+s))
    (pal : Density.colours A F (c+2*(2+b)+s))
    (group : Collective A Z F H (b+c-1) s (a u).val)
    (no : ¬ SpinePath A (Z \ (F ∪ H)) (coins A F H s) (s+9) c) :
    Placed A a w := by
  have hc : s+9≤c := by omega
  obtain ⟨f,P6,P7,P8,p,paint⟩ := prepareNine A ori Z F H group hc pal no
  obtain ⟨U,front⟩ := frontOfPaint A ori Z F H f P6 P7 P8 p paint bad thin hc exp
  exact resolveNine A ori Z F U high a w ai onto u v ne lt last front
#print axioms colourFinish
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
