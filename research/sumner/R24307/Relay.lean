import Bridge
open Finset
namespace SumnerLowDegree.Bridge
open Degrees
set_option maxHeartbeats 900000
theorem threshold_path (N t D h B C : ℕ)
    (big : 2*t+2 ≤ N) (size : N ≤ D)
    (outside : C + (D-N)*(D-(t+1)) ≤ (2*N-D)*D) (sub : D ≤ 2*N)
    (balance : 2*(B+C)+2*N=2*N*(2*N))
    (poor : 2*B + 2*(D-h)*(D-N) + h*h ≤ D*D-D+2*D*t+h)
    (few : h ≤ D) : False := by
  have dh := Nat.sub_add_cancel size
  have a := Nat.sub_add_cancel sub
  have b := Nat.sub_add_cancel few
  have p : 0 < N := by omega
  have u := Nat.sub_add_cancel p
  have k : D*D-D ≤ D*D := Nat.sub_le _ _
  have integer : 2*h*(D-N)+h ≤ h*h+(D-N)*(D-N)+(D-N) := by
    by_cases r : h ≤ D-N
    · have := Nat.mul_le_mul_right (D-N-h) r
      have e := Nat.sub_add_cancel r
      have g := congrArg (fun x => x*h) e
      have f := congrArg (fun x => x*(D-N)) e
      grind
    · have r' : D-N+1 ≤ h := by omega
      have := Nat.mul_le_mul_right (h-(D-N)) r'
      have e := Nat.sub_add_cancel (show D-N ≤ h by omega)
      have g := congrArg (fun x => x*h) e
      have f := congrArg (fun x => x*(D-N)) e
      grind
  have e := Nat.sub_add_cancel (show t+1 ≤ D by omega)
  have f := congrArg (fun x => x*(D-N)) e
  have l := Nat.mul_le_mul_left N big
  have v := Nat.mul_le_mul_left (D-N) big
  have h1 := congrArg (fun x => x*N) u
  have h2 := congrArg (fun x => x*D) a
  have dd : D*D-D+D=D*D := Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_left D (show 1 ≤ D by omega))
  have h3 := congrArg (fun x => x*(D-N)) b
  have h4 := congrArg (fun x => x*D) dh
  have h5 := congrArg (fun x => x*N) dh
  have h6 := congrArg (fun x => x*t) dh
  have h7 := congrArg (fun x => x*(D-N)) dh
  grind
variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

theorem relay (T : Tour R) (S : Finset V) (N t : ℕ)
    (sz : S.card=2*N) (big : 2*t+2 ≤ N) :
    ∃ y ∈ S, N ≤ (out R S y).card ∧ ∃ r ∈ out R S y,
     (t < (out R S r).card ∧ t+N < (out R S r \ out R S y).card + (out R S y).card) ∨
     (∃ z ∈ S \ out R S y, R r z ∧ R z y ∧ t+1 < (out R S z).card ∧
      t+N < (out R (inc R S y) z).card + (out R S y).card) := by
  have pos : 0 < N := by omega
  obtain ⟨y,hy,top⟩ := exists_max_image S (fun x => (out R S x).card) (card_pos.mp (by omega))
  let W := out R S y
  have ws : W ⊆ S := filter_subset _ _
  have D : N ≤ W.card := by
    have h : S ⊆ S.filter (fun x => (out R S x).card ≤ W.card) :=
      fun x hx => mem_filter.mpr ⟨hx,top x hx⟩
    have := (card_le_card h).trans (Terminal.low R T S W.card)
    omega
  refine ⟨y,hy,D,?_⟩
  by_cases first : ∃ r ∈ W, t < (out R S r).card ∧ t+N < (out R S r \ W).card + W.card
  · obtain ⟨r,m,u⟩ := first
    exact ⟨r,m,Or.inl u⟩
  have bad (x : V) (xw : x ∈ W) (good : t < (out R S x).card) :
      (out R S x \ W).card + W.card ≤ t+N :=
    le_of_not_gt fun k => first ⟨x,xw,good,k⟩
  let X := inc R S y
  have sx : W.card + X.card + 1 = S.card := Degrees.split R T hy
  have xs : X ⊆ S \ W := by
    intro z hz
    obtain ⟨zs,zy⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨zs,fun m => (T.2 z y (by rintro rfl; exact T.1 _ zy)).mp zy (mem_filter.mp m).2⟩
  have small : W.card ≤ t+N := by
    by_contra! fail
    have sub : W ⊆ W.filter fun r => (out R W r).card ≤ t := by
      intro r hr
      have cap : (out R S r).card ≤ t := le_of_not_gt fun k => by have := bad r hr k; omega
      exact mem_filter.mpr ⟨hr,(card_le_card (filter_subset_filter _ ws)).trans cap⟩
    have := (card_le_card sub).trans (Terminal.low R T W t)
    omega
  let H := X.filter fun z => t+N < (out R X z).card + W.card
  have hs : H ⊆ S \ W := (filter_subset _ _).trans xs
  have many : W.card-N ≤ H.card := by
    have sub : X \ H ⊆ X.filter fun z => (out R X z).card ≤ t+N-W.card := by
      intro z hz
      obtain ⟨m,e⟩ := mem_sdiff.mp hz
      have := le_of_not_gt (fun k => e (mem_filter.mpr ⟨m,k⟩) : ¬ t+N < (out R X z).card + W.card)
      exact mem_filter.mpr ⟨m,by omega⟩
    have := (card_le_card sub).trans (Terminal.low R T X _)
    have a : X.card ≤ (X \ H).card+H.card := card_le_card_sdiff_add_card
    omega
  by_cases good : ∃ z ∈ H, t+1 < (out R S z).card
  · obtain ⟨z,hz,high⟩ := good
    obtain ⟨m,k⟩ := mem_filter.mp hz
    obtain ⟨zs,zy⟩ := mem_filter.mp m
    have ex : ∃ r ∈ W, R r z := by
      by_contra! no
      have sub : insert y W ⊆ out R S z := by
        intro x hx
        rcases mem_insert.mp hx with rfl|w
        · exact mem_filter.mpr ⟨hy,zy⟩
        · have ne : z ≠ x := fun e => (mem_sdiff.mp (hs hz)).2 (e.symm ▸ w)
          exact mem_filter.mpr ⟨ws w,(T.2 z x ne).mpr (no x w)⟩
      have a := (card_le_card sub).trans (top z zs)
      rw [card_insert_of_notMem (show y ∉ W from fun w => T.1 _ (mem_filter.mp w).2)] at a
      exact (Nat.not_succ_le_self _) a
    obtain ⟨r,hr,rz⟩ := ex
    exact ⟨r,hr,Or.inr ⟨z,hs hz,rz,zy,high,k⟩⟩
  have cap : (∑ x ∈ S \ W, (out R S x).card) + (W.card-N)*(W.card-(t+1)) ≤ (2*N-W.card)*W.card := by
    have ub : (∑ x ∈ S \ W, ((out R S x).card + if x ∈ H then W.card-(t+1) else 0)) ≤
        (S \ W).card • W.card := by
      apply sum_le_card_nsmul
      intro x hx
      have m : (out R S x).card ≤ W.card := top x (mem_sdiff.mp hx).1
      split
      · rename_i a
        have k : (out R S x).card ≤ t+1 := le_of_not_gt fun e => good ⟨x,a,e⟩
        omega
      · omega
    have eq : (S \ W).filter (fun x => x ∈ H) = H := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hs h)
    rw [sum_add_distrib,← sum_filter,eq,sum_const,smul_eq_mul,smul_eq_mul,card_sdiff_of_subset ws,sz] at ub
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ many) _) ub
  exfalso
  let E := W.filter fun x => (out R S x).card ≤ t
  have ew : E ⊆ W := filter_subset _ _
  have poor : (∑ x ∈ E, ((out R S x).card + (out R E x).card)) ≤
      ∑ x ∈ E, (t + (out R W x).card) := by
    apply sum_le_sum
    intro x hx
    exact Nat.add_le_add (mem_filter.mp hx).2 (card_le_card (filter_subset_filter _ ew))
  have rest : (∑ x ∈ W \ E, ((out R S x).card + (W.card-N))) ≤
      ∑ x ∈ W \ E, (t + (out R W x).card) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨xw,ne⟩ := mem_sdiff.mp hx
    have good : t < (out R S x).card := lt_of_not_ge fun a => ne (mem_filter.mpr ⟨xw,a⟩)
    have k : (out R S x \ W).card + W.card ≤ t+N := bad x xw good
    have i : out R S x ∩ W ⊆ out R W x := by
      intro z hz
      obtain ⟨a,b⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨b,(mem_filter.mp a).2⟩
    have := card_le_card i
    have j := card_sdiff_add_card_inter (out R S x) W
    omega
  have combine := Nat.add_le_add rest poor
  rw [sum_sdiff ew,sum_add_distrib,sum_add_distrib (s:=E),sum_const,smul_eq_mul,
      card_sdiff_of_subset ew,sum_add_distrib (s:=W),sum_const,smul_eq_mul] at combine
  have tw := Weighted.total R T W
  have te := Weighted.total R T E
  have sw := sum_sdiff (f:=fun x => (out R S x).card) ew
  have total := Weighted.total R T S
  rw [← sum_sdiff ws,add_comm (∑ x ∈ S \ W, (out R S x).card),sz] at total
  apply threshold_path _ _ _ E.card _ _ big D cap (by rw [← sz]; exact card_le_card ws) total _ (card_le_card ew)
  rw [Nat.mul_comm 2 (W.card-E.card),Nat.mul_assoc]
  have a : 2*(W.card-E.card)*(W.card-N) = 2*((W.card-E.card)*(W.card-N)) := Nat.mul_assoc _ _ _
  have b : 2*W.card*t = 2*(W.card*t) := Nat.mul_assoc _ _ _
  grind

#print axioms threshold_path
#print axioms relay
end SumnerLowDegree.Bridge
