import BWBundle
/- Burr • P02.1.4 L13.5 • BX • Rafael Jerônimo de Lima e Silva (@rafajero) with Codex. Partial results. -/
-- BXColumns
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Function
open scoped Classical
variable {V : Type} [DecidableEq V] {m b K : ℕ}
set_option maxHeartbeats 2200000

/-- Each target chooses its segment length independently. Either there are few targets, or a forward cycle of size at least m
bounds every column of omitted points. Successors outside the cycle
are charged against the same bound as the targets on the cycle. -/
theorem columnsVar (S : Finset V) (g : V → V) (stay : ∀ x∈S, g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (O T : Finset V) (sub : T ⊆ O) (x : V → V) (L : V → ℕ)
    (witness : ∀ t∈T, x t ∈ S ∧ (∃ k≤K, g^[k] (x t)=t) ∧
      (O \ Segment g (L t) (x t)).card < b) :
    T.card ≤ b+K ∨ ∃ C : Finset V, m ≤ C.card ∧ (C ∩ T).Nonempty ∧
      ∀ h∈C \ O, ((C ∩ T).filter fun t => h ∉ Segment g (L t) (x t)).card +
        (O \ C).card ≤ b+K := by
  by_cases ne : T.Nonempty
  swap
  · exact .inl (by rw [not_nonempty_iff_eq_empty.mp ne,card_empty];omega)
  obtain ⟨z,hz,last⟩ := lastTarget g T ne
  obtain ⟨xs,hit,few⟩ := witness z hz
  rcases last with stop|⟨N,pos,per⟩
  · exact .inl (prefixLimit g O T sub (x z) z hit few (fun s hs _ => stop s hs))
  let C := S.filter fun v => ∃ i : ℕ, g^[i] z=v
  have zs : z ∈ S := by
    obtain ⟨k,_,eq⟩ := hit
    rw [← eq]
    exact iterateIn S g stay (x z) xs k
  have onCycle (j : ℕ) : g^[j] z ∈ C :=
    mem_filter.mpr ⟨iterateIn S g stay z zs j,j,rfl⟩
  have shift (u) (hu : u∈C) (j : ℕ) : g^[j] u ∈ C := by
    obtain ⟨i,rfl⟩ := (mem_filter.mp hu).2
    rw [← iterate_add_apply]
    exact onCycle _
  have large : m ≤ C.card := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => g^[i] z)
    · exact fun i _ => onCycle i
    exact fun i hi j hj => simple z zs i j (mem_range.mp hi) (mem_range.mp hj)
  refine .inr ⟨C,large,⟨z,mem_inter.mpr ⟨onCycle 0,hz⟩⟩,?_⟩
  intro h hh
  obtain ⟨i,eq⟩ := (mem_filter.mp (mem_sdiff.mp hh).1).2
  have hp : IsPeriodicPt g N h := eq ▸ per.apply_iterate i
  have reach (u) (hu : u∈C) : ∃ j : ℕ, g^[j] h=u := by
    obtain ⟨r,back⟩ := returnTime g pos z per i
    obtain ⟨k,iter⟩ := (mem_filter.mp hu).2
    exact ⟨k+r,by rw [← eq,iterate_add_apply,back,iter]⟩
  let R := (C ∩ T).filter fun t => h ∉ Segment g (L t) (x t)
  have rc (u) (hu : u∈R) := (mem_inter.mp (mem_filter.mp hu).1).1
  have rt (u) (hu : u∈R) := (mem_inter.mp (mem_filter.mp hu).1).2
  have choose : ∃ t∈C ∩ T, ∀ s : ℕ, 0<s →
      Segment g (s+1) t ⊆ Segment g (L t) (x t) → g^[s] t ∉ R := by
    by_cases nonempty : R.Nonempty
    · obtain ⟨t,ht,far⟩ := farthest g pos h hp R nonempty (fun u hu => reach u (rc u hu))
      exact ⟨t,(mem_filter.mp ht).1,fun s hs part mem =>
        (mem_filter.mp ht).2 (part (far s hs mem))⟩
    exact ⟨z,mem_inter.mpr ⟨onCycle 0,hz⟩,fun _ _ _ mem => nonempty ⟨_,mem⟩⟩
  obtain ⟨t,ht,avoid⟩ := choose
  obtain ⟨tc,tt⟩ := mem_inter.mp ht
  have dis : Disjoint R (O \ C) :=
    Finset.disjoint_left.mpr fun u a e => (mem_sdiff.mp e).2 (rc u a)
  change R.card+(O \ C).card ≤ b+K
  rw [← card_union_of_disjoint dis]
  have contained : R ∪ (O \ C) ⊆ O :=
    union_subset (fun u hu => sub (rt u hu)) sdiff_subset
  obtain ⟨_,step,quota⟩ := witness t tt
  apply prefixLimit g O _ contained (x t) t step quota
  intro s hs part mem
  rcases mem_union.mp mem with a|e
  · exact avoid s hs part a
  exact (mem_sdiff.mp e).2 (shift t tc s)
#print axioms columnsVar
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BXMass
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {m l b K : ℕ}
set_option maxHeartbeats 1600000
theorem massBill (C O T : Finset V) (Q : V → Finset V) (sub : T ⊆ O)
    (big : m≤C.card) (L w : V → ℕ) (room : ∀ t∈T,w t+L t+b≤m+1)
    (size : ∀ t∈T,(Q t).card≤L t) (few : ∀ t∈T,(O \ Q t).card < b)
    (cap : ∀ h∈C \ O, ((C ∩ T).filter fun t => h ∉ Q t).card + (O \ C).card ≤ b+K)
    (many : b+K≤T.card) :
    (∑ t∈T,w t) ≤ (m-O.card)*(b+K) := by
  let D := m-O.card
  let R := C.card-m+(O \ C).card
  have row (t) (ht : t ∈ C ∩ T) : w t+R ≤ ((C \ O).filter fun h => h ∉ Q t).card := by
    have tm := (mem_inter.mp ht).2
    have := extraHoles C O (Q t) (size _ tm) (few _ tm)
    have := room t tm; unfold R;omega
  have n := sum_le_sum row
  have swap : (∑ t ∈ C ∩ T, ((C \ O).filter fun h => h ∉ Q t).card) =
      ∑ h ∈ C \ O, ((C ∩ T).filter fun t => h ∉ Q t).card := by
    simp only [card_filter];exact sum_comm
  rw [swap] at n
  have col := sum_le_sum cap
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at col
  have hcard : (C \ O).card ≤ D+R := by
    have := card_sdiff_add_card_inter C O
    have eq := card_sdiff_add_card_inter O C
    rw [inter_comm O] at eq
    unfold D R;omega
  have sub' : T \ C ⊆ O \ C := fun _ h =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have away : (∑ t∈T \ C,(w t+R)) ≤ (C \ O).card*(O \ C).card := by
    have aux (t) (ht : t∈T \ C) : w t+R ≤ (C \ O).card := by
      have tm := (mem_sdiff.mp ht).1
      have := extraHoles C O (Q t) (size _ tm) (few _ tm)
      have := card_filter_le (C \ O) (fun h => h ∉ Q t)
      have := room t tm
      unfold R;omega
    have r := sum_le_sum aux
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at r
    exact r.trans (Nat.mul_le_mul_left _ (card_le_card sub'))
  have total := ((Nat.add_le_add n away).trans col).trans (Nat.mul_le_mul_right (b+K) hcard)
  have eq : T \ C = T \ (C ∩ T) := by ext;simp
  rw [eq,add_comm (∑ t ∈ C ∩ T, (w t + R)),sum_sdiff (show C ∩ T ⊆ T from inter_subset_right),
    sum_add_distrib,sum_const,smul_eq_mul,Nat.add_mul] at total
  have h := Nat.mul_le_mul_right R many
  rw [Nat.mul_comm R] at total
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left h _).trans total)
#print axioms massBill
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BXWeighted
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {m l b K : ℕ}
set_option maxHeartbeats 1600000
theorem orbitBillWeighted (S : Finset V) (g : V → V) (stay : ∀ x∈S,g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (O T : Finset V) (sub : T ⊆ O) (L w : V → ℕ) (room : ∀ t∈T,w t + L t + b ≤ m+1)
    (wit : ∀ t∈T, ∃ x∈S, (∃ k≤K, g^[k] x=t) ∧ (O \ Segment g (L t) x).card < b) :
    (∑ t∈T,w t) ≤ (m-O.card)*(b+K) := by
  by_cases ne : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨v,hv⟩ := ne
  let : Nonempty V := ⟨v⟩
  choose! x hx wk small using wit
  have size (t) : (Segment g (L t) (x t)).card ≤ L t := card_image_le.trans (by simp)
  by_cases short : T.card≤b+K
  · have lim (t) (ht : t∈T) : w t ≤ m-O.card := by
      have := card_sdiff_add_card_inter O (Segment g (L t) (x t))
      have := card_le_card (inter_subset_right (s₁:=O) (s₂:=Segment g (L t) (x t)))
      have := size t;have := small t ht;have := room t ht;omega
    have c := sum_le_sum lim
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at c
    exact c.trans (Nat.mul_le_mul_left _ short)
  obtain ⟨C,big,_,cap⟩ := (columnsVar S g stay simple O T sub x L
    (fun t h => ⟨hx t h,wk t h,small t h⟩)).resolve_left short
  exact massBill C O T (fun t => Segment g (L t) (x t)) sub big L w room
    (fun t _ => size t) small cap (by omega)
#print axioms orbitBillWeighted
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BXLocal
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  {m b K : ℕ}
set_option maxHeartbeats 2200000

/-- Sources charged to y, with their individual orbit lengths. -/
def OwedVar (S X : Finset V) (g t : V → V) (L : V → ℕ) (b : ℕ) (y : V) :=
  X.filter fun x => A y (t x) ∧ y ∉ Segment g (L x) x ∧
    (out A S y \ Segment g (L x) x).card < b

/-- The length and weight are attached to the source. Injectivity on X
allows both to be transported to the target of each charge. -/
theorem localBoundWeighted (S X : Finset V) (xs : X ⊆ S)
    (g : V → V) (stay : ∀ x∈S, g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (t : V → V) (inj : Set.InjOn t X)
    (aim : ∀ x∈X, ∃ k≤K, g^[k] x=t x)
    (L w : V → ℕ) (room : ∀ x∈X, w x+L x+b≤m+1) (y : V) :
    (∑ x∈OwedVar A S X g t L b y, w x) ≤ (m-(out A S y).card)*(b+K) := by
  let J := OwedVar A S X g t L b y
  have sub : J ⊆ X := filter_subset _ _
  have img : J.image t ⊆ out A S y := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨k,_,eq⟩ := aim x (sub hx)
    exact mem_filter.mpr ⟨eq ▸ iterateIn S g stay x (xs (sub hx)) k,
      (mem_filter.mp hx).2.1⟩
  let : Nonempty V := ⟨y⟩
  let r := Function.invFunOn t (↑X : Set V)
  have back (x) (hx : x∈J) : r (t x)=x := inj.leftInvOn_invFunOn (sub hx)
  have distinct : Set.InjOn t J := fun _ a _ d h => inj (sub a) (sub d) h
  have pay : (∑ u∈J.image t, (w ∘ r) u) = ∑ x∈J, w x := by
    rw [sum_image distinct]
    exact sum_congr rfl (fun x hx => congrArg w (back x hx))
  change (∑ x∈J, w x) ≤ _
  rw [← pay]
  apply orbitBillWeighted S g stay simple _ _ img (L ∘ r) (w ∘ r)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    simp only [Function.comp_apply,back x hx]
    exact room x (sub hx)
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  simp only [Function.comp_apply,back x hx]
  exact ⟨x,xs (sub hx),aim x (sub hx),(mem_filter.mp hx).2.2.2⟩
#print axioms localBoundWeighted
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
-- BXGates
namespace BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
open Finset Thirteen
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  {m b K : ℕ}
set_option maxHeartbeats 2200000
theorem gateBound (S X : Finset V) (xs : X ⊆ S)
    (g : V → V) (stay : ∀ x∈S, g x∈S)
    (simple : ∀ x∈S, ∀ i j : ℕ, i<m → j<m → g^[i] x = g^[j] x → i=j)
    (t : V → V) (inj : Set.InjOn t X)
    (aim : ∀ x∈X, ∃ k≤K, g^[k] x=t x)
    (c : ℕ) (gap : c+b ≤ m+5) (n : V → ℕ)
    (rangeN : ∀ x∈X,4≤n x ∧ n x≤c)
    (y : V) :
    (∑ x∈OwedVar A S X g t (fun x => c-n x) b y, (n x - 4)) ≤
      (m-(out A S y).card)*(b+K) :=
  localBoundWeighted A S X xs g stay simple t inj aim (fun x => c-n x) (fun x => n x-4)
    (fun x h => by have := rangeN x h;omega) y
#print axioms gateBound
end BurrP1.Twin.Spine.Multi.Seven.Eight.Nine
