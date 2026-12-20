import StarUniform
/-! Erdős 743 bounded degree. Partial results toward H1 of #299397 (@science-prince via @hackoria).
Rafael Jerônimo de Lima e Silva with Codex. StarLink.close requires the open hypothesis Tail. -/
namespace StarDebit
open Finset StarLocal StarFair StarKernel StarTree StarFive StarState StarClock StarHost StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} {k d L : ℕ}

def Branch (o : Window.Order L) (d : ℕ) :=
  ∀ v, ((indices L).filter fun i => o.par i = v).card ≤ d

theorem branch {p : ℕ → ℕ} {D V S : Finset ℕ} {r : ℕ}
    (b : Piece p D V r) (sub : V ⊆ S) (deg : ∀ i, (StarCut.children p S i).card ≤ d) :
    Branch b.order d := by
  intro i
  let C := (indices V.card).filter fun j => b.order.par j = i
  have incl : C.image (idx V) ⊆ StarCut.children p S (idx V i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hj
    have a := mem_range.mp (mem_erase.mp u).2
    have z := Nat.pos_of_ne_zero (mem_erase.mp u).1
    have w := b.order.prior j z a
    rw [v] at w
    refine mem_filter.mpr ⟨sub (idx_mem j a),?_,(sorted (w.trans a) a).mpr w⟩
    change localPar p V j = i at v
    rw [← (b.parent j z a).2,v]
  have z := (card_le_card incl).trans (deg _)
  rw [card_image_of_injOn ((idx_inj V).mono (show (↑C : Set ℕ) ⊆ ↑(range V.card) from
    fun _ hj => (mem_erase.mp (mem_filter.mp hj).1).2))] at z
  exact z

theorem fibers (o : Window.Order L) (bd : Branch o d) (f : ℕ → ℝ)
    (fp : ∀ i < L, 0 ≤ f i) :
    ∑ i ∈ indices L, f (o.par i) ≤ d * ∑ i ∈ range L, f i := by
  calc
    _ = ∑ i ∈ indices L, ∑ v ∈ range L, if o.par i = v then f v else 0 := by
      apply sum_congr rfl
      intro i hi
      have l := mem_range.mp (mem_erase.mp hi).2
      have t := (o.prior i (Nat.pos_of_ne_zero (mem_erase.mp hi).1) l).trans l
      simp [t]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun v hv => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bd v) (fp v (mem_range.mp hv))

theorem realBranch {p : ℕ → ℕ} {l K q : ℕ} {f : ℕ → Fin k}
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
    (u : Listing G B l f p) (deg : G.maxDegree ≤ d) (a : Calendar p d K (range l) (q+1))
    (J : H → Finset H) (W : Finset H) (v : H) (fit : l ≤ k) (room : l < W.card)
    (j : ℕ) : Branch ((realBook a u.inj J W v fit room).ord j) d :=
  branch (piece a j) (StarConvert.sub a j) (u.degree deg)

theorem later {p : ℕ → ℕ} {l K q : ℕ} (a : Calendar p d K (range l) (q+1))
    (j : ℕ) (hj : j < q+1) (jp : 0 < j) : K ≤ (block a j).card := by
  rw [block,min_eq_left (by omega)]
  exact a.low j hj jp
end
end StarDebit

namespace StarDebit
open Finset StarLocal StarFair StarKernel StarTree StarFive StarState StarClock StarHost StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} {k d L : ℕ}

open StarWalk
def errRate (θ β γ D : ℝ) := 8*θ/(β*γ)+θ/(D*β)

variable {V : Type} [Fintype V] (w : Window V) (a : Plan w)

theorem irregular (γ : ℝ) (gp : 0 < γ) (code : γ*size V ≤ w.k) (tp : 0 ≤ w.θ)
    (dp : 0 < w.D) :
    (toll w/size V+w.θ/w.D/vol w.N)*size V^2 ≤ errRate w.θ w.β γ w.D := by
  have m := w.pos
  have bp := w.db
  have kp := (mul_pos gp m).trans_le code
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have z := div_le_div_of_nonneg_left (show 0 ≤ 4*(2*w.θ/w.β) by positivity)
      (mul_pos gp m) code
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right z m.le) (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp;ring)
  · have z := div_le_div_of_nonneg_left (show 0 ≤ w.θ/w.D by positivity)
      (show 0 < w.β*size V^2 by positivity) w.volume.1
    refine (mul_le_mul_of_nonneg_right z (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp)

theorem debit (o : Window.Order L) (B : ℝ) (l : 0 < L) (hd : 1 ≤ d)
    (bd : Branch o d) (small : StarEdge.pairs L*a.r < 1)
    (ap : ∀ i < L, 0 ≤ a.atom o B i) :
    a.fee o B ≤ 2*(d*a.r*a.bill o B + ((L-1:ℕ):ℝ)*(toll w/size V+w.θ/w.D/vol w.N)) := by
  let P := StarEdge.pairs L
  let r := a.r
  have rp : 0 < r := a.rp
  have pp : 0 ≤ P := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have t : 0 < 1-P*r := sub_pos.mpr small
  have co : (indices L).card = L-1 := by
    rw [indices,card_erase_of_mem (mem_range.mpr l),card_range]
  have h : (((L-1:ℕ):ℝ)) ≤ d*(L:ℝ) := by
    exact_mod_cast (show L-1 ≤ d*L by exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ hd))
  have u := mul_le_mul_of_nonneg_right h (show 0 ≤ r^2*(P*r)/(1-P*r) by positivity)
  have v := mul_le_mul_of_nonneg_right (fibers o bd (a.atom o B) ap) rp.le
  simp only [Plan.fee,Plan.cost,sum_add_distrib,sum_const,nsmul_eq_mul,co,← sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  unfold Plan.bill
  unfold r P at *
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u,v]

theorem absorbed (o : Window.Order L) (B γ A : ℝ) (l : 0 < L) (hd : 1 ≤ d)
    (bd : Branch o d) (small : StarEdge.pairs L*a.r < 1)
    (ap : ∀ i < L, 0 ≤ a.atom o B i) (gp : 0 < γ) (code : γ*size V ≤ w.k)
    (tp : 0 ≤ w.θ) (dp : 0 < w.D) (cap : a.r ≤ A/size V) :
    a.fee o B * size V^2 ≤ 2*d*A*(size V*a.bill o B) +
      2*((L-1:ℕ):ℝ)*errRate w.θ w.β γ w.D := by
  have m := w.pos
  have pp : 0 ≤ StarEdge.pairs L := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have rp := a.rp
  have t := sub_pos.mpr small
  have bp : 0 ≤ a.bill o B := add_nonneg (by positivity)
    (sum_nonneg fun i hi => ap i (mem_range.mp hi))
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ m).mp cap)
    (show 0 ≤ 2*d*size V*a.bill o B by positivity)
  have u := mul_le_mul_of_nonneg_left (irregular w γ gp code tp dp)
    (show 0 ≤ 2*((L-1:ℕ):ℝ) by positivity)
  have v := mul_le_mul_of_nonneg_right (debit w a o B l hd bd small ap) (sq_nonneg (size V))
  linarith only [h,u,v]
end
end StarDebit

namespace StarFair.Budget
open StarHost StarLocal StarWalk StarStop Finset StarState StarClock StarKernel
open scoped Classical
noncomputable section
variable {H I : Type} {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)
theorem cert {j : ℕ} {s : State k H} (h : b.Good j s) :
    ∃ a : Cell p j s, (turn h.1 h.2.1 a).noise ≤ b.c ∧
    (turn h.1 h.2.1 a).toll ≤ b.R (j+1) - b.R j ∧
    a.w.D = b.D ∧ a.w.θ = b.u + b.B ∧ a.w.β = b.β ∧ b.γ*size (pool s) ≤ a.w.k ∧
    a.bal.r ≤ scale b.β/size (pool s) ∧ b.γ/4 ≤ a.bal.δ ∧ a.bal.δ ≤ 1 := by
  obtain ⟨hj,v,g⟩ := h
  have m := p.amount v
  have sp := p.spare hj v
  have pos := lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) _) sp
  have pp : 0 < ((pool s).card:ℝ) := by simpa [size] using pos
  have ok (i) : |frac (pool s) (test p.J i) - b.ref (.inl i)| ≤ b.B := by
    have z := lt_of_not_ge (show ¬b.radius s ≤ |b.Y (.inl i) s| from fun e => g ⟨_,e⟩)
    exact z.le.trans (by unfold radius;rw [v.1];exact b.bound j hj.le)
  obtain ⟨⟨w,nw,dw,tw,bw,kw⟩,roots⟩ :=
    tests (pool s) p.J b.sym (fun i => b.ref (.inl i)) b.D b.β b.u b.B (b.K j)
      pp b.bp b.low b.degree (fun x y => by
        have f := (b.code j hj).2 x y
        rw [m] at f
        simpa [size] using f) ok
  obtain ⟨a,cap,lower,upper⟩ := calibrate w b.γ b.gp
    (by rw [kw,← m]; exact (b.code j hj).1) (by rw [tw,bw];exact b.flat)
  rw [bw] at cap
  have sm := b.small j hj
  rw [m] at sm
  have l : 0 ≤ StarEdge.pairs (p.L j) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have x := (mul_le_mul_of_nonneg_left cap l).trans sm
  obtain ⟨i,hi⟩ := card_pos.mp (by exact_mod_cast pp : 0 < (pool s).card)
  have theta := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (w.spread ⟨i,hi⟩)) w.pos
  have dp : 0 < w.D := by linarith [w.low,w.db]
  let z : Cell p j s := ⟨w,nw,⟨i,hi⟩,by rw [bw];exact roots,dp,a,x.trans_lt (by norm_num)⟩
  refine ⟨z,?_,?_,dw,tw,bw,by change _ ≤ (w.k:ℝ);rw [kw,← m];exact (b.code j hj).1,cap,lower,upper⟩
  · have f := b.noise j hj
    rw [m] at f
    exact f
  have f := b.grow j hj
  unfold drift at f
  rw [m] at f
  refine le_trans ?_ f
  let t := turn hj v z
  have e : t.B ≤ (if p.parent j = none then 0 else scale b.β) := by
    change (if p.parent j = none then 0 else a.r * size (pool s)) ≤ _
    split
    · exact le_rfl
    exact (le_div_iff₀ pos).mp cap
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (chargeBound w a (p.ord j) _ _ _ t.B cap lower upper sm t.bpos e) pos.le)
    (sub_nonneg.mpr sp.le)

def pickF (j : ℕ) (s : State k H) : Option (Move pool s) :=
  if h : b.Good j s then some (turn h.1 h.2.1 (b.cert h).choose) else none

theorem liveF {j : ℕ} {s : State k H} {m : Move pool s} (h : b.pickF j s = some m) :
    m.noise ≤ b.c ∧ ∀ x, 0 < m.q.p x →
      m.toll ≤ b.radius (m.next x) - b.radius s ∧ p.Valid (j+1) (m.next x) := by
  unfold pickF at h
  split at h
  · rename_i good
    cases h
    have f := (b.cert good).choose_spec
    refine ⟨f.1,fun x hx => ⟨?_,preserve good.1 good.2.1 _ x hx⟩⟩
    change _ ≤ b.R (s.1.val+1) - b.R s.1.val
    rw [good.2.1.1]
    exact f.2.1
  contradiction

variable [Fintype H] [Fintype I]
def TraceF := safeTrace (process pool b.pickF) put b.Y b.radius p.start

omit [Fintype I] in
theorem validF (j : ℕ) (limit : j ≤ p.len) (s : State k H) (h : b.TraceF j s) :
    p.Valid j s ∧ ¬bad b.Y b.radius s := by
  induction j generalizing s with
  | zero =>
    obtain ⟨rfl,g⟩ := h
    exact ⟨p.initial,g⟩
  | succ j ih =>
    obtain ⟨gs,u,t,z,ht,rfl⟩ := h
    obtain ⟨v,g⟩ := ih (by omega) u z
    by_cases hj : j < p.len
    · have h0 : b.Good j u := ⟨hj,v,g⟩
      have e : b.pickF j u = some (turn hj v (b.cert h0).choose) := dif_pos h0
      simp only [process,e,Move.step] at ht
      obtain ⟨x,hx,rfl⟩ := StarRun.preimage _ _ _ ht
      exact ⟨((b.liveF e).2 x hx).2,gs⟩
    · omega

end
end StarFair.Budget
namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)

def go (j : ℕ) (s : State k H) : Option (Turn pool s) :=
  if h : b.Good j s then
    some ⟨turn h.1 h.2.1 (b.cert h).choose,p.active _ h.1,(b.cert h).choose.dp⟩ else none

omit [Fintype H] in
theorem forget (j : ℕ) (s : State k H) :
    (go b j s).map Turn.m = b.pickF j s := by
  unfold go Budget.pickF
  split <;> rfl

def cap (j : ℕ) (F : ∀ s : State k H, Turn pool s → ℝ) : ℝ :=
  max 0 (univ.sup' (show (univ : Finset (State k H)).Nonempty from ⟨p.start,mem_univ _⟩)
    fun s => ((go b j s).map (F s)).getD 0)

theorem atCap (j : ℕ) (s : State k H) (t : Turn pool s) (e : go b j s = some t)
    (F : ∀ s : State k H, Turn pool s → ℝ) : F s t ≤ cap b j F := by
  have q := le_sup' (fun u => ((go b j u).map (F u)).getD 0) (mem_univ s)
  simp only [e,Option.map_some,Option.getD_some] at q
  exact q.trans (le_max_right _ _)

theorem capBound (j : ℕ) (F : ∀ s : State k H, Turn pool s → ℝ) (z : ℝ)
    (zp : 0 ≤ z) (h : ∀ s t, go b j s = some t → F s t ≤ z) :
    cap b j F ≤ z := by
  refine max_le zp (sup'_le _ _ (fun s _ => ?_))
  cases e : go b j s with
  | none => exact zp
  | some t => exact h s t e

theorem clock {j : ℕ} {s : State k H} {t : Turn pool s} (e : go b j s = some t) :
    s.1.val = j ∧ j < p.len ∧ ∀ u, 0 < t.m.step.p u → u.1.val = j+1 := by
  unfold go at e
  split at e
  · rename_i h
    cases e
    refine ⟨h.2.1.1,h.1,fun u hu => ?_⟩
    obtain ⟨x,_,rfl⟩ := StarRun.preimage _ _ _ hu
    exact congrArg Nat.succ h.2.1.1
  contradiction

def sched : Schedule (State k H) H where
  W := pool
  start := p.start
  turn := go b
  clock := fun s => min s.1.val p.len
  len := p.len
  r := fun j => cap b j (fun _ t => overhead t.m)
  c := fun j => cap b j (fun _ t => t.toll)
  rp := fun _ => le_max_left _ _
  cp := fun _ => le_max_left _ _
  zero := by simp [p.zero]
  endAt := fun _ => min_le_right _ _
  progress := by
    intro j s t e u hu
    obtain ⟨a,d,f⟩ := clock b e
    rw [f _ hu,a];omega
  riskCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => overhead t.m)
  costCap := by
    intro j s t e
    obtain ⟨a,d,_⟩ := clock b e
    rw [a,min_eq_left d.le]
    exact atCap b j s t e (fun _ t => t.toll)

def law (j : ℕ) := (sched b).plan.paths j

theorem project (n : ℕ) (f : State k H → ℝ) :
    mean (law b n) (fun x => f x.1) =
    mean (stopped (process pool b.pickF) put b.Y b.radius p.start n) f := by
  induction n generalizing f with
  | zero => simp [law,Plan.paths,stopped,run,mean_pure,sched,Schedule.plan]
  | succ n ih =>
    unfold law Plan.paths stopped
    rw [evolve,evolve]
    refine Eq.trans ?_ (ih _)
    refine sum_congr rfl ?_
    rintro ⟨s,G⟩ _
    apply congrArg (_ * ·)
    change mean ((sched b).plan.K n (s,G)) (fun z => f z.1) =
      mean (process pool b.pickF n s) (fun v => f (stop b.Y b.radius put n s v))
    by_cases hg : b.Good n s
    · have e := hg.2.2
      simp only [Plan.K,Schedule.plan,sched,go,process,Budget.pickF,dif_pos hg,
        Turn.draw,Move.step,StarRun.pushmean,stop,if_neg e,put]
      exact StarRun.pushmean _ _ _
    · simp only [Plan.K,Schedule.plan,sched,go,process,Budget.pickF,dif_neg hg,mean_pure]
      unfold stop
      split <;> rfl

def fail (x : Hist (State k H) H) := bad b.Y b.radius x.1
variable [Fintype I]
def loss := (Fintype.card (Tests H I):ℝ)*(2*Real.exp (-(b.gap^2)/(2*p.len*b.c^2)))

open StarEdge
theorem failure (hp : 0 < p.len) : mass (law b p.len).p (fail b) ≤ loss b := by
  have ctl := StarFair.control pool (sets p T) b.ref b.radius b.pickF b.c p.len b.cp.le
    (fun _ _ _ _ _ h => ⟨(b.liveF h).1,fun x hx => ((b.liveF h).2 x hx).1⟩)
  have hs : ∀ i, |b.Y i p.start| + b.gap ≤ b.radius p.start := by
    intro i;unfold Budget.radius; rw [p.zero];exact b.start i
  have safe : ¬bad b.Y b.radius p.start := fun ⟨i,hi⟩ => by linarith [hs i,b.margin]
  rw [mass_mean]
  unfold fail
  rw [project b _ (fun s => if bad b.Y b.radius s then 1 else 0),← mass_mean,
    first_exit,if_neg safe,zero_add]
  exact stopped_bound _ _ _ _ _ _ _ _ b.cp b.margin hp ctl hs

theorem survive (hp : 0 < p.len) :
    1-loss b ≤ mass (law b p.len).p (fun x => ¬ fail b x) := by
  have t := split_mass (law b p.len).p (fail b) (fun _ => True)
  simp only [true_and,show mass (law b p.len).p (fun _ => True) = 1 by
    simp [mass,(law b p.len).total]] at t
  linarith [failure b hp]

variable (hp : 0 < p.len) (small : loss b < 1)
def realLaw := reject (law b p.len) (fail b) ((sub_pos.mpr small).trans_le (survive b hp))

theorem edge (x y : H) (ne : x ≠ y) :
    mass (realLaw b hp small).p (fun z => y ∈ z.2 x) ≤
    (if x ∈ pool p.start ∧ y ∈ pool p.start then (sched b).plan.price else 0)/(1-loss b) := by
  unfold realLaw
  rw [accepted_law,conditional (law b p.len).total]
  have hi := (sched b).plan.edge x y ne p.len
  refine div_le_div₀ ((StarEdge.nonneg (law b p.len).pos _).trans hi) ?_ (sub_pos.mpr small) (survive b hp)
  exact le_trans (StarEdge.mono (law b p.len).pos (fun _ h => h.1)) hi

theorem support (x : Hist (State k H) H) (hx : 0 < (realLaw b hp small).p x) :
    b.TraceF p.len x.1 ∧ p.Valid p.len x.1 := by
  have g : ¬fail b x := by
    by_contra h
    simp [realLaw,reject,h] at hx
  have pos : 0 < (law b p.len).p x := by
    simp only [realLaw,reject,if_pos g] at hx
    simpa using (lt_div_iff₀ ((sub_pos.mpr small).trans_le (survive b hp))).mp hx
  suffices ht : b.TraceF p.len x.1 from ⟨ht,(b.validF _ le_rfl _ ht).1⟩
  apply recover _ _ _ _ _ _ _ g
  have h := project b p.len (fun s => if s = x.1 then 1 else 0)
  simp only [mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  rw [← h]
  exact sum_pos' (fun i _ => by split <;> simp [Law.pos]) ⟨x,mem_univ _,by simpa using pos⟩
end
end StarRunF

namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)

def penalty := errRate (b.u+b.B) b.β b.γ b.D
def count (p : Book H k) (j : ℕ) : ℝ := ↑(p.L j-1 : ℕ)
def feeCap (d j : ℕ) :=
  2*d*scale b.β*(p.left j-p.L j)*(b.R (j+1)-b.R j)+2*count p j*penalty b

omit [Fintype H] in
theorem positive : 0 < b.D ∧ 0 ≤ b.u+b.B ∧ 0 ≤ penalty b := by
  obtain ⟨x,_⟩ := card_pos.mp (Nat.zero_lt_of_lt p.room)
  have u := (abs_nonneg _).trans (b.degree x)
  have y := b.start (.inl (.inl x))
  have m := b.margin
  have h := b.bound 0 (Nat.zero_le _)
  have z := b.bp
  have t : 0 ≤ b.u+b.B := by linarith [abs_nonneg (StarHost.frac (pool p.start) (sets p T (.inl (.inl x))) - b.ref (.inl (.inl x)))]
  have l : 0 < b.D := by linarith [b.low]
  have gp := b.gp
  exact ⟨l,t,by unfold penalty errRate;positivity⟩

omit [Fintype H] in
theorem leftpos {j : ℕ} (hj : j < p.len) : 0 < p.left j - p.L j := by
  have z := (p.monotone (j+1) p.len hj le_rfl).trans_lt p.room
  rw [p.add j hj] at z
  unfold Book.left;rw [sub_sub];exact sub_pos.mpr (by exact_mod_cast z)

theorem payStep (gu : b.γ ≤ 1) (hd : 1 ≤ d) (j) (hj : j < p.len)
    (bd : Branch (p.ord j) d) :
    (sched b).c j ≤ 2*count p j/b.D + feeCap b d j := by
  obtain ⟨dp,tp,ep⟩ := positive b
  have cp : 0 ≤ count p j := Nat.cast_nonneg _
  have bp := b.bp
  have sp := leftpos hj
  have up := StarRunE.rise b gu j hj
  have fp : 0 ≤ feeCap b d j := by unfold feeCap scale;positivity
  refine capBound b j _ _ (by positivity) ?_
  intro s t e
  unfold go at e
  split at e
  · rename_i h
    cases e
    let a := (b.cert h).choose
    let m := turn h.1 h.2.1 a
    let t : Turn pool s := ⟨m,p.active j hj,a.dp⟩
    obtain ⟨_,toll,ed,et,eb,code,cap,_,_⟩ := (b.cert h).choose_spec
    refine localCost t b.D (feeCap b d j) dp ed.ge ?_ fp
    have z : m.bal.fee m.o m.B * size (pool s)^2 ≤
        2*d*scale b.β*(size (pool s)*m.bal.bill m.o m.B) + 2*count p j*penalty b := by
      have f := absorbed m.w m.bal m.o m.B b.γ (scale b.β) t.hl hd bd m.small
        (fun i hi => (abs_nonneg _).trans (m.bal.decay m.o m.v m.ρ m.B m.start i hi m.v))
        b.gp code (by change 0 ≤ a.w.θ;rw [show a.w.θ = _ from et];exact tp) t.hd cap
      have q : errRate m.w.θ m.w.β b.γ m.w.D = penalty b := by
        change errRate a.w.θ a.w.β b.γ a.w.D = _
        rw [show a.w.θ = _ from et,show a.w.β = _ from eb,show a.w.D = _ from ed];rfl
      rw [q] at f
      exact f
    unfold feeCap
    refine z.trans (add_le_add ?_ le_rfl)
    have id := p.amount h.2.1
    change size (pool s)*m.bal.bill m.o m.B / (size (pool s)-p.L j) ≤ _ at toll
    rw [← id] at toll ⊢
    rw [mul_assoc (2*d*scale b.β),mul_comm (p.left j - p.L j)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp toll) (by unfold scale;positivity)
  contradiction
end
end StarRunF

namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)

omit [Fintype H] in
theorem single {S : Type} {W : S → Finset H} {s : S} (m : Move W s) (A : ℝ)
    (l : m.L = 1) (z : m.B = 0) (cap : m.bal.r ≤ A/size (W s)) :
    overhead m ≤ (A/(size (W s)-1))^2 := by
  have h := m.spare
  rw [l,Nat.cast_one] at h
  have p := m.w.pos
  have q : StarEdge.pairs m.L = 0 := by rw [l];simp [StarEdge.pairs]
  have bz : m.bal.bill m.o m.B = 0 := by
    simp [StarKernel.Plan.bill,z,q,StarKernel.Plan.atom,StarKernel.Plan.rel]
  have head : 1 / size (W s) ≤ m.bal.r := by
    have g : m.w.β * size (W s) ≤ size (W s) :=
      (m.w.deg m.v).trans (by exact_mod_cast card_le_univ _)
    exact (one_div_le_one_div_of_le (mul_pos m.w.db p) g).trans (le_max_left _ _)
  unfold overhead risk
  rw [bz,q,l,Nat.cast_one]
  simp only [mul_zero,zero_add,one_pow,one_mul,zero_mul,sub_zero,div_one,
    max_eq_left (pow_le_pow_left₀ (one_div_pos.mpr p).le head 2)]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg m.bal.rp.le (div_nonneg p.le (sub_nonneg.mpr h.le)))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ p).mp cap) (sub_nonneg.mpr h.le)

def initRisk := (scale b.β/(p.left 0-1))^2

theorem totalRisk (gu : b.γ ≤ 1) (first : p.parent 0 = none)
    (two : ∀ j < p.len, 0 < j → 2 ≤ p.L j) :
    ∑ j ∈ range p.len, (sched b).r j ≤
      initRisk b + 4*(1+b.c)*(b.R p.len-b.R 0) := by
  have cp := b.cp
  have ip : 0 ≤ initRisk b := sq_nonneg _
  have aux (n : ℕ) (hn : n ≤ p.len) :
      ∑ j ∈ range n, (sched b).r j ≤ initRisk b + 4*(1+b.c)*(b.R n-b.R 0) := by
    induction n with
    | zero => simpa using ip
    | succ j ih =>
      rw [sum_range_succ]
      have dp := StarRunE.rise b gu j hn
      by_cases big : 2 ≤ p.L j
      · have r : (sched b).r j ≤ 4*(1+b.c)*(b.R (j+1)-b.R j) := by
          refine capBound b j _ _ (by positivity) ?_
          intro s t e
          unfold go at e
          split at e
          · rename_i h
            cases e
            have u := (b.cert h).choose_spec
            exact (StarRunE.charge (turn h.1 h.2.1 (b.cert h).choose) big b.c u.1).trans
              (mul_le_mul_of_nonneg_left u.2.1 (by positivity))
          contradiction
        linarith [ih (by omega)]
      have z : j = 0 := by by_contra e; exact big (two j hn (by omega))
      subst j
      have sz : p.L 0 = 1 := by have := p.active 0 hn;omega
      rw [range_zero,sum_empty,zero_add]
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) dp))
      refine capBound b 0 _ _ ip ?_
      intro s t e
      unfold go at e
      split at e
      · rename_i h
        cases e
        unfold initRisk
        rw [p.amount h.2.1]
        apply single _ _ sz _ (b.cert h).choose_spec.2.2.2.2.2.2.1
        simp [StarFair.turn,StarFair.make,first]
      contradiction
  exact aux _ le_rfl
end
end StarRunF

namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)

def extra (d : ℕ) := 2*d*scale b.β*p.left 0*(b.R p.len-b.R 0) +
  2*(∑ j ∈ range p.len, count p j)*penalty b

omit [Fintype H] in
theorem telescopic (gu : b.γ ≤ 1) (d : ℕ) :
    ∑ j ∈ range p.len, feeCap b d j ≤ extra b d := by
  unfold feeCap extra
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add ?_ le_rfl
  rw [← sum_range_sub b.R p.len, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have bp := b.bp
  have z : p.left j-p.L j ≤ p.left 0 := by
    rw [Book.left,Book.left,p.empty,card_empty,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) (p.past j).card,Nat.cast_nonneg (α := ℝ) (p.L j)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by unfold scale;positivity))
    (StarRunE.rise b gu j (mem_range.mp hj))

theorem totalCost (gu : b.γ ≤ 1) (hd : 1 ≤ d)
    (bd : ∀ j < p.len, Branch (p.ord j) d) :
    ∑ j ∈ range p.len, (sched b).c j ≤
      2*(∑ j ∈ range p.len, count p j)/b.D + extra b d := by
  refine le_trans (sum_le_sum fun i hi => payStep b gu hd i (mem_range.mp hi) (bd _ (mem_range.mp hi))) ?_
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum]
  exact add_le_add le_rfl (telescopic b gu d)

def priceBound (d : ℕ) := Real.exp (initRisk b + 4*(1+b.c)*(b.R p.len-b.R 0)) *
    (2*(∑ j ∈ range p.len, count p j)/b.D + extra b d) / size (pool p.start)^2

theorem tariff (gu : b.γ ≤ 1) (hd : 1 ≤ d)
    (bd : ∀ j < p.len, Branch (p.ord j) d)
    (first : p.parent 0 = none) (two : ∀ j < p.len, 0 < j → 2 ≤ p.L j) :
    (sched b).plan.price ≤ priceBound b d := by
  rw [Schedule.exactPrice]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul (Real.exp_le_exp.mpr (totalRisk b gu first two)) (totalCost b gu hd bd)
    (sum_nonneg fun i _ => (sched b).cp i) (Real.exp_pos _).le

open StarConvert StarFive
theorem actual {p : ℕ → ℕ} {l K q : ℕ} {f : ℕ → Fin k}
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
    (u : Listing G B l f p) (deg : G.maxDegree ≤ d) (a : Calendar p d K (range l) (q+1))
    (J : H → Finset H) (W : Finset H) (v : H) (fit : l ≤ k) (room : l < W.card)
    (b : Budget (realBook a u.inj J W v fit room) T)
    (gu : b.γ ≤ 1) (hd : 1 ≤ d) (kp : 2 ≤ K) :
    (sched b).plan.price ≤ priceBound b d := by
  apply tariff b gu hd (fun j _ => realBranch u deg a J W v fit room j)
  · simp only [realBook,(a.first 0 (Nat.succ_pos _)).mpr rfl,if_true]
  exact fun j hj jp => kp.trans (later a j hj jp)
end
end StarRunF

namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section

variable {S V : Type} [Fintype S] [Fintype V]
    (K : ℕ → S → Law V) (U : ℕ → S → V → S) (s₀ : S)
    (ok : ℕ → S → V → Prop)

def trail : ℕ → S → Prop
  | 0, s => s = s₀
  | j+1, s => ∃ x v, trail j x ∧ 0 < (K j x).p v ∧ ok j x v ∧ U j x v = s

theorem escape (δ : ℕ → ℝ) (n : ℕ)
    (bound : ∀ j < n, ∀ s, trail K U s₀ ok j s →
      mass (K j s).p (fun v => ¬ok j s v) ≤ δ j) (dp : ∀ j < n, 0 ≤ δ j) :
    mass (run (pureLaw s₀) K U n).p (fun s => ¬trail K U s₀ ok n s) ≤
      ∑ j ∈ range n, δ j := by
  induction n with
  | zero => simp [mass_mean,run,mean_pure,trail]
  | succ n ih =>
    let q := run (pureLaw s₀) K U n
    have h := ih (fun j hj => bound j (by omega)) (fun j hj => dp j (by omega))
    rw [sum_range_succ,mass_mean,evolve]
    refine le_trans ?_ (add_le_add h le_rfl)
    rw [mass_mean,← mean_const q (δ n)]
    unfold mean
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro s _
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (q.pos s)
    by_cases g : trail K U s₀ ok n s
    · simp only [if_neg (not_not.mpr g),zero_add]
      refine le_trans ?_ (bound n (by omega) s g)
      rw [mass_mean]
      apply sum_le_sum
      intro v _
      rcases ((K n s).pos v).eq_or_lt with e|e
      · simp [← e]
      by_cases r : ok n s v
      · have z : trail K U s₀ ok (n+1) (U n s v) := ⟨s,v,g,e,r,rfl⟩
        simp [r,z]
      simp only [r,not_false_eq_true,if_true]
      split <;> simp [e.le]
    · simp only [if_pos g]
      refine le_trans ?_ (le_add_of_nonneg_right (dp n (by omega)))
      conv_rhs => rw [← (K n s).total]
      apply sum_le_sum
      intro i _
      split <;> simp [(K n s).pos i]
end
end StarTogether

namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section

variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
  (q : Serial S H b)
  (ok : Equiv.Perm H → ℕ → Tape b (Hist S H) → Hist S H → Prop)

def complete (n : ℕ) (z : Z S H (Fin b)) :=
  trail (q.next z.1) StarWalk.write (fun _ => q.init) (ok z.1) n z.2

theorem history (σ : Equiv.Perm H) (n : ℕ) (f : Tape b (Hist S H))
    (hf : complete q ok n (σ,f)) (i : Fin b) (hi : i.val < n) :
    ∃ g, complete q ok i.val (σ,g) ∧ (∀ k : Fin b, k.val < i.val → f k = g k) ∧
      0 < ((q.tree σ i g).paths (q.steps i)).p (f i) ∧ ok σ i.val g (f i) := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    change trail (q.next σ) StarWalk.write (fun _ => q.init) (ok σ) (n+1) f at hf
    obtain ⟨a,v,ha,hv,y,rfl⟩ := hf
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · obtain ⟨g,u,e,l,r⟩ := ih a ha h
      exact ⟨g,u,fun k hk => by simp [StarWalk.write,(hk.trans h).ne,e k hk],
        by simpa [StarWalk.write,h.ne] using l,by simpa [StarWalk.write,h.ne] using r⟩
    subst n
    exact ⟨a,ha,fun k hk => by simp [StarWalk.write,hk.ne],
      by simpa [Serial.next,StarWalk.write] using hv,by simpa [StarWalk.write] using y⟩

variable [Fintype (Equiv.Perm H)]
theorem batch (δ : ℕ → ℝ) (dp : ∀ i < b, 0 ≤ δ i)
    (small : ∀ σ (i : Fin b) g, complete q ok i.val (σ,g) →
      mass ((q.tree σ i g).paths (q.steps i)).p (fun z => ¬ ok σ i.val g z) ≤ δ i.val) :
    mass (joint q.law).p (fun z => ¬complete q ok b z) ≤ ∑ j ∈ range b, δ j := by
  rw [mass_mean,disintegrate]
  refine (upper _ _ (fun _ => ∑ j ∈ range b, δ j) ?_).trans (mean_const _ _).le
  intro σ
  rw [← mass_mean (q.law σ) (fun f => ¬complete q ok b (σ,f))]
  apply escape (q.next σ) StarWalk.write (fun _ => q.init) (ok σ) δ b _ dp
  intro j hj f hf
  simpa only [Serial.next,dif_pos hj] using small σ ⟨j,hj⟩ f hf

variable {U I : Type} [Fintype U] [Fintype I]
  (P : ℕ → U → Serial S H b) (F : ℕ → U → Z S H (Fin b) → U)
  (Y : I → U → ℝ) (R : U → ℝ) (s₀ : U)
  (req : ℕ → U → Equiv.Perm H → ℕ → Tape b (Hist S H) → Hist S H → Prop)
def clean := trail (Serial.outer P) (stop Y R F) s₀
  (fun j s z => bad Y R s ∨ complete (P j s) (req j s) b z)

omit [Fintype I] in
theorem allBatches (δ : ℕ → ℕ → ℝ) (n : ℕ)
    (dp : ∀ j < n, ∀ i < b, 0 ≤ δ j i)
    (small : ∀ j < n, ∀ s, clean P F Y R s₀ req j s → ¬bad Y R s →
      ∀ σ (i : Fin b) g, complete (P j s) (req j s) i.val (σ,g) →
      mass (((P j s).tree σ i g).paths ((P j s).steps i)).p
        (fun z => ¬ req j s σ i.val g z) ≤ δ j i.val) :
    mass (stopped (Serial.outer P) F Y R s₀ n).p (fun s => ¬clean P F Y R s₀ req n s) ≤
      ∑ j ∈ range n, ∑ i ∈ range b, δ j i := by
  apply escape (Serial.outer P) (stop Y R F) s₀
    (fun j s z => bad Y R s ∨ complete (P j s) (req j s) b z)
    (fun j => ∑ i ∈ range b, δ j i) n _ (fun j hj => sum_nonneg fun i hi => dp j hj i (mem_range.mp hi))
  intro j hj s hs
  by_cases e : bad Y R s
  · simp only [e,true_or,not_true_eq_false]
    simp only [mass,if_false,sum_const_zero]
    exact sum_nonneg fun i hi => dp j hj i (mem_range.mp hi)
  simp only [e,false_or]
  exact batch _ _ _ (dp j hj) (small j hj s hs e)
end
end StarTogether

namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section

variable {S H : Type} [Fintype S] [Fintype H] {b : ℕ}
variable [Fintype (Equiv.Perm H)]
variable {U I : Type} [Fintype U] [Fintype I]
  (P : ℕ → U → Serial S H b) (F : ℕ → U → Z S H (Fin b) → U)
  (Y : I → U → ℝ) (R : U → ℝ) (s₀ : U)
  (req : ℕ → U → Equiv.Perm H → ℕ → Tape b (Hist S H) → Hist S H → Prop)
  (A : ∀ j s, Serial.Charges (P j s)) (V : H → U → ℝ)
open StarFlow.Serial
theorem allSafe (n : ℕ) (c u t w : ℝ) (hc : 0 < c) (ht : 0 ≤ t)
    (ctl : Control (outer P) F Y R c n) (init : ∀ i, |Y i s₀| + u ≤ R s₀)
    (start : ∀ x, V x s₀ = 0) (track : Tracks P F Y R V A n)
    (ε : ℝ) (refund : mass (stopped (outer P) F Y R s₀ n).p
      (fun s => ¬clean P F Y R s₀ req n s) ≤ ε)
    (small : Fintype.card I * (2 * exp (-t*u + n*((t*c)^2/2))) +
        Fintype.card H * exp (-w) + ε < 1) :
    ∃ s, safeTrace (outer P) F Y R s₀ n s ∧ clean P F Y R s₀ req n s ∧ ∀ x, V x s < w := by
  let p := stopped (outer P) F Y R s₀ n
  have h : StarEdge.mass p.p (fun s => ∃ x, w ≤ V x s) ≤ Fintype.card H * exp (-w) := by
    refine (StarEdge.cover p.pos univ _ (fun x s => w ≤ V x s)
      (fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩)).trans ?_
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    have a := mul_le_mul_of_nonneg_left (chainExp P A F Y R s₀ V n start track x) (exp_pos (-w)).le
    rw [mul_one] at a
    refine le_trans ?_ a
    unfold StarEdge.mass mean
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    dsimp only
    rw [mul_left_comm,← exp_add]
    split
    · exact le_mul_of_one_le_right (p.pos s) (one_le_exp_iff.mpr (by linarith))
    · exact mul_nonneg (p.pos _) (exp_pos _).le
  have lt := lt_of_le_of_lt (add_le_add (add_le_add
    (azuma (outer P) F Y R s₀ c u t n hc ht ctl init) h) refund) small
  by_contra! no
  apply not_le.mpr lt
  rw [← p.total]
  unfold StarEdge.mass
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  dsimp only
  have m := p.pos s
  rcases m.eq_or_lt with hz|hz
  · unfold p at hz; simp [p,← hz]
  by_cases hs : bad Y R s
  · simp only [if_pos hs]
    split_ifs <;> linarith
  by_cases hc : clean P F Y R s₀ req n s
  · have hh := no s (recover (outer P) F Y R s₀ n s hs hz) hc
    rw [if_pos hh]
    split_ifs; linarith
  rw [if_pos hc]
  split_ifs <;> linarith
end
end StarTogether

namespace StarRunF
open StarFlow StarWalk StarStop StarState StarClock Finset StarFair StarLocal StarDebit StarRates
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k d : ℕ} {p : Book H k} {T : I → Finset H} (b : Budget p T)

theorem approved (x : Hist (State k H) H) (pos : 0 < (law b p.len).p x) (g : ¬fail b x) :
    b.TraceF p.len x.1 ∧ p.Valid p.len x.1 := by
  suffices ht : b.TraceF p.len x.1 from ⟨ht,(b.validF _ le_rfl _ ht).1⟩
  apply recover _ _ _ _ _ _ _ g
  have h := project b p.len (fun s => if s = x.1 then 1 else 0)
  simp only [mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  rw [← h]
  exact sum_pos' (fun i _ => by split <;> simp [Law.pos]) ⟨x,mem_univ _,by simpa using pos⟩
end
end StarRunF

namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section

open StarClock StarState StarFair StarDebit StarRunF
variable {H I : Type} [Fintype H] {k b d : ℕ}

structure Job (H I : Type) [Fintype H] (k d : ℕ) where
  p : Book H k
  T : I → Finset H
  budget : Budget p T
  hp : 0 < p.len
  gu : budget.γ ≤ 1
  hd : 1 ≤ d
  branch : ∀ j < p.len, Branch (p.ord j) d
  first : p.parent 0 = none
  later : ∀ j < p.len, 0 < j → 2 ≤ p.L j

abbrev Row (k : ℕ) (H : Type) := Hist (State k H) H
structure Group (H I : Type) [Fintype H] (k d b : ℕ) where
  init : Row k H
  job : Equiv.Perm H → Fin b → Tape b (Row k H) → Job H I k d
  len : Fin b → ℕ
  A : Fin b → Finset H
  c : Fin b → ℝ
  steps : ∀ σ i f, len i = (job σ i f).p.len
  inside : ∀ σ i f x, x ∈ pool (job σ i f).p.start → σ x ∈ A i
  price : ∀ σ i f, priceBound (job σ i f).budget d ≤ c i

namespace Group
variable (q : Group H I k d b)
def serial : Serial (State k H) H b where
  init := q.init
  tree := fun σ i f => (sched (q.job σ i f).budget).plan
  steps := q.len
  A := q.A
  c := q.c
  inside := q.inside
  price := by
    intro σ i f
    let a := q.job σ i f
    exact (tariff a.budget a.gu a.hd a.branch a.first a.later).trans (q.price σ i f)

def accepted (σ : Equiv.Perm H) (j : ℕ) (g : Tape b (Row k H)) (z : Row k H) :=
  ∀ h : j < b, ¬ fail (q.job σ ⟨j,h⟩ g).budget z

def good (j) (z) := complete q.serial q.accepted j z

theorem realize (σ : Equiv.Perm H) (f : Tape b (Row k H))
    (h : q.good b (σ,f)) (i : Fin b) :
    ∃ g, q.good i.val (σ,g) ∧ (∀ j : Fin b, j.val < i.val → f j = g j) ∧
    let a := q.job σ i g
    a.budget.TraceF a.p.len (f i).1 ∧ a.p.Valid a.p.len (f i).1 := by
  obtain ⟨g,hg,e,l,r⟩ := history q.serial q.accepted σ b f h i i.isLt
  refine ⟨g,hg,e,?_⟩
  change 0 < ((sched (q.job σ i g).budget).plan.paths (q.len i)).p (f i) at l
  rw [q.steps σ i g] at l
  exact approved _ _ l (r i.isLt)

variable [Fintype I]
theorem ticket (σ : Equiv.Perm H) (i : Fin b) (g : Tape b (Row k H)) :
    mass ((q.serial.tree σ i g).paths (q.serial.steps i)).p
      (fun z => ¬ q.accepted σ i.val g z) ≤ loss (q.job σ i g).budget := by
  let a := q.job σ i g
  change mass ((sched a.budget).plan.paths (q.len i)).p _ ≤ _
  rw [q.steps σ i g]
  refine le_trans (StarEdge.mono (law a.budget a.p.len).pos ?_) (failure a.budget a.hp)
  intro z hz
  by_contra e
  exact hz (fun _ => e)
end Group
end
end StarTogether

namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section

open StarState StarRunF
variable {U H I : Type} [Fintype H] [Fintype I] [Fintype U] [Nonempty H]
  [Fintype (Equiv.Perm H)] {k d b : ℕ}
  (Q : ℕ → U → Group H I k d b)
  (F : ℕ → U → Z (State k H) H (Fin b) → U)
  (J : U → H → Finset H) (M : H × H → U → ℝ)
  (γ : ℝ) (s₀ : U) (V : H → U → ℝ)

def family (j : ℕ) (s : U) := (Q j s).serial
def checks (j : ℕ) (s : U) := (Q j s).accepted
def valid := clean (family Q) F M (fun _ => γ) s₀ (checks Q)

omit [Fintype U] [Fintype I] [Nonempty H] in
theorem previous (j : ℕ) (s : U) (ok : valid Q F M γ s₀ (j+1) s)
    (h : ¬bad M (fun _ => γ) s) :
    ∃ x z, valid Q F M γ s₀ j x ∧ ¬bad M (fun _ => γ) x ∧
    0 < (Serial.outer (family Q) j x).p z ∧ (Q j x).good b z ∧ F j x z = s := by
  obtain ⟨x,z,p,w,t,e⟩ := ok
  have g : ¬bad M (fun _ => γ) x := by
    intro f
    simp [stop,f] at e
    exact h (e ▸ f)
  exact ⟨x,z,p,g,w,t.resolve_left g,by simpa [stop,g] using e⟩

theorem simultaneous (A : ∀ j s, Serial.Charges (family Q j s))
    (T : ℕ) (D ε : ℝ) (tp : 0 < T) (dp : 0 < D) (ep : 0 ≤ ε)
    (zero : ∀ i, M i s₀ = 0) (start : ∀ x, V x s₀ = 0)
    (upd : ∀ j < T, ∀ s, ¬bad M (fun _ => γ) s → ∀ i z,
      M i (F j s z) - M i s = (family Q j s).diff (J s) (Fintype.card H) i z)
    (deg : ∀ j < T, ∀ s, ¬bad M (fun _ => γ) s → ∀ z, 0 < (Serial.outer (family Q) j s).p z →
      ∀ x, ((unionAt z.2 x).card : ℝ) ≤ D)
    (track : Serial.Tracks (family Q) F M (fun _ => γ) V A T)
    (margin : (2*D/Fintype.card H)*√(2*T*log (8*(Fintype.card (H × H) : ℝ))) ≤ γ)
    (small : ∀ j < T, ∀ s, valid Q F M γ s₀ j s → ¬bad M (fun _ => γ) s →
      ∀ σ (i : Fin b) g, (Q j s).good i.val (σ,g) →
        loss ((Q j s).job σ i g).budget ≤ ε)
    (total : (T:ℝ)*(b*ε) < 1/2) :
    ∃ s, safeTrace (Serial.outer (family Q)) F M (fun _ => γ) s₀ T s ∧
      valid Q F M γ s₀ T s ∧ ∀ x, V x s < log (4*Fintype.card H) := by
  let n := (Fintype.card H : ℝ)
  have np : 0 < n := by unfold n;exact_mod_cast (Fintype.card_pos (α := H))
  let c := 2*D/n
  have cp : 0 < c := by unfold c;positivity
  have gp : 0 ≤ γ := le_trans (mul_nonneg cp.le (sqrt_nonneg _)) margin
  have ip : (1:ℝ) ≤ Fintype.card (H × H) := by
    exact_mod_cast (show 1 ≤ Fintype.card (H × H) from Fintype.card_pos)
  have refund := allBatches (family Q) F M (fun _ => γ) s₀ (checks Q)
    (fun _ _ => ε) T (fun _ _ _ _ => ep)
    (fun j hj s hs good σ i g h => ((Q j s).ticket σ i g).trans (small j hj s hs good σ i g h))
  simp only [sum_const,card_range,nsmul_eq_mul] at refund
  refine allSafe (family Q) F M (fun _ => γ) s₀ (checks Q) A V T c γ (γ/(T*c^2)) (log (4*n)) cp
    (by positivity) (Serial.controlPairs (family Q) F J M T n D γ np upd deg)
    (fun i => by simp [zero]) start track _ refund ?_
  have z := add_lt_add_of_le_of_lt (StarMargin.numeric T _ n c γ tp ip np cp margin) total
  exact z.trans_eq (by norm_num)
end
end StarTogether

namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}

theorem tailFleet (g α h n m C I : ℝ)
    (gp : 0 < g) (ap : 0 < α) (hp : 0 < h) (np : 0 < n) (mp : 0 < m)
    (mn : m ≤ n) (ip : I ≤ C*n^2) (large : 960*C < exponent g α h ^ 5*n) :
    I*(2*Real.exp (-(g^2)/(2*m*(h/(α*n))^2))) < 1/(4*n^2) := by
  let x := exponent g α h
  let y := g^2/(2*m*(h/(α*n))^2)
  have xp : 0 < x := by unfold x exponent;positivity
  have u : x*n ≤ y := by
    calc
      _ = g^2/(2*n*(h/(α*n))^2) := by unfold x exponent;field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have a := Real.pow_div_factorial_le_exp (x*n) (by positivity) 5
  norm_num [Nat.factorial] at a
  have v := a.trans (Real.exp_le_exp.mpr u)
  rw [neg_div,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
  change I*2*(4*n^2) < Real.exp y
  change 960*C < x^5*n at large
  linarith only [v,mul_lt_mul_of_pos_right large (pow_pos np 4),
    mul_le_mul_of_nonneg_right ip (sq_nonneg n)]

open StarHost
variable [Fintype I] {β γ α g u D : ℝ}
theorem fine (c : Book H k) (T : I → Finset H) (b : Fit c d K α)
    (a : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 (size H))
    (many : 2880 < exponent g α (width d K)^5*size H)
    (sym : ∀ x y, y ∈ c.J x ↔ x ∈ c.J y)
    (deg : ∀ x, |frac univ (c.J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (c.J x ∩ c.J y))
    (exc : size H-(pool c.start).card ≤ g*size H)
    (lists : Fintype.card I ≤ Fintype.card H ^ 2) :
    ∃ z : Budget c T, z.ref = (fun i => frac univ (sets c T i)) ∧
      z.R c.len ≤ 5*g ∧ z.R 0 = 2*g ∧ z.γ = γ ∧ z.β = β ∧ z.D = D ∧
      z.u = u ∧ z.B = 5*g ∧ z.c = width d K/(α*size H) ∧ (Fintype.card (Tests H I):ℝ)*
        (2*Real.exp (-(z.gap^2)/(2*c.len*z.c^2))) < 1/(4*size H^2) := by
  have n : 0 < size H := by exact_mod_cast b.pos.trans_le b.length
  have h : 0 < width d K := by unfold width;positivity
  have ap := a.ap
  have gp := a.gp
  have m (j) (hj : j < c.len) : α*size H ≤ c.left j :=
    (b.room j hj).trans (sub_le_self _ (Nat.cast_nonneg _))
  have z (j) (hj : j < c.len) : 0 < c.left j := (mul_pos ap n).trans_le (m j hj)
  have wp : 0 < (pool c.start).card := Nat.zero_lt_of_lt c.room
  let r := fun i => frac univ (sets c T i)
  let cost := fun j => 2*g + ∑ i ∈ range j, drift c i β γ
  let B : Budget c T := {
    ref := r
    D := D
    β := β
    γ := γ
    u := u
    B := 5*g
    K := fun j => ⌊3/2*γ*c.left j⌋₊
    R := cost
    c := width d K/(α*size H)
    gap := g
    sym := sym
    bp := a.bp
    gp := gp
    cp := by positivity
    margin := a.gap
    low := a.low
    flat := a.flat
    degree := deg
    code := by
      intro j hj
      have p := z j hj
      have t := num.rounding.trans (mul_le_mul_of_nonneg_left (m j hj) gp.le)
      refine ⟨by linarith [Nat.lt_floor_add_one (3/2*γ*c.left j)],fun x y => ?_⟩
      change _ ≤ (frac univ (c.J x ∩ c.J y)-5*g)*c.left j
      exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right
        (by linarith [co x y]) p.le)
    small := by
      intro j hj
      have bp := a.bp
      have s : 0 ≤ scale β := by unfold scale;positivity
      rw [← mul_div_assoc,div_le_iff₀ (z j hj)]
      linarith only [mul_le_mul_of_nonneg_right (pairs _ (b.high j hj)) s,
        num.small.trans (m j hj)]
    noise := fun j hj => div_le_div₀ h.le (b.high j hj) (mul_pos ap n) (b.room j hj)
    grow := by intro j _;unfold cost;rw [sum_range_succ];linarith
    bound := by
      intro j hj
      unfold cost
      linarith only [(prefixBound b ap num.kp β γ a.bp gp a.gu R j hj).trans num.drift]
    start := by
      intro i
      have w := (mask (pool c.start) (sets c T i) wp).trans ((div_le_iff₀ n).mpr exc)
      simp only [cost,range_zero,sum_empty,add_zero,r]
      linarith }
  refine ⟨B,rfl,B.bound _ le_rfl,by simp [B,cost],rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  have j : (Fintype.card (Tests H I):ℝ) ≤ 3*size H^2 := by
    simp only [Tests,Fintype.card_sum,Fintype.card_prod]
    have y : Fintype.card H + Fintype.card H * Fintype.card H + Fintype.card I ≤
        3*Fintype.card H^2 := by nlinarith
    exact_mod_cast y
  exact tailFleet g α _ (size H) _ 3 _ a.gap ap h n (by exact_mod_cast b.pos)
    (by exact_mod_cast b.length) j (by norm_num;exact many)
end
end StarSum

namespace StarSum
open Finset StarFair StarClock StarState StarLocal StarFive StarConvert
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k l d K R q : ℕ} {p : ℕ → ℕ} {f : ℕ → Fin k}

theorem many (d : ℕ) (β γ α g C : ℝ) (bp : 0 < β) (gp : 0 < γ) (_gu : γ ≤ 1)
    (ap : 0 < α) (p : 0 < g) :
    ∃ K R N : ℕ, 2 ≤ K ∧ ∀ n : ℕ, N ≤ n → Numeric d K R β γ α g C n ∧ 2880 < exponent g α (width d K)^5*n := by
  let A := scale β
  have a : 0 < A := by unfold A scale;positivity
  obtain ⟨R,r⟩ := exists_pow_lt_of_lt_one (show 0 < g/(A/α) by positivity)
    (show 1-γ/4 < 1 by linarith)
  let P := (d+1:ℝ)^(2*R)
  obtain ⟨K,hk⟩ := exists_nat_gt (max 1 ((A/α)*P/g))
  obtain ⟨kp1,k⟩ := max_lt_iff.mp hk
  have kp : 0 < (K:ℝ) := lt_trans (by unfold P;positivity) k
  let h := width d K
  have hp : 0 < h := by unfold h width;positivity
  have e : 0 < exponent g α h := by unfold exponent;positivity
  obtain ⟨N,z⟩ := exists_nat_gt (max (max (max (4/α) (2/(γ*α))) (h^2*A/α))
    (max ((A^2*h^2/g)/α^2) (12*C/exponent g α h^3)))
  obtain ⟨M,rM⟩ := exists_nat_gt (2880/exponent g α h^5)
  have high : (1:ℕ) < K := by exact_mod_cast kp1
  refine ⟨K,R,max M N,high,fun n hn => ⟨?_,?_⟩⟩
  case refine_2 =>
    have v := (div_lt_iff₀ (pow_pos e 5)).mp (rM.trans_le (show (M:ℝ) ≤ n by exact_mod_cast (le_max_left _ _).trans hn))
    rwa [mul_comm] at v
  have hn : N ≤ n := (le_max_right _ _).trans hn
  obtain ⟨u,v⟩ := max_lt_iff.mp (z.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn))
  obtain ⟨x,y⟩ := max_lt_iff.mp u
  obtain ⟨x,rr⟩ := max_lt_iff.mp x
  obtain ⟨i,j⟩ := max_lt_iff.mp v
  have np := lt_trans (by positivity : 0 < 4/α) x
  refine ⟨by exact_mod_cast kp,by rw [mul_comm];exact ((div_lt_iff₀ ap).mp x).le,
    by rw [← mul_assoc,mul_comm _ (n:ℝ)];exact ((div_lt_iff₀ (mul_pos gp ap)).mp rr).le,
    by rw [mul_comm α];exact ((div_lt_iff₀ ap).mp y).le,?_,
    by rw [mul_comm _ (n:ℝ)];exact (div_lt_iff₀ (pow_pos e _)).mp j⟩
  have u₁ : A^2*h^2/(α^2*n) < g := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [((div_lt_iff₀ p).mp ((div_lt_iff₀ (pow_pos ap 2)).mp i))]
  have u₂ : A/α*(1-γ/4)^R < g := by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp r
  have u₃ : A/α*(P/K) < g := by
    rw [← mul_div_assoc,div_lt_iff₀ kp,mul_comm g]
    exact (div_lt_iff₀ p).mp k
  change A^2*h^2/(α^2*n) + A/α*((1-γ/4)^R + P/K) ≤ 3*g
  linarith only [u₁,u₂,u₃]
end
end StarSum

namespace StarTogether
open StarWalk StarStop StarEdge StarBatch StarFlow StarPrefix StarLocal Finset Real
open scoped Classical
noncomputable section

open StarFive StarState StarHost StarClock StarFair StarSum StarDebit StarConvert StarRunF
variable {k d K R q n : ℕ} {H I : Type} [Fintype H] [Fintype I]
    {β γ α g u D : ℝ} {f : ℕ → Fin k} {p : ℕ → ℕ}

theorem common (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (e : Fin k ↪ Fin n)
    (li : Listing G B B.card f p) (full : (range B.card).image f = B)
    (deg : G.maxDegree ≤ d) (hd : 1 ≤ d) (a : Calendar p d K (range B.card) (q+1))
    (few : q*K < B.card) (kp : 2 ≤ K)
    (J : H → Finset H) (W : Finset H) (T : I → Finset H)
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 (size H))
    (many : 2880 < exponent g α (width d K)^5*size H)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : size H-W.card ≤ g*size H) (space : α*size H ≤ (W.card:ℝ)-B.card)
    (lists : Fintype.card I ≤ Fintype.card H ^ 2) :
    ∃ j : Job H I n d, j.p.len = q+1 ∧ pool j.p.start = W ∧ j.p.J = J ∧
      loss j.budget < 1/(4*size H^2) ∧ j.budget.D = D ∧ j.budget.β = β ∧
      j.budget.γ = γ ∧ j.budget.u = u ∧ j.budget.B = 5*g ∧ j.budget.R 0 = 2*g ∧
      j.budget.R j.p.len ≤ 5*g ∧ j.budget.c = width d K/(α*size H) ∧
      ∀ s, j.p.Valid j.p.len s →
        StarBud.Placed G B J W (s.2.2 ∘ e) ∧ (pool s).card + B.card = W.card := by
  let y := fun i => e (f i)
  have fi : Set.InjOn y ↑(range B.card) :=
    fun _ h _ r z => li.inj h r (e.injective z)
  have fit : B.card ≤ n := by
    have t := card_le_univ (B.image e)
    simpa [card_image_of_injective _ e.injective] using t
  have room : B.card < W.card := by
    exact_mod_cast (show (B.card:ℝ) < W.card by linarith [num.size])
  obtain ⟨v,_⟩ := card_pos.mp (Nat.zero_lt_of_lt room)
  let c := realBook a fi J W v fit room
  have eq : c.past (q+1) = B.image e := by
    change (a.past (q+1)).image y = _
    rw [a.finish]
    exact (image_image (s := range B.card) (f := f) (g := e)).symm.trans (congrArg (image e) full)
  have fs : Fit c d K α := by
    refine ⟨Nat.succ_pos _,?_,?_,?_,?_,?_⟩
    · change α*size H ≤ (W.card:ℝ)-(c.past (q+1)).card
      rw [eq,card_image_of_injective _ e.injective];exact space
    · intro i _
      change ((block a i).card:ℝ) ≤ _
      unfold width block
      exact_mod_cast a.high _ (Nat.lt_succ_of_le (min_le_right i q))
    · exact few.le.trans (room.le.trans (card_le_univ _))
    · simp only [c,realBook,(a.first 0 (Nat.succ_pos _)).mpr rfl,if_true]
    intro i _ r
    exact (piece a i).shallow (StarConvert.sub a i) (li.degree deg) r
  obtain ⟨w,_,r,r0,wg,wb,wd,wu,wh,wc,t⟩ := fine c T fs reg num many sym high co exc lists
  let j : Job H I n d := ⟨c,T,w,fs.pos,wg.trans_le reg.gu,hd,
    fun i _ => branch (piece a i) (StarConvert.sub a i) (li.degree deg),fs.first,
    fun i hi h => kp.trans (later a i hi h)⟩
  refine ⟨j,rfl,rfl,rfl,t,wd,wb,wg,wu,wh,r0,r,wc,?_⟩
  intro s valid
  change c.Valid (q+1) s at valid
  have land (x) (hx : x ∈ B) : e x ∈ c.past (q+1) := eq.symm ▸ mem_image_of_mem _ hx
  refine ⟨⟨fun x hx z hz l => e.injective (valid.2.1 (land x hx) (land z hz) l),
    fun x hx => valid.2.2.2.2.2.1 _ (land x hx),?_⟩,?_⟩
  · have edge (i j : ℕ) (ij : i < j) (jl : j < B.card) (h : G.Adj (f i) (f j)) :
        s.2.2 (y j) ∈ J (s.2.2 (y i)) := by
      have z := ((li.parent j jl (by omega)).2 i ij).mp h
      exact valid.2.2.2.2.2.2 (y i) (y j)
        ⟨j,by rw [a.finish];exact mem_range.mpr jl,by omega,congrArg y z.symm,rfl⟩
    intro x hx z hz h
    rw [← full] at hx hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    rcases lt_trichotomy i j with lt|l|lt
    · exact edge i j lt (mem_range.mp hj) h
    · exact (h.ne (congrArg f l)).elim
    exact (sym _ _).mp (edge j i lt (mem_range.mp hi) h.symm)
  have t' := valid.2.2.2.1
  rw [eq,card_image_of_injective _ e.injective] at t'
  exact t'
end
end StarTogether

namespace StarLimit
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n k d : ℕ}

def stars (A : ℕ → Fin n) (h : ℕ → ℕ) (i : ℕ) : Finset (Sym2 (Label n)) :=
  insert s(.inr (i,0),.inl (A i))
    ((range (h i+1)).image (fun j => s(.inr (i,0),.inr (i,j+1))))

theorem cutCount (G : SimpleGraph (Fin k)) (t : G.IsTree) (C : SimpleGraph (Fin n))
    (g : Fin k ↪ Label n) (A : ℕ → Fin n) (h : ℕ → ℕ) (I : Finset ℕ)
    (hd : ∀ i ∈ I, h i ≤ d)
    (cover : ∀ e ∈ (G.map g).edgeSet, (∃ z ∈ C.edgeSet, e = Sym2.map Sum.inl z) ∨
      ∃ i ∈ I, Virtual A h i e) :
    k-1 ≤ C.edgeFinset.card + I.card*(d+2) := by
  let f : Sym2 (Fin n) → Sym2 (Label n) := Sym2.map Sum.inl
  have cap (i) (hi : i ∈ I) : (stars A h i).card ≤ d+2 := by
    unfold stars
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine card_image_le.trans ?_
    rw [card_range];have := hd i hi;omega
  have sub : G.edgeFinset.image g.sym2Map ⊆ C.edgeFinset.image f ∪ I.biUnion (stars A h) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have hit : g.sym2Map e ∈ (G.map g).edgeSet := by
      rw [SimpleGraph.edgeSet_map]
      exact ⟨e,mem_edgeFinset.mp he,rfl⟩
    rcases cover _ hit with ⟨z,hz,l⟩|⟨i,hi,l⟩
    · exact mem_union_left _ (mem_image.mpr ⟨z,mem_edgeFinset.mpr hz,l.symm⟩)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rcases l with ⟨j,hj,e⟩|e
    · exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr hj,e.symm⟩)
    exact mem_insert.mpr (Or.inl e)
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ g.sym2Map.injective] at a
  have z := t.card_edgeFinset
  rw [Fintype.card_fin] at z
  rw [show k-1 = G.edgeFinset.card by omega]
  refine a.trans (Nat.add_le_add card_image_le (card_biUnion_le.trans ?_))
  simpa using sum_le_sum cap

theorem lower (S : Finset ℕ) (pos : ∀ i ∈ S, 2 ≤ i) :
    S.card*(S.card+1) ≤ 2*∑ i ∈ S, (i-1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let m := S.max' h
      have hm : m ∈ S := S.max'_mem h
      have hi := ih _ (erase_ssubset hm) (fun i r => pos i (mem_of_mem_erase r))
      have bound : S.card ≤ m-1 := by
        have sub : S ⊆ Icc 2 m := fun i h => mem_Icc.mpr ⟨pos _ h,le_max' _ _ h⟩
        have u := card_le_card sub
        rw [Nat.card_Icc] at u;omega
      rw [← sum_erase_add S _ hm,← card_erase_add_one hm]
      rw [← card_erase_add_one hm] at bound
      nlinarith
    simp [not_nonempty_iff_eq_empty.mp h]
end
end StarLimit

namespace StarLimit
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n k d : ℕ}

theorem stock (F : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n)))
    (sub : E ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset)
    (avoid : Disjoint E F.edgeFinset) (high : ∀ x, 17*n ≤ 20*F.degree x) :
    40*E.card + 17*n*n ≤ 20*n*(n-1) := by
  have a := sum_le_sum (s := univ) (fun x _ => high x)
  rw [← mul_sum _ _ (20:ℕ),F.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at a
  have u : E ∪ F.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    refine union_subset sub ?_
    intro x hx
    rw [mem_edgeFinset] at hx ⊢
    exact SimpleGraph.edgeSet_mono le_top hx
  have v := card_le_card u
  rw [card_union_of_disjoint avoid,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,
    Nat.choose_two_right] at v
  nlinarith [Nat.div_mul_le_self (n*(n-1)) 2]

theorem obstruction {m E : ℕ} (big : 100*(d+3) ≤ n) (many : n ≤ 2*m+3)
    (used : m*(m+1) ≤ 2*E + 2*(n-1)*(d+2))
    (left : 40*E+17*n*n ≤ 20*n*(n-1)) : False := by
  have h : n*n ≤ (2*m+3)^2 := by nlinarith
  have a : (n-1)*(d+2) ≤ n*(d+2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have b : n*(n-1) ≤ n*n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have c : n*n ≤ 4*m*(m+1)+6*n := by
    by_cases e : 2*m ≤ n
    · nlinarith
    nlinarith
  nlinarith only [a,b,c,used,left,Nat.mul_le_mul_left n big,show n*n > 0 by
    have : 0 < n := by omega
    positivity]

theorem volume (O : Finset ℕ) (pos : ∀ k ∈ O, 2 ≤ k)
    (T : ∀ k, SimpleGraph (Fin k)) (tree : ∀ k ∈ O, (T k).IsTree)
    (C : ℕ → SimpleGraph (Fin n)) (g : ∀ k, Fin k ↪ Label n)
    (A : ℕ → Fin n) (h : ℕ → ℕ) (o : ℕ → ℕ) (hd : ∀ i < n-1, h i ≤ d)
    (sep : (↑O : Set ℕ).PairwiseDisjoint fun k => (C k).edgeFinset)
    (cover : ∀ k ∈ O, ∀ e ∈ ((T k).map (g k)).edgeSet,
      (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
      ∃ i < n-1, o i = k ∧ Virtual A h i e) :
    O.card*(O.card+1) ≤ 2*(O.biUnion fun k => (C k).edgeFinset).card + 2*(n-1)*(d+2) := by
  let I := fun k => (range (n-1)).filter fun i => o i = k
  have count : ∑ k ∈ O, (I k).card ≤ n-1 := by
    have pd : (↑O : Set ℕ).PairwiseDisjoint I := by
      intro i _ j _ ne
      exact disjoint_left.mpr fun _ u v => ne ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
    rw [← card_biUnion pd]
    have sub : O.biUnion I ⊆ range (n-1) := by
      intro i hi
      obtain ⟨k,_,h⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp h).1
    exact (card_le_card sub).trans (card_range _).le
  have localBound (k) (hk : k ∈ O) :
      k-1 ≤ (C k).edgeFinset.card + (I k).card*(d+2) := by
    apply cutCount (T k) (tree k hk) (C k) (g k) A h (I k)
      (fun i hi => hd i (mem_range.mp (mem_filter.mp hi).1))
    intro e he
    exact (cover k hk e he).imp_right fun ⟨i,hi,r,t⟩ =>
      ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,r⟩,t⟩
  have a := sum_le_sum localBound
  rw [sum_add_distrib,← sum_mul] at a
  rw [card_biUnion sep]
  nlinarith only [a,lower O pos,Nat.mul_le_mul_right (d+2) count]

theorem load (o : ℕ → ℕ) (two : ∀ k, ((range (n-1)).filter fun i => o i = k).card ≤ 2)
    (last : ℕ) : n ≤ 2*(((range (n-1)).image o).erase last).card+3 := by
  let S := (range (n-1)).image o
  have z := sum_fiberwise_of_maps_to (s := range (n-1)) (t := S) (g := o)
    (fun _ h => mem_image_of_mem o h) (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at z
  have le := sum_le_sum (s := S) (fun k _ => two k)
  rw [z,sum_const,smul_eq_mul] at le
  change n ≤ 2*(S.erase last).card+3
  rw [card_erase_eq_ite];split <;> omega
end
end StarLimit

namespace StarLimit
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ}
theorem blocked (O : Finset ℕ) (pos : ∀ k ∈ O, 2 ≤ k)
    (T : ∀ k, SimpleGraph (Fin k)) (tree : ∀ k ∈ O, (T k).IsTree)
    (C : ℕ → SimpleGraph (Fin n)) (g : ∀ k, Fin k ↪ Label n)
    (A : ℕ → Fin n) (h : ℕ → ℕ) (o : ℕ → ℕ) (hd : ∀ i < n-1, h i ≤ d)
    (sep : (↑O : Set ℕ).PairwiseDisjoint fun k => (C k).edgeFinset)
    (cover : ∀ k ∈ O, ∀ e ∈ ((T k).map (g k)).edgeSet,
      (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
      ∃ i < n-1, o i = k ∧ Virtual A h i e) :
    100*(d+3) ≤ n → (∀ k, ((range (n-1)).filter fun i => o i = k).card ≤ 2) →
    ∀ last, O = ((range (n-1)).image o).erase last →
    ∀ F : SimpleGraph (Fin n),
    Disjoint (O.biUnion fun k => (C k).edgeFinset) F.edgeFinset →
    ∃ x, 20*F.degree x < 17*n := by
  intro big two last eq F avoid
  by_contra! high
  have m := load o two last
  rw [← eq] at m
  apply obstruction big m (volume O pos T tree C g A h o hd sep cover)
  apply stock F _ _ avoid high
  intro e he
  obtain ⟨k,_,ek⟩ := mem_biUnion.mp he
  exact mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono le_top (mem_edgeFinset.mp ek))
end
end StarLimit

namespace StarPins
open StarWalk StarEdge Finset StarBud StarFive
open scoped Classical
noncomputable section
variable {k r : ℕ} {H : Type} [Fintype H] {G : SimpleGraph (Fin k)} {J : H → Finset H}
 {B : Finset (Fin k)} {W : Finset H} {a w : Fin k}

def matchOn (S : Finset (Fin k)) (f g : Fin k → H) := ∀ x ∈ S, g x = f x
def Spread (p : Law (Fin k → H)) (B : Finset (Fin k)) (a w : Fin k) (r : ℕ) :=
  ∀ S ⊆ B, a ∉ S → w ∉ S → ∀ f, mass p.p (matchOn S f) ≤ (1/(r:ℝ))^S.card

theorem grow {p : Law (Fin k → H)} (sp : Spread p B a w r) {v : Fin k}
    (rp : 0 < r)
    (U : (Fin k → H) → Finset H) (room : ∀ g, 0 < p.p g → r ≤ (U g).card)
    (d : H) :
    ∃ q : Law (Fin k → H), Spread q (insert v B) a w r ∧
      ∀ y, 0 < q.p y → ∃ g z, 0 < p.p g ∧ z ∈ U g ∧ Function.update g v z = y := by
  let K := fun g => if h : 0 < p.p g then uniform (U g) (card_pos.mp (rp.trans_le (room g h))) else pureLaw d
  let F := fun (g : Fin k → H) (z : H) => Function.update g v z
  let q := advance p K F
  refine ⟨q,?_,?_⟩
  · intro S sub ha hw f
    have subs : S.erase v ⊆ B := by
      intro x hx
      exact (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    let t : ℝ := if v ∈ S then 1/(r:ℝ) else 1
    have tp : 0 ≤ t := by unfold t;split <;> positivity
    have splitCard : (1/(r:ℝ))^S.card = (1/(r:ℝ))^(S.erase v).card*t := by
      by_cases e : v ∈ S
      · simp only [t,if_pos e,← card_erase_add_one e,pow_succ]
      simp [t,e]
    rw [splitCard]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sp _ subs
      (fun h => ha (mem_of_mem_erase h)) (fun h => hw (mem_of_mem_erase h)) f) tp)
    unfold q
    rw [mass_mean,transition]
    unfold mean
    rw [mass,sum_mul]
    refine sum_le_sum fun g _ => ?_
    rcases (p.pos g).eq_or_lt with e|e
    · simp [← e]
    by_cases ok : matchOn (S.erase v) f g
    · rw [if_pos ok]
      apply mul_le_mul_of_nonneg_left _ e.le
      by_cases h : v ∈ S
      · have z : (K g).p (f v) ≤ t := by
          simp only [K,dif_pos e,uniform,t,if_pos h]
          split
          · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast room g e)
          positivity
        refine le_trans ?_ z
        have id : (K g).p (f v) = ∑ x, if x = f v then (K g).p x else 0 := by simp
        rw [id]
        apply sum_le_sum
        intro x _
        dsimp only
        split
        · rename_i l
          have id : x = f v := by simpa [F] using l v h
          subst x;simp
        split <;> simp [(K g).pos]
      simp only [t,if_neg h]
      conv_rhs => rw [← (K g).total]
      refine sum_le_sum fun x _ => ?_
      split <;> simp [(K g).pos]
    have no (x : H) : ¬matchOn S f (F g x) := by
      intro h
      apply ok
      intro i hi
      simpa [F,(mem_erase.mp hi).1] using h i (mem_erase.mp hi).2
    simp [ok,no]
  intro y hy
  obtain ⟨g,z,u,l,e⟩ := StarFlow.stepWitness p K F y hy
  refine ⟨g,z,u,?_,e⟩
  by_contra h
  simp [K,u,uniform,h] at l
end
end StarPins

namespace StarPins
open StarWalk StarEdge Finset StarBud StarFive
open scoped Classical
noncomputable section
variable {k r : ℕ} {H : Type} [Fintype H] {G : SimpleGraph (Fin k)} {J : H → Finset H}
 {B : Finset (Fin k)} {W : Finset H} {a w : Fin k}

omit [Fintype H] in
theorem insertAt (sym : ∀ x y, y ∈ J x ↔ x ∈ J y) {g : Fin k → H} (u : Placed G B J W g)
    (v : Fin k) (out : v ∉ B) (A : Finset H) (sub : A ⊆ W) (z : H) (hz : z ∈ A) (free : z ∉ B.image g)
    (ok : ∀ w ∈ B, G.Adj w v → A ⊆ J (g w)) :
    Placed G (insert v B) J W (Function.update g v z) ∧ ∀ y ∈ B, Function.update g v z y = g y := by
  let l := Function.update g v z
  have old (y) (h : y ∈ B) : l y = g y := Function.update_of_ne
    (show y ≠ v from fun e => out (e ▸ h)) _ _
  have atv : l v = z := Function.update_self _ _ _
  have fresh (y) (h : y ∈ B) : l y ≠ l v := by
    rw [old _ h,atv]
    exact fun e => free (mem_image.mpr ⟨y,h,e⟩)
  change Placed G (insert v B) J W l ∧ ∀ y ∈ B, l y = g y
  refine ⟨⟨?_,?_,?_⟩,old⟩
  · intro x his y hjs e
    rcases mem_insert.mp his with rfl|hx <;> rcases mem_insert.mp hjs with rfl|hy
    · rfl
    · exact (fresh y hy e.symm).elim
    · exact (fresh x hx e).elim
    exact u.inj hx hy (by rwa [old _ hx,old _ hy] at e)
  · intro y hjs
    rcases mem_insert.mp hjs with rfl|hy
    · rw [atv];exact sub hz
    rw [old _ hy];exact u.inside _ hy
  intro x his y hjs e
  rcases mem_insert.mp his with rfl|hx <;> rcases mem_insert.mp hjs with rfl|hy
  · exact (e.ne rfl).elim
  · rw [sym,old _ hy,atv];exact ok _ hy e.symm hz
  · rw [old _ hx,atv];exact ok _ hx e hz
  rw [old _ hx,old _ hy];exact u.edges _ hx _ hy e

theorem weighted (t : G.IsTree) (lk : Linked G B) {a w : Fin k}
    (ha : a ∈ B) (hw : w ∈ B) (ne : a ≠ w) (na : ¬G.Adj a w)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    {X Y : H} (hx : X ∈ W) (hy : Y ∈ W) (diff : X ≠ Y)
    (R : Finset H) (rx : X ∉ R) (ry : Y ∉ R) (rp : 0 < r)
    (rich : ∀ x ∈ W, B.card + r ≤ ((W ∩ J x) \ R).card)
    (co : ∀ x ∈ W, r ≤ (W ∩ J x ∩ J Y ∩ R).card) :
    ∃ P : Law (Fin k → H), Spread P B a w r ∧
      ∀ g, 0 < P.p g → Placed G B J W g ∧ g a = X ∧ g w = Y := by
  obtain ⟨f,p,q,u,full,root,z,hq,hp,lt,edge⟩ := order t lk ha hw ne na
  let S := fun i => insert w ((range i).image f)
  have first (i : ℕ) (hi : 0 < i) : a ∈ S i :=
    mem_insert_of_mem (mem_image.mpr ⟨0,mem_range.mpr hi,root⟩)
  have claim (i : ℕ) (hi : i ≤ B.card) (pos : 0 < i) :
      ∃ P : Law (Fin k → H), Spread P (S i) a w r ∧
        ∀ g, 0 < P.p g → Placed G (S i) J W g ∧ g a = X ∧ g w = Y ∧
          (i ≤ p q → ∀ x ∈ S i, g x ∉ R) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases zero : i = 0
      · subst i
        have s : S 1 = insert w {a} := by simp [S,range_one,root]
        rw [s]
        let g := fun y => if y = w then Y else X
        refine ⟨pureLaw g,?_,?_⟩
        · intro D sub da dw j
          have eq : D = ∅ := eq_empty_iff_forall_notMem.mpr (by
            intro x h
            have l := sub h
            simp only [mem_insert,mem_singleton] at l
            exact l.elim (fun e => dw (e ▸ h)) (fun e => da (e ▸ h)))
          simpa only [eq,card_empty,pow_zero,mass,matchOn,notMem_empty,IsEmpty.forall_iff,implies_true,if_true] using (pureLaw g).total.le
        intro y h
        have z' : g = y := by by_contra n;simp [pureLaw,n] at h
        subst y
        refine ⟨⟨?_,?_,?_⟩,by simp [g,ne],by simp [g],fun _ _ _ => by unfold g;split <;> assumption⟩
        · intro y ys v vs h
          simp only [mem_coe,mem_insert,mem_singleton] at ys vs
          rcases ys with rfl|rfl <;> rcases vs with rfl|rfl <;>
            simp_all only [g,if_true,if_neg ne,diff.symm]
        · intro y _;unfold g;split <;> assumption
        intro y ys v vs e
        simp only [mem_insert,mem_singleton] at ys vs
        rcases ys with rfl|rfl <;> rcases vs with rfl|rfl
        · exact (e.ne rfl).elim
        · exact (na e.symm).elim
        · exact (na e).elim
        exact (e.ne rfl).elim
      obtain ⟨P,sp,ok⟩ := ih (by omega) (by omega)
      have s : S (i+1) = insert (f i) (S i) := by simp [S,range_add_one,insert_comm]
      rw [s]
      by_cases out : f i ∈ S i
      · rw [insert_eq_of_mem out]
        refine ⟨P,sp,?_⟩
        intro g h
        obtain ⟨b,ga,gw,no⟩ := ok g h
        exact ⟨b,ga,gw,fun l => no (by omega)⟩
      have sub : S i ⊆ B := insert_subset hw
        ((image_mono f (range_mono (show i ≤ B.card by omega))).trans u.sub)
      have small : (S i).card < B.card :=
        card_lt_card ⟨sub,fun h => out (h (u.sub (mem_image_of_mem _ (mem_range.mpr hi))))⟩
      obtain ⟨pi,e⟩ := u.parent i hi (by omega)
      have par : f (p i) ∈ S i := mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr pi))
      let A := fun g : Fin k → H => W ∩ J (g (f (p i)))
      let L := fun g => if i = p q then A g ∩ J Y ∩ R else A g \ R
      let U := fun g => L g \ (S i).image g
      have room (g) (h : 0 < P.p g) : r ≤ (U g).card := by
        obtain ⟨b,_,_,no⟩ := ok g h
        by_cases key : i = p q
        · have safe : L g ⊆ U g := by
            intro x hx'
            refine mem_sdiff.mpr ⟨hx',?_⟩
            rintro hit
            obtain ⟨y,hy',rfl⟩ := mem_image.mp hit
            rw [show L g = A g ∩ J Y ∩ R from if_pos key] at hx'
            exact no key.le y hy' (mem_inter.mp hx').2
          exact le_trans (by simpa only [L,if_pos key,A] using co _ (b.inside _ par)) (card_le_card safe)
        have big : B.card + r ≤ (L g).card := by
          simpa only [L,if_neg key,A] using rich _ (b.inside _ par)
        have le : (L g).card ≤ (U g).card + ((S i).image g).card := card_le_card_sdiff_add_card
        have im : ((S i).image g).card ≤ (S i).card := card_image_le
        omega
      obtain ⟨Q,spread,hs⟩ := grow sp rp U room X
      refine ⟨Q,spread,?_⟩
      intro y hy'
      obtain ⟨g,v,hg,hv,rfl⟩ := hs y hy'
      obtain ⟨b,ga,gw,no⟩ := ok g hg
      have left : L g ⊆ A g := by
        unfold L
        split
        · exact inter_subset_left.trans inter_subset_left
        exact sdiff_subset
      have old (y) (h : y ∈ S i) (e' : G.Adj y (f i)) : L g ⊆ J (g y) := by
        rcases mem_insert.mp h with h|h
        · subst y
          rcases lt_trichotomy i q with l|l|l
          · have key := (edge i l).mp e'.symm
            rw [gw,show L g = A g ∩ J Y ∩ R from if_pos key]
            exact inter_subset_left.trans inter_subset_right
          · subst i;exact (e'.ne z.symm).elim
          rw [← z] at e' ⊢
          rw [(e q l).mp e']
          exact left.trans inter_subset_right
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        rw [(e j (mem_range.mp hj)).mp e']
        exact left.trans inter_subset_right
      obtain ⟨l,fix⟩ := insertAt sym b (f i) out (L g) (left.trans inter_subset_left)
        v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2 old
      refine ⟨l,(fix _ (first i (by omega))).trans ga,(fix _ (mem_insert_self _ _)).trans gw,?_⟩
      intro idx x hx'
      rcases mem_insert.mp hx' with rfl|h
      · rw [Function.update_self]
        have t' := (mem_sdiff.mp hv).1
        rw [show L g = A g \ R from if_neg (by omega)] at t'
        exact (mem_sdiff.mp t').2
      rw [fix _ h]
      exact no (by omega) _ h
  have eq : S B.card = B := by simp [S,full,hw]
  obtain ⟨P,sp,ok⟩ := claim B.card le_rfl (by omega)
  rw [eq] at sp ok
  exact ⟨P,sp,fun g h => ⟨(ok g h).1,(ok g h).2.1,(ok g h).2.2.1⟩⟩
end
end StarPins

namespace StarPins
open Finset StarBud StarFive StarWalk StarSum StarState StarClock StarLocal StarFair StarHost
open scoped Classical
noncomputable section
variable {n k d m r K L : ℕ} {g δ : ℝ} {G : SimpleGraph (Fin k)}

theorem hits (p T : Finset (Fin n)) (X Y : Fin n)
    (sz : p.card + m = n) (left : m < n) (pos : 0 < g)
    (low : δ ≤ frac univ T) (gap : (r:ℝ)+2+5*g*n ≤ δ*m)
    (hi : |frac p T - frac univ T| < 5*g) :
    r ≤ (T ∩ ((univ \ p) \ {X,Y})).card := by
  let U := (univ \ p) \ {X,Y}
  have sub : T ⊆ (p ∩ T) ∪ (T ∩ U) ∪ {X,Y} := by
    intro x hx
    simp only [U,mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
    tauto
  have cnt : T.card ≤ (p ∩ T).card + (T ∩ U).card + 2 := by
    have t := card_le_card sub
    have l := card_union_le (p ∩ T) (T ∩ U)
    have u := card_union_le (p ∩ T ∪ T ∩ U) ({X,Y} : Finset (Fin n))
    have h := card_insert_le X ({Y} : Finset (Fin n))
    rw [card_singleton] at h
    omega
  have high := (abs_lt.mp hi).2
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pp : 0 < (p.card:ℝ) := by exact_mod_cast (show 0 < p.card by omega)
  have id : frac univ T * n = T.card := by
    simp only [frac,univ_inter,card_univ,Fintype.card_fin]
    exact div_mul_cancel₀ _ np.ne'
  have id' : frac p T * p.card = (p ∩ T).card := by unfold frac;rw [div_mul_cancel₀ _ pp.ne'];congr 1;congr 1;ext;simp
  have eq : (p.card:ℝ) + m = n := by exact_mod_cast sz
  have a := mul_lt_mul_of_pos_right high pp
  have b := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α := ℝ) m)
  have c : (T.card:ℝ) ≤ (p ∩ T).card + ((T ∩ U).card:ℝ) + 2 := by exact_mod_cast cnt
  have f := congrArg (fun t : ℝ => frac univ T * t) eq
  have e := congrArg (fun t : ℝ => 5*g*t) eq
  have res : (r:ℝ) ≤ (T ∩ U).card := by
    linarith [show 0 ≤ 5*g*(m:ℝ) by positivity]
  exact_mod_cast res

theorem reserve (t : G.IsTree) (deg : G.maxDegree ≤ d)
    (mp : 0 < m) (mk : m ≤ k) (small : 2*m ≤ n)
    (pos : 0 < g) (tiny : g ≤ 1/500)
    (num : Numeric d K L (4/5) (1/2) (1/2) g 3 n)
    (gap : (r:ℝ)+2+5*g*n ≤ δ*m)
    (T : Fin n → Finset (Fin n)) (low : ∀ x, δ ≤ frac univ (T x))
    (X Y : Fin n) :
    ∃ R : Finset (Fin n), X ∉ R ∧ Y ∉ R ∧ R.card ≤ m ∧ ∀ x, r ≤ (T x ∩ R).card := by
  obtain ⟨f,q,h⟩ := listCore t (wholeLink t)
    (card_pos.mp (by simp;omega)) mp (by simpa using mk)
  let B := (range m).image f
  have eq : B.card = m := (card_image_of_injOn h.inj).trans (card_range m)
  have a : Regime (4/5) (1/2) (1/2) g 0 1 :=
    ⟨by norm_num,by norm_num,by norm_num,by norm_num,pos,by linarith,by linarith⟩
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have full : frac (univ : Finset (Fin n)) univ = 1 := by simp [frac,np.ne']
  have num' : Numeric d K L (4/5) (1/2) (1/2) g 3 (size (Fin n)) := by
    simpa only [size,Fintype.card_fin] using num
  obtain ⟨s,_,_,sz,_,test⟩ := StarSum.embed G B t h.conn (card_pos.mp (eq ▸ mp)) deg
    (fun _ => univ) univ T a num' (by simp) (by simp [full])
    (by intro x y;simpa using (show 3/2*(1/2:ℝ)+5*g ≤ frac (univ : Finset (Fin n)) univ by rw [full];linarith))
    (by simp [size];positivity)
    (by simp only [size,card_univ,Fintype.card_fin,eq];linarith [show 2*(m:ℝ) ≤ n by exact_mod_cast small])
    (by simp; nlinarith)
  rw [eq,card_univ,Fintype.card_fin] at sz
  refine ⟨(univ \ pool s) \ {X,Y},by simp,by simp,?_,?_⟩
  · refine (card_le_card sdiff_subset).trans ?_
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega
  intro x
  exact hits (pool s) (T x) X Y sz (by omega) pos (low x) gap (test (.inr x))
end
end StarPins

namespace StarPins
open Finset StarBud StarFive StarWalk StarSum StarState StarClock StarLocal StarFair StarHost
open scoped Classical
noncomputable section
variable {n k d m r K L : ℕ} {g δ : ℝ} {G : SimpleGraph (Fin k)}

open SimpleGraph
variable {I : Finset ℕ}
theorem ownerLaw (t : G.IsTree) (deg : G.maxDegree ≤ d) (large : (d+1)^7 < k)
    (one : I.Nonempty) (few : I.card ≤ 2) {A : ℕ → Fin n} {W : Finset (Fin n)}
    (inside : ∀ i ∈ I, A i ∈ W) (diff : Set.InjOn A ↑I)
    (F : SimpleGraph (Fin n))
    (mp : 0 < m) (mk : m ≤ k) (small : 2*m ≤ n)
    (pos : 0 < g) (tiny : g ≤ 1/500)
    (num : Numeric d K L (4/5) (1/2) (1/2) g 3 n)
    (gap : (r:ℝ)+2+5*g*n ≤ δ*m) (rp : 0 < r)
    (high : ∀ x ∈ W, k + r + m ≤ (W ∩ F.neighborFinset x).card)
    (co : ∀ x y, δ ≤ frac univ (W ∩ F.neighborFinset x ∩ F.neighborFinset y)) :
    ∃ B c a v w X Y, ∃ (P : Law (Fin k → Fin n)) (h : ℕ → ℕ),
      Carve G B I c a ∧ v ∈ B ∧ w ∈ B ∧ v ≠ w ∧ ¬ G.Adj v w ∧
      Spread P B v w r ∧ (∀ i ∈ I, h i ≤ d) ∧
      ∀ f, 0 < P.p f → f v = X ∧ f w = Y ∧ (∀ i ∈ I, f (a i) = A i) ∧
        Placed G B (fun x => F.neighborFinset x) W f ∧ physical G B f ≤ F ∧
        ∃ g : Fin k ↪ Label n, Matches f g G B I c a ∧
          (∀ v i j, g v = .inr (i,j) → i ∈ I ∧ j < h i + 2) ∧
          (∀ v x, g v = .inl x → x ∈ W) ∧
          ∀ e, e ∈ (G.map g).edgeSet ↔
          (∃ z ∈ (physical G B f).edgeSet, e = Sym2.map Sum.inl z) ∨ ∃ i ∈ I, Virtual A h i e := by
  obtain ⟨i,hi⟩ := one
  have l := (high _ (inside i hi)).trans (card_le_card inter_subset_left)
  have base : 0 < (d+1)^7 := by positivity
  obtain ⟨B,c,a,v,w,X,Y,b,lk,hv,hw,ne,no,hx,hy,xy,eq⟩ :=
    pick (I := I) (A := A) (W := W) t deg large ⟨i,hi⟩ few inside diff (by omega)
  have sub : B.card ≤ k := by simpa using card_le_univ B
  obtain ⟨R,rx,ry,cap,hits'⟩ := reserve t deg mp mk small pos tiny num gap _ (fun x => co x Y) X Y
  obtain ⟨P,sp,ok⟩ := weighted (W := W) (X := X) (Y := Y) (J := fun x => F.neighborFinset x)
    t lk hv hw ne no
    (by intro x y;rw [mem_neighborFinset,mem_neighborFinset];exact F.adj_comm x y) hx hy xy
    R rx ry rp (by
      intro x h
      have add : (W ∩ F.neighborFinset x).card ≤ ((W ∩ F.neighborFinset x) \ R).card + R.card := card_le_card_sdiff_add_card
      have z := high x h
      convert Nat.le_of_add_le_add_right (le_trans
        (show B.card + r + R.card ≤ (W ∩ F.neighborFinset x).card by omega)
        add) using 1; congr!) (fun x _ => by convert hits' x using 1; congr!)
  let h := fun i => (leaves G (c i) (a i)).card-1
  have cnt (i) (hi : i ∈ I) : (leaves G (c i) (a i)).card = h i+1 ∧ h i ≤ d := by
    obtain ⟨p,hp,l,_,_⟩ := (b.bud i hi).size deg
    unfold h;omega
  refine ⟨B,c,a,v,w,X,Y,P,h,b,hv,hw,ne,no,sp,fun i hi => (cnt i hi).2,?_⟩
  intro f hf
  obtain ⟨r,s,z⟩ := ok f hf
  obtain ⟨g,m⟩ := b.label f r.inj
  refine ⟨s,z,eq f s z,r,?_,g,m,?_,?_,
    exactEdges b m (eq f s z) (fun i hi => (cnt i hi).1)⟩
  · rintro x y ⟨_,p,hp,q,hq,e,rfl,rfl⟩
    exact (F.mem_neighborFinset _ _).mp (r.edges _ hp _ hq e)
  · intro v j l e
    by_cases hv : v ∈ B
    · rw [m.1 _ hv] at e;contradiction
    rw [b.core] at hv;push Not at hv
    obtain ⟨u,hu,t⟩ := hv
    rw [m.2 u hu v t] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
    refine ⟨hu,?_⟩
    rcases mem_insert.mp t with e|e
    · rw [e,center];omega
    obtain ⟨j,l,y⟩ := number G c a u v e
    rw [(cnt u hu).1] at l;omega
  intro v x e
  by_cases hv : v ∈ B
  · rw [m.1 _ hv] at e;rw [← Sum.inl.inj e];exact r.inside _ hv
  rw [b.core] at hv;push Not at hv
  obtain ⟨u,hu,t⟩ := hv
  rw [m.2 u hu v t] at e;contradiction
end
end StarPins

namespace StarPins
open Finset StarBud StarEdge StarWalk SimpleGraph
open scoped Classical
noncomputable section
variable {n k d r : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
  {a w : Fin k} {X Y : Fin n} {P : Law (Fin k → Fin n)}

theorem point (sp : Spread P B a w r) (i) (hi : i ∈ B) (o : i ∉ ({a,w} : Finset (Fin k))) (x) :
    mass P.p (fun f => f i = x) ≤ 1/(r:ℝ) := by
  simp only [mem_insert,mem_singleton,not_or] at o
  rw [show (fun f : Fin k → Fin n => f i = x) = matchOn {i} (fun _ => x) by ext; simp [matchOn]]
  simpa only [card_singleton,pow_one] using sp {i} (by simpa) (by simp [Ne.symm o.1]) (by simp [Ne.symm o.2]) (fun _ => x)

theorem pair (sp : Spread P B a w r) {i j} (hi : i ∈ B) (hj : j ∈ B)
    (oi : i ∉ ({a,w} : Finset (Fin k))) (oj : j ∉ ({a,w} : Finset (Fin k))) (ne : i ≠ j) (x y) :
    mass P.p (fun f => f i = x ∧ f j = y) ≤ (1/(r:ℝ))^2 := by
  simp only [mem_insert,mem_singleton,not_or] at oi oj
  have h := sp {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [Ne.symm oi.1,Ne.symm oj.1])
    (by simp [Ne.symm oi.2,Ne.symm oj.2]) (fun v => if v = j then y else x)
  rw [show (fun f : Fin k → Fin n => f i = x ∧ f j = y) = matchOn {i,j} (fun v => if v = j then y else x) by ext; simp [matchOn,ne]]
  simpa [ne] using h

def cost (r : ℕ) (X Y x : Fin n) : ℝ := if x = X ∨ x = Y then 1/(r:ℝ) else 0

theorem arc (sp : Spread P B a w r) (na : ¬G.Adj a w)
    (anchor : ∀ f, 0 < P.p f → f a = X ∧ f w = Y)
    (i j : Fin k) (e : G.Adj i j) (x y) :
    mass P.p (fun f => 0 < P.p f ∧ i ∈ B ∧ j ∈ B ∧ f i = x ∧ f j = y) ≤
      (1/(r:ℝ))^2 + (if i ∈ ({a,w} : Finset (Fin k)) then cost r X Y x else 0) +
      (if j ∈ ({a,w} : Finset (Fin k)) then cost r X Y y else 0) := by
  let S : Finset (Fin k) := {a,w}
  have pos (v) : 0 ≤ cost r X Y v := by unfold cost;split <;> positivity
  have bd (u v : Fin k) (hu : u ∈ S) (hv : v ∉ S) (h : v ∈ B) (x y) :
      mass P.p (fun f => 0 < P.p f ∧ f u = x ∧ f v = y) ≤ cost r X Y x := by
    unfold cost
    split
    · exact (mono P.pos (fun _ t => t.2.2)).trans (point sp _ h hv _)
    next z =>
      unfold mass
      refine sum_nonpos fun f _ => ?_
      split
      next t =>
        obtain ⟨p,l,m⟩ := t
        obtain ⟨r,s⟩ := anchor f p
        simp only [S,mem_insert,mem_singleton] at hu
        rcases hu with rfl|rfl
        · exact (z (.inl (l.symm.trans r))).elim
        exact (z (.inr (l.symm.trans s))).elim
      exact le_rfl
  have zero : 0 ≤ (1/(r:ℝ))^2 + (if i ∈ S then cost r X Y x else 0) +
      (if j ∈ S then cost r X Y y else 0) :=
    add_nonneg (add_nonneg (sq_nonneg _) (by split <;> simp [pos])) (by split <;> simp [pos])
  by_cases hi : i ∈ B
  case neg => simpa [S,mass,hi] using zero
  by_cases hj : j ∈ B
  case neg => simpa [S,mass,hj] using zero
  by_cases oi : i ∈ S
  · have oj : j ∉ S := by
      intro h
      simp only [S,mem_insert,mem_singleton] at oi h
      rcases oi with rfl|rfl <;> rcases h with rfl|rfl
      · exact e.ne rfl
      · exact na e
      · exact na e.symm
      exact e.ne rfl
    rw [if_pos oi,if_neg oj,add_zero]
    exact le_trans (mono P.pos (fun _ t => ⟨t.1,t.2.2.2⟩)) ((bd i j oi oj hj x y).trans
      (le_add_of_nonneg_left (sq_nonneg _)))
  rw [if_neg oi,add_zero]
  by_cases oj : j ∈ S
  · rw [if_pos oj]
    exact le_trans (mono P.pos (fun _ t => ⟨t.1,t.2.2.2.2,t.2.2.2.1⟩)) ((bd j i oj oi hi y x).trans
      (le_add_of_nonneg_left (sq_nonneg _)))
  rw [if_neg oj,add_zero]
  exact le_trans (mono P.pos (fun _ t => t.2.2.2)) (pair sp hi hj oi oj e.ne x y)
end
end StarPins

namespace StarPins
open Finset StarBud StarEdge StarWalk SimpleGraph
open scoped Classical
noncomputable section
variable {n k d r : ℕ} {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}
  {a w : Fin k} {X Y : Fin n} {P : Law (Fin k → Fin n)}

def arcs (G : SimpleGraph (Fin k)) :=
  (univ : Finset (Fin k × Fin k)).filter fun z => G.Adj z.1 z.2

theorem rowSum (G : SimpleGraph (Fin k)) (v : Fin k → ℝ) :
    ∑ z ∈ arcs G, v z.1 = ∑ i, (G.degree i : ℝ)*v i := by
  unfold arcs
  rw [sum_filter,← univ_product_univ,sum_product]
  apply sum_congr rfl
  intro i _
  simp only
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have eq : univ.filter (fun j => G.Adj i j) = G.neighborFinset i := by ext;simp
  rw [eq,card_neighborFinset_eq_degree]

theorem anchored (deg : G.maxDegree ≤ d) (a w : Fin k) (c : ℝ) (cp : 0 ≤ c) :
    (∑ z ∈ arcs G, if z.1 ∈ ({a,w} : Finset (Fin k)) then c else 0) ≤ 2*d*c := by
  rw [rowSum G (fun i => if i ∈ ({a,w} : Finset (Fin k)) then c else 0)]
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have b : ({a,w} : Finset (Fin k)).card ≤ 2 := by simpa using card_insert_le a ({w} : Finset (Fin k))
  calc
    _ ≤ ∑ _i ∈ ({a,w} : Finset (Fin k)), (d:ℝ)*c :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast (G.degree_le_maxDegree i).trans deg) cp
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)

theorem edgePrice (sp : Spread P B a w r) (tree : G.IsTree) (deg : G.maxDegree ≤ d)
    (na : ¬G.Adj a w) (anchor : ∀ f, 0 < P.p f → f a = X ∧ f w = Y) (x y) :
    mass P.p (fun f => (physical G B f).Adj x y) ≤
      2*((k-1:ℕ):ℝ)*(1/(r:ℝ))^2 + 2*d*cost r X Y x + 2*d*cost r X Y y := by
  let U := fun (z : Fin k × Fin k) (f : Fin k → Fin n) =>
    0 < P.p f ∧ z.1 ∈ B ∧ z.2 ∈ B ∧ f z.1 = x ∧ f z.2 = y
  have l : mass P.p (fun f => (physical G B f).Adj x y) ≤
      mass P.p (fun f => 0 < P.p f ∧ (physical G B f).Adj x y) := by
    unfold mass
    apply sum_le_sum
    intro f _
    rcases (P.pos f).eq_or_lt with h|h
    · simp [← h]
    simp [h]
  refine le_trans (l.trans (cover P.pos (arcs G) _ U ?_)) ?_
  · rintro f ⟨p,_,i,hi,j,hj,e,u,v⟩
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,e⟩,p,hi,hj,u,v⟩
  refine le_trans (sum_le_sum (fun z hz => arc sp na anchor z.1 z.2 (mem_filter.mp hz).2 x y)) ?_
  rw [sum_add_distrib,sum_add_distrib]
  have rev (v : Fin k → ℝ) : ∑ z ∈ arcs G, v z.2 = ∑ z ∈ arcs G, v z.1 := by
    apply sum_equiv (Equiv.prodComm _ _)
    · intro z;simp [arcs,G.adj_comm z.1 z.2]
    intro z _;rfl
  rw [rev (fun i => if i ∈ ({a,w} : Finset (Fin k)) then cost r X Y y else 0)]
  have p (u) : 0 ≤ cost r X Y u := by unfold cost;split <;> positivity
  refine add_le_add (add_le_add ?_ (anchored deg a w _ (p x))) (anchored deg a w _ (p y))
  have count := rowSum G (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges] at count
  have t := tree.card_edgeFinset
  rw [Fintype.card_fin] at t
  rw [sum_const,nsmul_eq_mul,count,show G.edgeFinset.card = k-1 by omega]
  push_cast
  exact le_rfl
end
end StarPins

namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {k n d L : ℕ}
def Literal : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1/1000 →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  S ⊆ Finset.Icc 2 n → 7*n/8 ≤ S.card →
  (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
  let p := ((n.choose 2 - ∑ k ∈ S, (k-1) : ℕ) : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(G.degree v : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n) →
  ∃ (u : ℕ → Fin n) (C : S → SimpleGraph (Fin n)) (D : SimpleGraph (Fin n)) (L : ℕ)
    (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ),
  let K := ⨆ k : S, C k
  (∀ v, ∃ i < n, u i = v) ∧ (∀ i < n, ∀ j < n, u i = u j → i = j) ∧
  (∀ i < n-1, u i ∈ A i ∧ u (i+1) ∈ A i) ∧
  K ≤ G ∧ D ≤ G ∧ Disjoint K.edgeSet D.edgeSet ∧
  (∀ v, ((G \ K).degree v : ℝ) ≤ 8*η*n) ∧
  (100*(d+3) ≤ L ∧ 1000*(d+3)*n ≤ L^2 ∧
  (∀ v, 40*((Finset.range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
  ∀ i < n-1, (A i).card = 3 ∧ h i ≤ d ∧ Disjoint (A i) (W i) ∧
    L ≤ ((W i).filter fun w => ∀ v ∈ A i, D.Adj w v).card ∧
    ∀ v ∈ W i, L ≤ ((W i).filter (D.Adj v)).card) ∧
  let V := Fin n ⊕ ℕ × ℕ
  let B := fun i => insert (u i) (insert (u (i+1)) (W i))
  ∃ (o : ℕ → S) (g : (k : S) → Fin k → V),
  (∀ k, Function.Injective (g k)) ∧
  (∀ k v i j, g k v = .inr (i,j) → i < n-1 ∧ j < h i + 2 ∧ o i = k) ∧
  (∀ i < n-1, ∀ v w, g (o i) v = .inl w → w ∉ B i) ∧
  (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (B i) (B j)) ∧
  (∀ k l : S, (k : ℕ) < (l : ℕ) →
   Disjoint (C k).edgeSet (C l).edgeSet) ∧
  ∀ (k : S) e, e ∈ ((T k).map (g k)).edgeSet ↔
   (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
   ∃ i < n-1, o i = k ∧ ((∃ j < h i+1, e = s(.inr (i,0), .inr (i,j+1))) ∨
    ∃ v ∈ A i, v ≠ u i ∧ v ≠ u (i+1) ∧ e = s(.inr (i,0), .inl v))


def Result (d : ℕ) (η : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset ℕ)
    (T : ∀ k, SimpleGraph (Fin k)) : Prop :=
  ∃ (u : ℕ → Fin n) (C : S → SimpleGraph (Fin n)) (D : SimpleGraph (Fin n)) (L : ℕ)
    (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ),
  let K := ⨆ k : S, C k
  (∀ v, ∃ i < n, u i = v) ∧ (∀ i < n, ∀ j < n, u i = u j → i = j) ∧
  (∀ i < n-1, u i ∈ A i ∧ u (i+1) ∈ A i) ∧
  K ≤ G ∧ D ≤ G ∧ Disjoint K.edgeSet D.edgeSet ∧
  (∀ v, ((G \ K).degree v : ℝ) ≤ 8*η*n) ∧
  (100*(d+3) ≤ L ∧ 1000*(d+3)*n ≤ L^2 ∧
  (∀ v, 40*((Finset.range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
  ∀ i < n-1, (A i).card = 3 ∧ h i ≤ d ∧ Disjoint (A i) (W i) ∧
    L ≤ ((W i).filter fun w => ∀ v ∈ A i, D.Adj w v).card ∧
    ∀ v ∈ W i, L ≤ ((W i).filter (D.Adj v)).card) ∧
  let V := Fin n ⊕ ℕ × ℕ
  let B := fun i => insert (u i) (insert (u (i+1)) (W i))
  ∃ (o : ℕ → S) (g : (k : S) → Fin k → V),
  (∀ k, Function.Injective (g k)) ∧
  (∀ k v i j, g k v = .inr (i,j) → i < n-1 ∧ j < h i + 2 ∧ o i = k) ∧
  (∀ i < n-1, ∀ v w, g (o i) v = .inl w → w ∉ B i) ∧
  (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (B i) (B j)) ∧
  (∀ k l : S, (k : ℕ) < (l : ℕ) →
   Disjoint (C k).edgeSet (C l).edgeSet) ∧
  ∀ (k : S) e, e ∈ ((T k).map (g k)).edgeSet ↔
   (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
   ∃ i < n-1, o i = k ∧ ((∃ j < h i+1, e = s(.inr (i,0), .inr (i,j+1))) ∨
    ∃ v ∈ A i, v ≠ u i ∧ v ≠ u (i+1) ∧ e = s(.inr (i,0), .inl v))


theorem slots {G : SimpleGraph (Fin k)} {B : Finset (Fin k)} {I : Finset ℕ}
    {c a : ℕ → Fin k} {f : Fin k → Fin n} {g : Fin k ↪ Label n} {h : ℕ → ℕ}
    (b : Carve G B I c a) (m : Matches f g G B I c a)
    (cnt : ∀ i ∈ I, (leaves G (c i) (a i)).card = h i+1)
    (v i j) (e : g v = .inr (i,j)) : i ∈ I ∧ j < h i + 2 := by
  by_cases hv : v ∈ B
  · rw [m.1 _ hv] at e;contradiction
  rw [b.core] at hv;push Not at hv
  obtain ⟨u,hu,t⟩ := hv
  rw [m.2 u hu v t] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
  refine ⟨hu,?_⟩
  rcases mem_insert.mp t with e|e
  · rw [e,center];omega
  obtain ⟨j,l,y⟩ := number G c a u v e
  rw [cnt u hu] at l;omega

theorem charge {S : Finset ℕ} (G : SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (sub : ∀ i, C i ≤ G) (sep : ∀ i j : S, i.val < j.val → Disjoint (C i).edgeSet (C j).edgeSet)
    (x : Fin n) :
    (G \ ⨆ i, C i).degree x + ∑ i, (C i).degree x = G.degree x := by
  let A := fun i => (C i).neighborFinset x
  have dis (i j : S) (lt : i.val < j.val) : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr fun y u v => ?_
    have s₁ : s(x,y) ∈ (C i).edgeSet := (((C i).mem_neighborFinset _ _).mp u)
    have s₂ : s(x,y) ∈ (C j).edgeSet := (((C j).mem_neighborFinset _ _).mp v)
    exact Set.disjoint_left.mp (sep i j lt) s₁ s₂
  have pw : (↑(univ : Finset S) : Set S).PairwiseDisjoint A := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Subtype.ext e)) with l|l
    · exact dis i j l
    exact (dis j i l).symm
  have eq : (⨆ i, C i).neighborFinset x = univ.biUnion A := by
    ext y
    simp [A,iSup_adj]
  have lo : (⨆ i, C i).neighborFinset x ⊆ G.neighborFinset x := by
    intro y h
    rw [mem_neighborFinset,iSup_adj] at h
    obtain ⟨i,u⟩ := h
    exact (G.mem_neighborFinset _ _).mpr (sub i u)
  have b := card_sdiff_add_card_eq_card lo
  rw [← neighborFinset_sdiff,card_neighborFinset_eq_degree,eq,card_biUnion pw,
    card_neighborFinset_eq_degree] at b
  simpa only [A,card_neighborFinset_eq_degree] using b

end
end StarLink

namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}

structure Supply (d : ℕ) (G : SimpleGraph (Fin n)) (S : Finset ℕ) where
  u : ℕ → Fin n
  onto : ∀ v, ∃ i < n, u i = v
  inj : ∀ i < n, ∀ j < n, u i = u j → i = j
  a : ℕ → Fin n
  D : SimpleGraph (Fin n)
  sub : D ≤ G
  L : ℕ
  big : 100*(d+3) ≤ L
  quad : 1000*(d+3)*n ≤ L^2
  Z : ℕ → Finset (Fin n)
  o : ℕ → S
  load : ∀ v, 40*((range (n-1)).filter fun i => v ∈ ({u i,u (i+1),a i} : Finset _)).card ≤ L
  room : ∀ i < n-1, let A := ({u i,u (i+1),a i} : Finset _)
    A.card = 3 ∧ Disjoint A (Z i) ∧ L ≤ ((Z i).filter fun w => ∀ v ∈ A, D.Adj w v).card ∧
    ∀ v ∈ Z i, L ≤ ((Z i).filter (D.Adj v)).card
  sep : ∀ i j, i < j → j < n-1 → o i = o j →
    Disjoint (insert (u i) (insert (u (i+1)) (Z i))) (insert (u j) (insert (u (j+1)) (Z j)))

def Supply.I (R : Supply d G S) (j : S) := (range (n-1)).filter fun i => R.o i = j
def Supply.mask (R : Supply d G S) (i : ℕ) := insert (R.u i) (insert (R.u (i+1)) (R.Z i))

structure Cores (R : Supply d G S) (T : ∀ k, SimpleGraph (Fin k)) where
  B : ∀ j : S, Finset (Fin j)
  c : ∀ j : S, ℕ → Fin j
  a : ∀ j : S, ℕ → Fin j
  f : ∀ j : S, Fin j → Fin n
  carve : ∀ j : S, Carve (T j) (B j) (R.I j) (c j) (a j)
  inj : ∀ j, Set.InjOn (f j) ↑(B j)
  atA : ∀ j, ∀ i ∈ R.I j, f j (a j i) = R.a i
  avoid : ∀ j, ∀ i ∈ R.I j, ∀ x ∈ B j, f j x ∉ R.mask i

variable {R : Supply d G S}
def Cores.C (P : Cores R T) (j : S) := physical (T j) (P.B j) (P.f j)

def Paid (P : Cores R T) (η : ℝ) :=
  (∀ j, P.C j ≤ G \ R.D) ∧
  (∀ j l : S, j.val < l.val → Disjoint (P.C j).edgeSet (P.C l).edgeSet) ∧
  ∀ x, (G.degree x:ℝ) ≤ (∑ j, ((P.C j).degree x:ℝ)) + 8*η*n

theorem third {x y v : Fin n} (h : ({x,y,v} : Finset _).card = 3) :
    v ≠ x ∧ v ≠ y := by
  constructor
  · rintro rfl
    have b := card_insert_le y ({v} : Finset _)
    rw [insert_eq_of_mem (by simp : v ∈ ({y,v} : Finset _))] at h
    simp only [card_singleton] at b;omega
  rintro rfl
  have b := card_insert_le x ({v} : Finset _)
  rw [insert_eq_of_mem (mem_singleton_self v)] at h
  simp only [card_singleton] at b;omega

theorem assemble (P : Cores R T) (deg : ∀ k ∈ S, (T k).maxDegree ≤ d)
    (paid : Paid P η) : Result d η n G S T := by
  let h := fun i => (leaves (T (R.o i)) (P.c (R.o i) i) (P.a (R.o i) i)).card-1
  have cnt (j : S) (i) (hi : i ∈ R.I j) :
      (leaves (T j) (P.c j i) (P.a j i)).card = h i + 1 ∧ h i ≤ d := by
    obtain ⟨p,hp,u,_,_⟩ := ((P.carve j).bud i hi).size (deg j j.property)
    have e := (mem_filter.mp hi).2
    subst j
    unfold h;omega
  choose g m using fun j => (P.carve j).label (P.f j) (P.inj j)
  let A := fun i => ({R.u i,R.u (i+1),R.a i} : Finset _)
  obtain ⟨sub,dis,load⟩ := paid
  have incl (j) : P.C j ≤ G := fun _ _ e => (sub j e).1
  refine ⟨R.u,P.C,R.D,R.L,A,R.Z,h,R.onto,R.inj,fun i _ => by simp [A],
    iSup_le incl,R.sub,?_,?_,⟨R.big,R.quad,R.load,?_⟩,R.o,fun j => g j,
    fun j => (g j).injective,?_,?_,R.sep,dis,?_⟩
  · refine Set.disjoint_left.mpr fun e he u => ?_
    rw [edgeSet_iSup,Set.mem_iUnion] at he
    obtain ⟨j,v⟩ := he
    induction e using Sym2.inductionOn with
    | _ x y => exact (sub j (show (P.C j).Adj x y from v)).2 u
  · intro x
    have eq : (((G \ ⨆ i, P.C i).degree x):ℝ) + (∑ i, ((P.C i).degree x:ℝ)) = G.degree x := by
      exact_mod_cast charge G P.C incl dis x
    linarith [load x]
  · intro i hi
    obtain ⟨c,b,u,v⟩ := R.room i hi
    exact ⟨c,(cnt (R.o i) i (by simp [Supply.I,hi])).2,b,u,v⟩
  · intro j v i l e
    obtain ⟨hi,t⟩ := slots (P.carve j) (m j) (fun i u => (cnt j i u).1) v i l e
    exact ⟨mem_range.mp (mem_filter.mp hi).1,t,(mem_filter.mp hi).2⟩
  · intro i hi v x e
    change g (R.o i) v = .inl x at e
    by_cases hv : v ∈ P.B (R.o i)
    · rw [(m _).1 _ hv] at e
      rw [← Sum.inl.inj e]
      exact P.avoid _ i (by simp [Supply.I,hi]) v hv
    rw [(P.carve _).core] at hv
    push Not at hv
    obtain ⟨u,hu,t⟩ := hv
    rw [(m _).2 u hu v t] at e;contradiction
  intro j e
  rw [exactEdges (P.carve j) (m j) (P.atA j) (fun i u => (cnt j i u).1)]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,hi,z⟩
    obtain ⟨l,q⟩ := mem_filter.mp hi
    have b := mem_range.mp l
    have t := third (R.room i b).1
    refine ⟨i,b,q,?_⟩
    exact z.imp_right fun r => ⟨_,by simp [A],t.1,t.2,r⟩
  rintro ⟨i,hi,eq,z⟩
  refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,eq⟩,?_⟩
  rcases z with z|⟨v,hv,p,q,e⟩
  · exact .inl z
  simp [A,p,q] at hv
  exact .inr (hv ▸ e)
end
end StarLink

namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}

open StarEarly
structure Start (d q : ℕ) (G : SimpleGraph (Fin n)) (S : Finset ℕ)
    (T : ∀ k, SimpleGraph (Fin k)) where
  R : Supply d G S
  size : R.L = n/(768*q)
  small : ∀ x, q*R.D.degree x ≤ n
  masks : ∀ i < n-1, (R.mask i).card ≤ 6*R.L+2
  safe : ∀ i j, i < j → j < n-1 → R.o i = R.o j →
    Disjoint (insert (R.a i) (R.mask i)) (insert (R.a j) (R.mask j))
  owners : ∀ i, n/32 ≤ (R.o i).val ∧ (R.o i).val ≤ 2*n/3 ∧
    (R.o i).val ∉ front S n (n/q/d)
  few : ∀ j, (R.I j).card ≤ 2
  F : ℕ → SimpleGraph (Fin n)
  pre : ∀ i ∈ front S n (n/q/d), (∃ f : Fin i ↪ Fin n, F i = (T i).map f) ∧ F i ≤ G \ R.D
  dis : ∀ i ∈ front S n (n/q/d), ∀ j ∈ front S n (n/q/d), i ≠ j →
    Disjoint (F i).edgeSet (F j).edgeSet
  cost : ∀ x, ((front S n (n/q/d)).biUnion fun i => line (F i) x).card ≤ n/q
  slack : ∀ i ∈ S, i ∉ front S n (n/q/d) → i + n/q/d ≤ n

def threshold (d q : ℕ) := max ((200000*d)^2) (4000*(d+3)*(768*q)^2)

theorem lengths (q : ℕ) (qp : 20000 ≤ q) (hn : threshold d q ≤ n) :
    600 ≤ n/(768*q) ∧ 100*(d+3) ≤ n/(768*q) ∧ 1000*(d+3)*n ≤ (n/(768*q))^2 := by
  let b := 768*q
  have bp : 1 ≤ b := by unfold b;omega
  have big : 4000*(d+3)*b^2 ≤ n := (max_le_iff.mp hn).2
  have twice : 2*b ≤ n := calc
    _ ≤ 4000*(d+3)*b := Nat.mul_le_mul_right b (by omega)
    _ ≤ _ := le_trans (Nat.mul_le_mul_left _ (by nlinarith : b ≤ b^2)) big
  have l : 1000*(d+3) ≤ n/b := by
    rw [Nat.le_div_iff_mul_le bp]
    exact le_trans (Nat.mul_le_mul (by omega : 1000*(d+3) ≤ 4000*(d+3)) (by nlinarith : b ≤ b^2)) big
  change 600 ≤ n/b ∧ 100*(d+3) ≤ n/b ∧ 1000*(d+3)*n ≤ (n/b)^2
  refine ⟨by omega,by omega,?_⟩
  have h : n ≤ 2*(n/b)*b := by
    have a := Nat.mod_add_div n b
    rw [mul_comm b] at a
    rw [mul_assoc]
    have z := Nat.mod_lt n bp
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*b^2 by positivity)
  calc
    _ = 4000*(d+3)*b^2*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ big
    _ ≤ (2*(n/b)*b)*(2*(n/b)*b) := Nat.mul_le_mul h h
    _ = _ := by ring

theorem launch (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : ∀ k, SimpleGraph (Fin k))
    (hd : 3 ≤ d) (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (data : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (q : ℕ) (qp : 20000 ≤ q) (hn : threshold d q ≤ n) (np : 0 < n) :
    Nonempty (Start d q G S T) := by
  obtain ⟨lp,lg,lq⟩ := lengths q qp hn
  let u := fun i : ℕ => (⟨i%n,Nat.mod_lt _ np⟩ : Fin n)
  have inj : ∀ i < n, ∀ j < n, u i = u j → i = j := by
    intro i hi j hj h
    simpa [u,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val h
  have onto : ∀ v, ∃ i < n, u i = v :=
    fun v => ⟨v.val,v.isLt,Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
  have sm : 20000*(n/q) ≤ n := le_trans (Nat.mul_le_mul_right _ qp) (Nat.mul_div_le n q)
  have dm : n/q/d*d ≤ n/q := Nat.div_mul_le_self _ _
  have m := Nat.div_le_self (n/q) d
  obtain ⟨a,o,D,Z,dg,dd,load,room,safe,owners,few⟩ :=
    StarSupply.separated G η p ep eu pu reg S sub many (n/q/d) _ q (by omega)
      lp (Nat.mul_div_le _ _) (by omega) u inj
  let R : Supply d G S := ⟨u,onto,inj,a,D,dg,_,lg,lq,Z,o,load,by
    intro i hi
    obtain ⟨r,t,l,b,_⟩ := room i hi
    exact ⟨r,t,le_trans (by omega) l,fun x h => le_trans (by omega) (b x h)⟩,by
    intro i j l h eq
    exact (safe i j l h eq).mono (subset_insert _ _) (subset_insert _ _)⟩
  obtain ⟨F,pre,dis,fee,slack⟩ := frontPack G T S sub data hd (max_le_iff.mp hn).1 η p ep eu pu reg
    (fun x => D.neighborFinset x) (by simp [D.adj_comm]) (n/q) (n/q/d)
    (fun x => by rw [card_neighborFinset_eq_degree,Nat.le_div_iff_mul_le (by omega),mul_comm];exact dd x)
    (by omega)
  refine ⟨R,rfl,dd,fun i h => (room i h).2.2.2.2,safe,owners,few,F,?_,dis,fun x => (fee x).trans dm,slack⟩
  intro i hi
  obtain ⟨v,b,c⟩ := pre i hi
  exact ⟨v,fun x y e => ⟨b e,fun t => c x y e ((D.mem_neighborFinset _ _).mpr ((D.adj_comm x y).mp t))⟩⟩
end
end StarLink

namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}

open StarEarly
def missing (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) (f : Fin k → Fin n)
    (d : ℕ) (x : Fin n) := d - (physical G B f).degree x

theorem physicalDegree {k : ℕ} (H : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (f : Fin k → Fin n) (inj : Set.InjOn f ↑B) (deg : H.maxDegree ≤ d)
    (x : Fin n) : (physical H B f).degree x ≤ d := by
  rw [← card_neighborFinset_eq_degree]
  by_cases h : ∃ i ∈ B, f i = x
  · obtain ⟨i,u,rfl⟩ := h
    have sub : (physical H B f).neighborFinset (f i) ⊆ (H.neighborFinset i).image f := by
      intro y hy
      obtain ⟨_,v,hv,w,hw,e,z,rfl⟩ := ((physical H B f).mem_neighborFinset _ _).mp hy
      obtain rfl := inj hv u z
      exact mem_image.mpr ⟨w,(H.mem_neighborFinset _ _).mpr e,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by
      rw [card_neighborFinset_eq_degree];exact (H.degree_le_maxDegree i).trans deg))
  have eq : (physical H B f).neighborFinset x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨_,v,hv,_,_,_,z,_⟩ := ((physical H B f).mem_neighborFinset _ _).mp hy
    exact h ⟨v,hv,z⟩
  simp [eq]

variable {R : Supply d G S}
def Cores.loss (P : Cores R T) (j : S) (x : Fin n) :=
  missing (T j) (P.B j) (P.f j) d x

theorem debit (P : Cores R T) (deg : ∀ k ∈ S, (T k).maxDegree ≤ d) (x : Fin n) :
    (∑ j, (P.loss j x:ℝ)) + (∑ j, ((P.C j).degree x:ℝ)) = S.card*(d:ℝ) := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j : S, (d:ℝ) := by
      apply sum_congr rfl
      intro j _
      exact_mod_cast Nat.sub_add_cancel (physicalDegree (T j) (P.B j) (P.f j) (P.inj j) (deg j j.property) x)
    _ = _ := by simp

def Continue {q : ℕ} (U : Start d q G S T) (η : ℝ) :=
  ∃ P : Cores U.R T,
    (∀ j : S, j.val ∈ front S n (n/q/d) → P.C j = U.F j) ∧
    (∀ j : S, j.val ∉ front S n (n/q/d) → P.C j ≤ G \ U.R.D ∧
      ∀ i ∈ front S n (n/q/d), Disjoint (P.C j).edgeSet (U.F i).edgeSet) ∧
    (∀ j l : S, j.val < l.val → j.val ∉ front S n (n/q/d) → l.val ∉ front S n (n/q/d) →
      Disjoint (P.C j).edgeSet (P.C l).edgeSet) ∧
    ∀ x, (∑ j, (P.loss j x:ℝ)) ≤ S.card*(d:ℝ) - G.degree x + 8*η*n

theorem complete {q : ℕ} (U : Start d q G S T) (deg : ∀ k ∈ S, (T k).maxDegree ≤ d)
    (ok : Continue U η) : Result d η n G S T := by
  obtain ⟨P,pre,later,sep,low⟩ := ok
  apply assemble P deg
  refine ⟨?_,?_,fun x => by linarith [debit P deg x,low x]⟩
  · intro j
    by_cases h : j.val ∈ front S n (n/q/d)
    · rw [pre _ h];exact (U.pre _ h).2
    exact (later j h).1
  intro j l lt
  by_cases h : j.val ∈ front S n (n/q/d)
  · rw [pre _ h]
    by_cases t : l.val ∈ front S n (n/q/d)
    · rw [pre _ t];exact U.dis _ h _ t lt.ne
    exact ((later _ t).2 _ h).symm
  by_cases t : l.val ∈ front S n (n/q/d)
  · rw [pre _ t];exact (later _ h).2 _ t
  exact sep _ _ lt h t

def Tail : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1/1000 →
  ∃ q N : ℕ, 20000 ≤ q ∧ ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  S ⊆ Finset.Icc 2 n → 7*n/8 ≤ S.card →
  (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
  let p := ((n.choose 2 - ∑ k ∈ S, (k-1) : ℕ) : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(G.degree v : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n) →
  ∀ U : Start d q G S T, Continue U η

theorem close (tail : Tail) : Literal := by
  intro d hd η ep eu
  obtain ⟨q,N,qp,build⟩ := tail d hd η ep eu
  refine ⟨max N (threshold d q),?_⟩
  intro n hn np G S T sub many data p lo hi reg
  obtain ⟨U⟩ := launch G S T hd η p ep eu hi reg sub many data q qp (max_le_iff.mp hn).2 np
  exact complete U (fun i h => (data i h).2)
    (build n (max_le_iff.mp hn).1 np G S T sub many data lo hi reg U)
end
end StarLink

namespace StarLink
open Finset SimpleGraph StarBud
open scoped Classical
noncomputable section
variable {n d : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)}

open StarPins StarWalk StarSum StarLocal StarEdge StarFive StarState StarHost StarFair StarClock
variable {q k : ℕ}
theorem trims (U : Start d q G S T) (qp : 20000 ≤ q) (j : S) :
    (∀ i ∈ U.R.I j, U.R.a i ∈ free (U.R.I j) U.R.mask) ∧
    Set.InjOn U.R.a ↑(U.R.I j) ∧
    1000*((U.R.I j).biUnion U.R.mask).card ≤ n := by
  have sep (i l) (hi : i ∈ U.R.I j) (hl : l ∈ U.R.I j) (e : i < l) :=
    U.safe i l e (mem_range.mp (mem_filter.mp hl).1) ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
  have out (i) (hi : i ∈ U.R.I j) : U.R.a i ∉ U.R.mask i := by
    obtain ⟨c,u,_,_⟩ := U.R.room i (mem_range.mp (mem_filter.mp hi).1)
    obtain ⟨x,y⟩ := third c
    have b : U.R.a i ∉ U.R.Z i := disjoint_left.mp u (by simp)
    simp [Supply.mask,x,y,b]
  obtain ⟨v,a⟩ := available out sep
  refine ⟨v,a,?_⟩
  have m : ((U.R.I j).biUnion U.R.mask).card ≤ 2*(6*U.R.L+2) := calc
    _ ≤ ∑ i ∈ U.R.I j, (U.R.mask i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ U.R.I j, (6*U.R.L+2) :=
      sum_le_sum fun i h => U.masks i (mem_range.mp (mem_filter.mp h).1)
    _ = (U.R.I j).card * (6*U.R.L+2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (U.few j)
  have z : 768*20000*U.R.L ≤ n := by
    rw [U.size]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ qp)) (Nat.mul_div_le n _)
  have b := U.R.big
  omega

def WindowLaw (H : SimpleGraph (Fin k)) (I : Finset ℕ) (A : ℕ → Fin n)
    (W : Finset (Fin n)) (F : SimpleGraph (Fin n)) (d r : ℕ) :=
  ∃ B c a v w X Y, ∃ P : Law (Fin k → Fin n),
    Carve H B I c a ∧ Spread P B v w r ∧
    (∀ f, 0 < P.p f → Placed H B (fun x => F.neighborFinset x) W f ∧
      physical H B f ≤ F ∧ ∀ i ∈ I, f (a i) = A i) ∧
    ∀ x y, StarEdge.mass P.p (fun f => (physical H B f).Adj x y) ≤
      2*((k-1:ℕ):ℝ)*(1/(r:ℝ))^2 + 2*d*cost r X Y x + 2*d*cost r X Y y

theorem windows (d : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ {G : SimpleGraph (Fin n)} {S : Finset ℕ}
    {T : ∀ k, SimpleGraph (Fin k)} {q : ℕ} (U : Start d q G S T), 20000 ≤ q →
    ∀ j : S, (U.R.I j).Nonempty → (T j).IsTree → (T j).maxDegree ≤ d →
    ∀ F : SimpleGraph (Fin n), (∀ x, 100*j.val + n ≤ 100*F.degree x) →
      (∀ x y, n ≤ 30*(F.neighborFinset x ∩ F.neighborFinset y).card) →
    WindowLaw (T j) (U.R.I j) U.R.a (free (U.R.I j) U.R.mask) F d (n/8192) := by
  obtain ⟨K,L,N,num⟩ := large d (4/5) (1/2) (1/2) (1/100000) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max N (max 100000 (32*((d+1)^7+1))),?_⟩
  intro n hn G S T q U qp j one tree deg F high co
  have z := num n (max_le_iff.mp hn).1
  obtain ⟨np,big⟩ := max_le_iff.mp (max_le_iff.mp hn).2
  obtain ⟨inA,diff,small⟩ := trims U qp j
  have lo : n/32 ≤ j.val := by
    obtain ⟨i,hi⟩ := one
    rw [← (mem_filter.mp hi).2]
    exact (U.owners i).1
  let W := free (U.R.I j) U.R.mask
  have sz : n ≤ W.card + ((U.R.I j).biUnion U.R.mask).card := by
    unfold W free
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have hit (V : Finset (Fin n)) : W.card + V.card ≤ n + (W ∩ V).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (by simpa using card_le_univ (W ∪ V)) _
  have gap : ((n/8192:ℕ):ℝ) + 2 + 5*(1/100000:ℝ)*n ≤ 1/32*((n/128:ℕ):ℝ) := by
    have a : 8192*(((n/8192:ℕ):ℝ)) ≤ n := by exact_mod_cast Nat.mul_div_le n 8192
    have b : (n:ℝ) ≤ 128*((n/128:ℕ):ℝ)+127 := by exact_mod_cast (show n ≤ 128*(n/128)+127 by omega)
    linarith [show (100000:ℝ) ≤ n by exact_mod_cast np]
  have rich (x) (_ : x ∈ W) : j.val+n/8192+n/128 ≤ (W ∩ F.neighborFinset x).card := by
    have a := hit (F.neighborFinset x)
    rw [card_neighborFinset_eq_degree] at a
    have b := high x
    omega
  have common (x y) : 1/32 ≤ frac univ (W ∩ F.neighborFinset x ∩ F.neighborFinset y) := by
    have a := hit (F.neighborFinset x ∩ F.neighborFinset y)
    have b := co x y
    simp only [frac,univ_inter,card_univ,Fintype.card_fin,inter_assoc]
    rw [le_div_iff₀ (by positivity)]
    have l : n ≤ 32*(W ∩ (F.neighborFinset x ∩ F.neighborFinset y)).card := by omega
    linarith [show (n:ℝ) ≤ 32*((W ∩ (F.neighborFinset x ∩ F.neighborFinset y)).card:ℝ) by exact_mod_cast l]
  obtain ⟨B,c,a,v,w,X,Y,P,h,carve,_,_,_,na,sp,_,ok⟩ :=
    ownerLaw tree deg (by omega) one (U.few j) inA diff F (by omega : 0 < n/128) (by omega)
      (by omega) (by norm_num) (by norm_num) z gap (by omega) rich common
  refine ⟨B,c,a,v,w,X,Y,P,carve,sp,?_,edgePrice sp tree deg na ?_⟩
  · intro f p
    obtain ⟨_,_,atA,placed,sub,_⟩ := ok f p
    exact ⟨placed,sub,atA⟩
  intro f p
  exact ⟨(ok f p).1,(ok f p).2.1⟩
end
end StarLink
