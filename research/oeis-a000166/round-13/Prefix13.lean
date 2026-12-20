import Tree13
namespace A000166.Quad.R13

def region (M t : ℕ) (rs : List Filter) (P : Region) : Region :=
  fun i j k l =>
    P (i%M) (j%M) (k%M) (l%M) ∧
    (mask M t (i%M) (j%M) (k%M) (l%M) (pack t rs) (2^(t^4)-1)).testBit
      (code t (i/M) (j/M) (k/M) (l/M)) = true

theorem enlarge {M t : ℕ} {rs : List Filter} {P : Region}
    (hm : 0 < M) (ht : 0 < t) (hv : valid (M*t) rs) (h : covers M P) :
    covers (M*t) (region M t rs P) := by
  intro i j k l hc
  obtain ⟨x,hx,y,hy,z,hz,w,hw,ei,ej,ek,el⟩ := quad_lift M t i j k l hm ht
  have bit := mask_hit hx hy hz hw ei ej ek el hc rs hv (2^(t^4)-1)
    (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (code_correct hx hy hz hw).1)
  have eq (a x : ℕ) (e : a%M+M*x = a%(M*t)) : a%(M*t)/M = x := by
    rw [← e,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt (Nat.mod_lt _ hm),Nat.zero_add]
  unfold region
  simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right M t),eq i x ei,eq j y ej,eq k z ek,eq l w el]
  exact ⟨h i j k l hc,bit⟩

def start : Region := fun a b c d => a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
def at12 := region 1 12 rules12 start
def at36 := region 12 3 rules36 at12
def at180 := region 36 5 rules180 at36

theorem reach12 : covers 12 at12 :=
  enlarge (M := 1) (t := 12) (by decide) (by decide) ok12 (by intro i j k l _; simp [start,Nat.mod_one])
theorem reach36 : covers 36 at36 :=
  enlarge (M := 12) (t := 3) (by decide) (by decide) ok36 reach12
theorem reach180 : covers 180 at180 :=
  enlarge (M := 36) (t := 5) (by decide) (by decide) ok180 reach36

theorem closeBlocks {path : List Step} (g : Good 180 path 83160)
    (h : ∀ a b c d, a < 180 → b < 180 → c < 180 → d < 180 → at180 a b c d → run dest 180 path a b c d = true) : FrontCover := by
  have h' : covers 180 (fun a b c d => run dest 180 path a b c d = true) :=
    fun i j k l hc => h _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (reach180 i j k l hc)
  intro i j k l hc
  simpa only [dest,List.contains_eq_mem,decide_eq_true_eq] using propagate dest g h' i j k l hc
end A000166.Quad.R13
