import Result16
import Census
namespace A000166.Quad.R17
open R13 R14 R15 R16

def sq121 := 0x8e91d23a4748e91d23a4748e91d23b
def row121 := 0x177eefddfbbf77eefddfbfff7eefddf
def f121 : Filter := ⟨19,7,46,49,55,0x6f7bdff7bdef7b⟩

set_option maxRecDepth 65536 in
theorem index121 (n a : ℕ) (he : Even n) (hs : numDerangements n = a^2)
    (hn : n%11 = 5) : n%121 = 38 := by
  have h := checkedSquareRow_sound 121 sq121 row121 n a (by decide) (by decide +kernel) he hs
  have e : ∀ x : Fin 121, x.val%11 = 5 → row121.testBit x.val = true → x.val = 38 :=
    by decide +kernel
  exact e ⟨_,Nat.mod_lt n (by decide)⟩ (by change n%121%11 = 5; rwa [Nat.mod_mod_of_dvd n
    (by decide : 11 ∣ 121)]) h

set_option maxRecDepth 65536 in
theorem sound121 : Sound 83160 f121 :=
  checked 83160 ⟨121,4,55,19,7,55,0x6f7bdff7bdef7b,sq121,row121⟩ 46 49 (by decide +kernel)

theorem pass121 (i j k l : ℕ) (hc : Candidate i j k l) :
    f121.test i j k l = true := by
  have h := sound121 i j k l hc
  unfold Filter.test at h
  rw [reduceDot 83160 _ _ _ _ _ _ _ _ _ (by decide : f121.d ∣ 83160)] at h
  exact h

def special (i j k l : ℕ) := (19*i+7*j+46*k+49*l)%5 = 2

theorem project121 (i j k l : ℕ) (hc : Candidate i j k l) (hp : special i j k l) :
    (19*i+7*j+46*k+49*l)%55 = 32 := by
  let x := 19*i+7*j+46*k+49*l
  have h : ∀ v : Fin 55, v.val%5 = 2 → (0x6f7bdff7bdef7b:ℕ).testBit v.val = true → v.val = 32 :=
    by decide +kernel
  apply h ⟨x%55,Nat.mod_lt _ (by decide)⟩
  · change x%55%5 = 2
    rw [Nat.mod_mod_of_dvd x (by decide : 5 ∣ 55)]
    exact hp
  · exact pass121 i j k l hc

def front17 := (kept front).filter (atPoint f121.test)
set_option maxRecDepth 65536 in
theorem count17 : front17.length = 53 := by decide +kernel

theorem narrow17 : FrontCover ↔ covers 83160
    (fun a b c d => (a,b,c,d) ∈ front17) := by
  rw [narrowFront]
  constructor
  · intro h i j k l hc
    exact List.mem_filter.mpr ⟨h i j k l hc,sound121 i j k l hc⟩
  · intro h i j k l hc
    exact (List.mem_filter.mp (h i j k l hc)).1
end A000166.Quad.R17
