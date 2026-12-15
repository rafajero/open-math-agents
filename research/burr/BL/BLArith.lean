import BLDeficit
namespace BurrP1.Twin.Spine.Rigid

theorem equal_budget {t G b s N T D : ℕ} (ht : b=14*t+16*G+49)
    (hn : N+s=b+t+G-3)
    (many : N+(t+1+2+(s+1)/2)≤T)
    (gap : D+(T-N)+N+2*(t+1)+3+G≤s)
    (pay : N+(T-N)-1+(4*G-t)≤3*N) (lo : t≤4*G) :
    s=12*t+12*G+36 ∧ T=10*t+11*G+31 ∧ D=0 := by
  omega
#print axioms equal_budget
end BurrP1.Twin.Spine.Rigid
