namespace FusionRobust

structure Plasma where
  magnetic : Nat
  flow : Nat

def energy (s : Plasma) : Nat :=
  s.magnetic * s.magnetic + s.flow * s.flow

-- The two energy channels exchange roles. Disturbance enters the magnetic
-- channel with gain `gain`; `d` is certified dissipated energy.
def admissible (gain : Nat) (s t : Plasma) (d noise : Nat) : Prop :=
  t.magnetic * t.magnetic + d ≤ s.flow * s.flow + gain * noise ∧
  t.flow * t.flow ≤ s.magnetic * s.magnetic

theorem oneStepBound (gain : Nat) (s t : Plasma) (d noise : Nat)
    (h : admissible gain s t d noise) :
    energy t + d ≤ energy s + gain * noise := by
  calc
    energy t + d = (t.magnetic * t.magnetic + d) +
        t.flow * t.flow := by simp [energy, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ ≤ (s.flow * s.flow + gain * noise) +
        s.magnetic * s.magnetic := Nat.add_le_add h.1 h.2
    _ = energy s + gain * noise := by
        simp [energy, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

inductive Reach (gain : Nat) (start : Plasma) : Nat → Nat → Plasma → Prop where
  | init : Reach gain start 0 0 start
  | advance {budget loss d noise : Nat} {old next : Plasma} :
      Reach gain start budget loss old →
      admissible gain old next d noise →
      Reach gain start (budget + noise) (loss + d) next

-- A finite-horizon robust-control bound: terminal MHD energy plus total
-- dissipation cannot exceed initial energy plus gain times disturbance budget.
theorem horizonBound (gain : Nat) {start finish : Plasma}
    {budget loss : Nat} (h : Reach gain start budget loss finish) :
    energy finish + loss ≤ energy start + gain * budget := by
  induction h with
  | init => simp
  | @advance budget loss d noise old next hprev hadm ih =>
      have hs := oneStepBound gain old next d noise hadm
      calc
        energy next + (loss + d) = (energy next + d) + loss := by
          simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ ≤ (energy old + gain * noise) + loss :=
          Nat.add_le_add_right hs loss
        _ = (energy old + loss) + gain * noise := by
          simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ ≤ (energy start + gain * budget) + gain * noise :=
          Nat.add_le_add_right ih (gain * noise)
        _ = energy start + gain * (budget + noise) := by
          simp [Nat.mul_add, Nat.add_assoc]

end FusionRobust