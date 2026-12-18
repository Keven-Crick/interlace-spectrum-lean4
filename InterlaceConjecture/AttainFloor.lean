module
public import InterlaceConjecture.Equality

@[expose] public section
namespace ABS.Slices
open ABS.Rank ABS.Average
variable {X Y U : List Nat} {D E : Mat} {V : Nat → Vec}

/-- Exact equality cases in Corollary 12. The second conjunct is equality
    in the fixed-rank bound, equivalently degree at most two by Lemma 5. -/
theorem floor_iff (nd : U.Nodup) (pos : 2 ≤ U.length) (sym : Sym U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) :
    q U D = 2^U.length / 3 ↔
      X.length = 2*(U.length/2) ∧ q U D = 2^Y.length * jac X.length := by
  have len := p.length_eq
  rw [List.length_append] at len
  have pw : 2^U.length = 2^Y.length * 2^X.length := by
    rw [len,Nat.add_comm,Nat.pow_add]
  have px := positive (by omega : 1 ≤ U.length) p f
  have j := jac_eq _ px
  have powpos : 2 ≤ 2^X.length := Nat.pow_le_pow_right (by decide : 0 < 2) px
  have jpos : 1 ≤ jac X.length := by omega
  have pwpos : 0 < 2^Y.length := Nat.pow_pos (by decide)
  have even_value (even : X.length%2=0) (eq : q U D = 2^Y.length * jac X.length) :
      3*q U D + 2^Y.length = 2^U.length := by
    have e : 3*jac X.length + 1 = 2^X.length := by omega
    rw [pw,←e,Nat.mul_add,Nat.mul_one,eq,Nat.mul_left_comm 3]
  constructor
  · intro ha
    rcases dichotomy nd (by omega) sym p f with low | ⟨eq,_⟩
    · have le := Nat.mul_le_mul_left (2^Y.length)
        (show 3*(jac X.length-1)+2 ≤ 2^X.length by omega)
      rw [Nat.mul_add,Nat.mul_left_comm (2^Y.length) 3,←pw] at le
      cases Y with
      | cons i Y =>
        have : 2 ≤ 2^(i::Y).length :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by simp : 1 ≤ (i::Y).length)
        omega
      | nil =>
        have odd := (terms nd (by omega) p f (fun _ => false)).2
        have eq : q U D % 2 = 1 := by
          rw [lemma6 nd sym p f,tally]
          exact odd
        simp only [List.length_nil,Nat.pow_zero,Nat.one_mul] at low pw
        have pos2 : 2^U.length % 2 = 0 := by
          rw [show U.length = (U.length-1)+1 by omega,Nat.pow_succ]
          omega
        omega
    have ev : X.length%2=0 := by
      by_cases ev : X.length%2=0
      · exact ev
      have hi : 3*q U D = 2^U.length + 2^Y.length := by
        rw [eq,Nat.mul_left_comm 3,show 3*jac X.length = 2^X.length+1 by omega,
          Nat.mul_add,Nat.mul_one,←pw]
      omega
    have h := even_value ev eq
    have ysm : Y.length ≤ 1 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [Nat.pow_one]; omega)
    exact ⟨by omega,eq⟩
  rintro ⟨rank,eq⟩
  have h := even_value (by omega) eq
  have ysm : 2^Y.length ≤ 2 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Y.length ≤ 1)
  omega

theorem corollary12_cases (nd : U.Nodup) (pos : 2 ≤ U.length) (sym : Sym U D)
    (diag : UnitDiag U D) :
    q U D = 2^U.length / 3 ↔ LowDegree U D ∧ rank U D = 2*(U.length/2) := by
  obtain ⟨X,Y,E,V,p,f⟩ := frame_exists U nd D sym diag
  rw [floor_iff nd pos sym p f,frame_rank nd sym p f,
    (lemma5 nd (by omega) sym diag p f).2,and_comm]

#print axioms floor_iff
#print axioms corollary12_cases
end ABS.Slices
