module
public import InterlaceConjecture.Slices
@[expose] public section
namespace ABS.Realize

/- For the full class of two lists related by a binary stable sort, the
   lower tail also has a closed form. Repeated neighboring keys contribute
   a power of two. Only the first key and parity of the run count matter
   after removing this power of two. -/

def delta (c e : Bool) (p : Fin 6) : Int :=
  if e then
    if p == 5 || (if c then p == 3 else p == 0) then 2 else -1
  else
    if p == 4 || (if c then p == 2 else p == 1) then -2 else 1

private theorem dInit : ∀ (c : Bool) (p : Fin 6),
    3 * (((winning p).toNat : Int) + (winning (next c p)).toNat) - 2 =
      delta c false p := by decide

private theorem dStep : ∀ (b c e : Bool) (p : Fin 6),
    delta c e p + delta c e (next b p) =
      if b = c then 2 * delta c e p else delta b (!e) p := by decide

noncomputable def diff (X : List Nat) (k : Vec) (p : Fin 6) : Int :=
  3 * (score X k p : Int) - 2^X.length

theorem diff_step (i : Nat) (X : List Nat) (k : Vec) (p : Fin 6) (h : i ∉ X) :
    diff (i::X) k p = diff X k p + diff X k (next (k i) p) := by
  simp only [diff,score_cons i X k p h,List.length_cons,Int.pow_succ,Int.natCast_add]
  omega

theorem diff_form (i : Nat) (X : List Nat) (k : Vec) (h : (i::X).Nodup) :
    ∃ d, d ≤ X.length ∧ ∀ p : Fin 6,
      diff (i::X) k p = 2^d * delta (k i) (((i::X).length-d)%2 == 0) p := by
  induction X generalizing i with
  | nil =>
    refine ⟨0,Nat.le_refl _,fun p => ?_⟩
    rw [diff,score_cons _ _ _ _ (by simp),score_nil,score_nil,Int.natCast_add,Int.pow_zero,Int.one_mul]
    exact dInit (k i) p
  | cons j X ih =>
    obtain ⟨ni,nj⟩ := List.nodup_cons.mp h
    obtain ⟨d,le,eq⟩ := ih j nj
    by_cases same : k i = k j
    · refine ⟨d+1,by simp; omega,fun p => ?_⟩
      rw [diff_step i _ k p ni,eq,eq,←Int.mul_add,dStep,ite_eq_left same,
        same,List.length_cons (a:=i),Nat.add_sub_add_right,Int.pow_succ,Int.mul_assoc]
    refine ⟨d, by simp; omega,fun p => ?_⟩
    have toggle : (!(((j::X).length-d)%2 == 0)) = (((i::j::X).length-d)%2 == 0) := by
      simp only [List.length_cons]
      by_cases t : (X.length+1-d)%2 = 0
      · simp [t,show (X.length+1+1-d)%2 = 1 by omega]
      simp [t,show (X.length+1+1-d)%2 = 0 by omega]
    rw [diff_step i _ k p ni,eq,eq,←Int.mul_add,dStep,ite_eq_right same,toggle]

theorem count_score (n : Nat) (k : Vec) :
    q (List.range n) (graph k) = score (List.range n) k 0 := by
  unfold q score
  apply congrArg (tally _)
  funext z
  exact congrArg bit (propext (free_iff k z _ List.pairwise_lt_range))

/-- The complete spectrum strictly below one third in the binary-key
    class. Both arbitrary keys and every positive order are included. -/
theorem binary_below (n m : Nat) (pos : 1 ≤ n) :
    ((∃ k : Vec, q (List.range n) (graph k) = m) ∧ 3*m < 2^n) ↔
    ∃ r : Nat, 1 ≤ r ∧ r ≤ n ∧ r%2 = 0 ∧ 3*m + 2^(n-r) = 2^n := by
  constructor
  · rintro ⟨⟨k,hk⟩,lt⟩
    rw [count_score] at hk
    have aux (X : List Nat) (nd : X.Nodup) (len : X.length = n) :
        ∃ d, d < n ∧ ∃ c : Bool, diff X k 0 = 2^d * delta c ((n-d)%2 == 0) 0 := by
      cases X with
      | nil => simp at len; omega
      | cons i X =>
        obtain ⟨d,le,h⟩ := diff_form i X k nd
        subst n
        exact ⟨d,by simp; omega,k i,h 0⟩
    obtain ⟨d,le,c,h⟩ := aux _ List.nodup_range List.length_range
    rw [diff,hk,List.length_range] at h
    have pow (j : Nat) : (2 : Int)^j = ↑((2:Nat)^j) := by simp
    have powPos : 0 < (2:Nat)^d := Nat.pow_pos (by decide)
    by_cases e : (n-d)%2 = 0
    · refine ⟨n-d,by omega,by omega,e,?_⟩
      rw [show n-(n-d)=d by omega]
      cases c <;> simp [delta,e] at h <;> rw [pow n,pow d] at h <;> omega
    cases c <;> simp [delta,e] at h <;> rw [pow n,pow d] at h <;> omega
  rintro ⟨r,pr,le,er,eq⟩
  have a := padded n r (n-r) 0 (by omega) pr
  rw [show r+(n-r) = n by omega,←List.range_eq_range',←count_score] at a
  have powPos : 0 < (2:Nat)^(n-r) := Nat.pow_pos (by decide)
  have t := Slices.low_count r n le er
  exact ⟨⟨key n r,a.trans (by omega)⟩,by omega⟩

#print axioms binary_below
end ABS.Realize
