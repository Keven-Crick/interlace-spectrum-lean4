module
public import InterlaceConjecture.Attain
@[expose] public section

namespace ABS.Slices
open Realize

/-- The branch with circles = true restricts the witnesses to circle graphs. -/
def Realized (circles : Bool) (n m : Nat) : Prop :=
  ∃ U : List Nat, ∃ D : Mat, U.Nodup ∧ U.length = n ∧ Sym U D ∧ UnitDiag U D ∧
    (circles = true → Circle U D) ∧ q U D = m

/-- The equality m / 2^n = (1 + 2^(-r))/3, with positive denominators cleared. -/
def Scale (n r m : Nat) : Prop := (3*m) * 2^r = 2^n * (2^r+1)

/-- Every listed value occurs, they strictly decrease and the list exhausts
    the entire realized interval from the last value upward. -/
def Top (circles : Bool) (n k : Nat) : Prop :=
  (∀ i, 1 ≤ i → i ≤ k → ∃ m, Realized circles n m ∧ Scale n (2*i-1) m) ∧
  (∀ i j a b, 1 ≤ i → i < j → j ≤ k →
    Scale n (2*i-1) a → Scale n (2*j-1) b → b < a) ∧
  (∀ m b, Realized circles n m → Scale n (2*k-1) b → b ≤ m →
    ∃ i, 1 ≤ i ∧ i ≤ k ∧ Scale n (2*i-1) m)

def Upper : Prop :=
  ∀ {U : List Nat} {D : Mat}, U.Nodup → 1 ≤ U.length → Sym U D → UnitDiag U D →
    2^U.length < 3*q U D →
      ∃ r, 1 ≤ r ∧ r ≤ U.length ∧ r%2=1 ∧ 3*q U D = 2^U.length + 2^(U.length-r)

def Missing : Prop :=
  ∀ {U : List Nat} {D : Mat}, U.Nodup → 8 ≤ U.length → Sym U D → UnitDiag U D →
    q U D + 2 ≠ jac U.length

private theorem residue (r : Nat) : 2^r % 3 = 1 + r%2 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; by_cases h : r%2=0 <;> omega

theorem jac_even (r : Nat) (h : r%2 = 0) : 3*jac r + 1 = 2^r := by
  have := residue r
  unfold jac
  rw [h,Nat.add_zero]
  omega

theorem jac_odd (r : Nat) (h : r%2 = 1) : 3*jac r = 2^r + 1 := by
  have := residue r
  unfold jac
  rw [h]
  omega

theorem scale_exact (n r m : Nat) :
    Scale n r m ↔ r ≤ n ∧ 3*m = 2^n + 2^(n-r) := by
  unfold Scale
  rw [Nat.mul_add,Nat.mul_one]
  constructor
  · intro h
    have p : 0 < 2^n := Nat.pow_pos (by decide)
    have d : (3*m - 2^n) * 2^r = 2^n := by rw [Nat.sub_mul]; omega
    have gt : 2^n < 3*m :=
      Nat.lt_of_mul_lt_mul_right (by omega : 2^n * 2^r < 3*m * 2^r)
    have le : 2^r ≤ 2^n := d ▸ Nat.le_mul_of_pos_left (2^r) (by omega : 0 < 3*m-2^n)
    have l := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    have ee : 3*m - 2^n = 2^(n-r) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^r)
        (by rw [d,←Nat.pow_add,Nat.sub_add_cancel l])
    exact ⟨l,by omega⟩
  rintro ⟨le,eq⟩
  rw [eq,Nat.add_mul,←Nat.pow_add,←Nat.pow_add,Nat.sub_add_cancel le]

theorem scaled_decreasing {n r s a b : Nat}
    (hs : r < s) (ha : Scale n r a) (hb : Scale n s b) : b < a := by
  obtain ⟨_,ax⟩ := (scale_exact _ _ _).mp ha
  obtain ⟨_,bx⟩ := (scale_exact _ _ _).mp hb
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n-s < n-r)
  omega

theorem attain_any (circles : Bool) (r n : Nat) (pos : 1 ≤ r) (le : r ≤ n) :
    Realized circles n (2^(n-r)*jac r) := by
  obtain ⟨U,D,nd,len,sym,diag,cir,res⟩ := attain r n pos le
  exact ⟨U,D,nd,len,sym,diag,fun _ => cir,res⟩

theorem high_count (r n : Nat) (le : r ≤ n) (odd : r%2=1) :
    3 * (2^(n-r)*jac r) = 2^n + 2^(n-r) := by
  rw [Nat.mul_left_comm,jac_odd r odd,Nat.mul_add,Nat.mul_one,←Nat.pow_add,
    Nat.sub_add_cancel le]

theorem low_count (r n : Nat) (le : r ≤ n) (even : r%2=0) :
    3 * (2^(n-r)*jac r) + 2^(n-r) = 2^n := by
  have h := congrArg (fun x => 2^(n-r)*x) (jac_even r even)
  simp only [Nat.mul_add,Nat.mul_one,←Nat.pow_add,Nat.sub_add_cancel le] at h
  rw [Nat.mul_left_comm]
  exact h

theorem theorem2 (upper : Upper) (circles : Bool) (n m : Nat) (pos : 1 ≤ n) :
    Realized circles n m ∧ 2^n < 3*m ↔
      ∃ r, 1 ≤ r ∧ r ≤ n ∧ r%2=1 ∧ 3*m = 2^n + 2^(n-r) := by
  constructor
  · rintro ⟨⟨U,D,nd,rfl,sym,diag,_,rfl⟩,gt⟩
    exact upper nd pos sym diag gt
  rintro ⟨r,pr,le,odd,eq⟩
  have a := high_count r n le odd
  have p : 0 < 2^(n-r) := Nat.pow_pos (by decide)
  have e : m = 2^(n-r)*jac r := by omega
  exact ⟨e.symm ▸ attain_any circles r n pr le,by omega⟩

theorem corollary3 (upper : Upper) (circles : Bool) (n k : Nat)
    (pos : 1 ≤ n) (pk : 1 ≤ k) : Top circles n k ↔ 2*k-1 ≤ n := by
  constructor
  · intro top
    obtain ⟨m,_,e⟩ := top.1 k pk (Nat.le_refl _)
    exact ((scale_exact _ _ _).mp e).1
  intro le
  refine ⟨?_,?_,?_⟩
  · intro i pi hi
    have li : 2*i-1 ≤ n := by omega
    exact ⟨_,attain_any circles (2*i-1) n (by omega) li,
      (scale_exact _ _ _).mpr ⟨li,high_count _ _ li (by omega)⟩⟩
  · intro i j a b pi ij _ ha hb
    exact scaled_decreasing (by omega) ha hb
  intro m b real eb bm
  have gt : 2^n < 3*m := by
    have e := ((scale_exact _ _ _).mp eb).2
    have p : 0 < 2^(n-(2*k-1)) := Nat.pow_pos (by decide)
    omega
  obtain ⟨r,pr,lr,odd,eq⟩ := (theorem2 upper circles n m pos).mp ⟨real,gt⟩
  have sc := (scale_exact _ _ _).mpr ⟨lr,eq⟩
  have rk : r ≤ 2*k-1 := Nat.le_of_not_gt fun h => Nat.not_lt.mpr bm (scaled_decreasing h eb sc)
  exact ⟨(r+1)/2,by omega,by omega,by rw [show 2*((r+1)/2)-1 = r by omega]; exact sc⟩

def Below (circles : Bool) (n m : Nat) : Prop := Realized circles n m ∧ 3*m < 2^n

/-- Every even parameter gives a lower-tail realization, including circle graphs. -/
theorem realize_low (circles : Bool) {r n m : Nat} (pos : 1 ≤ r) (le : r ≤ n)
    (even : r%2=0) (eq : 3*m + 2^(n-r) = 2^n) : Below circles n m := by
  have h := low_count r n le even
  have p : 0 < 2^(n-r) := Nat.pow_pos (by decide)
  have e : m = 2^(n-r)*jac r := by omega
  exact ⟨e.symm ▸ attain_any circles r n pos le,by omega⟩

theorem corollary12 (circles : Bool) (n : Nat) (pos : 2 ≤ n) :
    Below circles n (2^n/3) ∧ ∀ m, Below circles n m → m ≤ 2^n/3 := by
  constructor
  · have e := residue n
    apply realize_low circles (r:=n-n%2) (by omega) (by omega) (by omega)
    by_cases h : n%2=0
    · rw [show n-(n-n%2)=0 by omega,Nat.pow_zero]; omega
    rw [show n-(n-n%2)=1 by omega,Nat.pow_one]; omega
  rintro m ⟨_,lt⟩
  omega

/-- On every order at least eight, one of the two counts just below the
    floor is absent and the other is attained by a circle graph. -/
theorem sharp_gap (missing : Missing) (circles : Bool) (n : Nat) (large : 8 ≤ n) :
    Below circles n (2^n/3) ∧
    (n%2=0 → Below circles n (2^n/3-1) ∧ ¬ Realized circles n (2^n/3-2)) ∧
    (n%2=1 → ¬ Realized circles n (2^n/3-1) ∧ Below circles n (2^n/3-2)) := by
  have e := residue n
  have big : 256 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have miss (m : Nat) (e : m + 2 = jac n) : ¬ Realized circles n m := by
    rintro ⟨U,D,nd,rfl,sym,diag,_,rfl⟩
    exact missing nd large sym diag e
  refine ⟨(corollary12 circles n (by omega)).1,?_,?_⟩
  · intro he
    constructor
    · apply realize_low circles (r:=n-2) (by omega) (by omega) (by omega)
      rw [show n-(n-2)=2 by omega,show 2^2=4 by decide]
      omega
    apply miss
    have := jac_even n he
    omega
  intro ho
  constructor
  · apply miss
    have := jac_odd n ho
    omega
  apply realize_low circles (r:=n-3) (by omega) (by omega) (by omega)
  rw [show n-(n-3)=3 by omega,show 2^3=8 by decide]
  omega

#print axioms theorem2
#print axioms corollary3
#print axioms corollary12
#print axioms sharp_gap
end ABS.Slices
