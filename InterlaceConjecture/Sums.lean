module
public import InterlaceConjecture.Base
@[expose] public section

namespace ABS.Sum

theorem congrP {X : List Nat} {v w : Vec} (eq : ∀ i ∈ X, v i = w i) :
    parity X v = parity X w := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, parity, eq x (by simp), ih (fun i hi => eq i (by simp [hi]))]

theorem permP {X Y : List Nat} (h : X.Perm Y) (v : Vec) :
    parity X v = parity Y v := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [parity, ih]
  | swap i j l => simp only [parity, Bool.xor_left_comm]
  | trans _ _ ih ij => exact ih.trans ij

private theorem commute (v : Vec) {i j : Nat} (h : i ≠ j) (a b : Bool) :
    upd (upd v i a) j b = upd (upd v j b) i a := by
  funext k
  unfold upd
  split <;> split <;> grind
theorem tperm {X Y : List Nat} (h : X.Perm Y) (nd : X.Nodup) (f : Vec → Nat) :
    tally X f = tally Y f := by
  induction h generalizing f with
  | nil => rfl
  | cons i p ih => rw [tally,tally,ih (List.nodup_cons.mp nd).2]
  | swap i j l =>
    have ne : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    simp only [tally]
    congr 1
    funext z
    simp only [commute z ne]
    omega
  | trans p _ ih ik => exact (ih nd f).trans (ik (p.nodup_iff.mp nd) f)
theorem const (X : List Nat) (a : Nat) :
    tally X (fun _ => a) = 2^X.length * a := by
  induction X generalizing a with
  | nil => simp [tally]
  | cons i X ih => rw [tally,ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc, Nat.two_mul]
theorem le (X : List Nat) {f g : Vec → Nat} (h : ∀ z, f z ≤ g z) :
    tally X f ≤ tally X g := by
  induction X generalizing f g with
  | nil => exact h _
  | cons i X ih =>
    rw [tally,tally]
    exact ih fun _ => Nat.add_le_add (h _) (h _)
def join (X : List Nat) (x y : Vec) : Vec := fun i => if i ∈ X then x i else y i
theorem split (X Y : List Nat) (nd : X.Nodup) (f : Vec → Nat) :
    tally (X ++ Y) f = tally Y (fun y => tally X (fun x => f (join X x y))) := by
  induction X generalizing f with
  | nil =>
    have e (x y : Vec) : join [] x y = y := by funext j; simp [join]
    simp [tally,e]
  | cons i X ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have e (x y : Vec) (b : Bool) : join (i::X) (upd x i b) y = upd (join X x y) i b := by
      funext j
      by_cases h : j = i <;> simp [join,upd,h]
    simp only [List.cons_append,tally,ih nd,e]
theorem q_perm {X Y : List Nat} (p : X.Perm Y) (nd : X.Nodup) (D : Mat) :
    q X D = q Y D := by
  unfold q
  rw [tperm p nd]
  congr 1
  funext z
  unfold Free dot
  simp only [p.mem_iff,permP p]

theorem reg_congr {X : List Nat} {A B : Mat}
    (e : ∀ i ∈ X, ∀ j ∈ X, A i j = B i j) : Regular X A = Regular X B := by
  have k (i) (hi : i ∈ X) (w : Vec) : dot X (A i) w = dot X (B i) w :=
    congrP fun j hj => by rw [e i hi j hj]
  unfold Regular
  simp +contextual only [k]
end ABS.Sum
