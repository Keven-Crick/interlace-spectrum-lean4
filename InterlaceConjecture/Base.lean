module
public import Init
@[expose] public section
namespace ABS
abbrev Vec := Nat → Bool
abbrev Mat := Nat → Vec
def parity : List Nat → Vec → Bool
| [], _ => false
| i::l, x => x i ^^ parity l x
def dot (X : List Nat) (x y : Vec) := parity X fun i => x i && y i
def Sym (X : List Nat) (A : Mat) : Prop := ∀ i ∈ X, ∀ j ∈ X, A i j = A j i
def Even (X : List Nat) (A : Mat) : Prop := ∀ i ∈ X, parity X (A i) = A i i
def UnitDiag (X : List Nat) (A : Mat) : Prop := ∀ i ∈ X, A i i = true
def Inv (X : List Nat) (E D : Mat) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, dot X (E i) (D j) = (i == j)
structure Frame (X Y : List Nat) (D E : Mat) (V : Nat → Vec) : Prop where
  symm : Sym X E
  even : Even X E
  inv : Inv X E D
  cols : ∀ j ∈ Y, ∀ i ∈ X ++ Y, D i j = dot X (D i) (V j)
  odd : ∀ j ∈ Y, parity X (V j) = true
def flipSet (A : Mat) (v : Vec) : Mat := fun i j => A i j ^^ (v i && v j)
def off (A : Mat) : Mat := fun i j => (i != j) && A i j
def jac (s : Nat) := (2^s + s%2) / 3
def upd (z : Vec) (i : Nat) (b : Bool) : Vec := fun j => if j = i then b else z j
def tally : List Nat → (Vec → Nat) → Nat
| [], f => f (fun _ => false)
| i::l, f => tally l fun z => f (upd z i false) + f (upd z i true)
def Regular (X : List Nat) (A : Mat) : Prop :=
  ∀ w : Vec, (∀ i ∈ X, dot X (A i) w = false) → ∀ i ∈ X, w i = false
def diagAdd (A : Mat) (z : Vec) : Mat := fun i j => A i j ^^ ((i == j) && z i)
noncomputable def bit (P : Prop) : Nat := by classical exact if P then 1 else 0
noncomputable def N (X : List Nat) (A : Mat) := tally X fun z => bit (Regular X (diagAdd A z))
def Free (X : List Nat) (D : Mat) (z : Vec) : Prop :=
  ∀ w : Vec, (∀ i ∈ X, dot X (D i) (fun j => z j && w j) = w i) → ∀ i ∈ X, w i = false
noncomputable def q (X : List Nat) (D : Mat) := tally X fun z => bit (Free X D z)
end ABS
