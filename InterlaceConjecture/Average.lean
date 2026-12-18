module
public import InterlaceConjecture.Sums
public import InterlaceConjecture.Rank
@[expose] public section
namespace ABS.Average
open ABS.Sum ABS.Rank
variable {X Y U : List Nat} {D E : Mat} {V : Nat → Vec}
theorem lemma6 (nd : U.Nodup) (sym : Sym U D) (p : U.Perm (X++Y)) (f : Frame X Y D E V) :
    q U D = tally Y (fun y => N X (aux Y E V y)) := by
  have nd' := p.nodup_iff.mp nd
  have h : Sym (X++Y) D := fun i hi j hj => sym i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj)
  obtain ⟨nx,_,dis⟩ := List.nodup_append.mp nd'
  rw [q_perm p nd]
  unfold q N
  rw [Sum.split X Y nx]
  congr 1
  funext y
  congr 1
  funext x
  rw [propext (pointwise nd' h f (join X x y))]
  apply congrArg bit
  apply reg_congr
  intro i hi j _
  have eq : aux Y E V (join X x y) i j = aux Y E V y i j := by
    unfold aux
    apply congrArg (fun a => E i j ^^ a)
    apply congrP
    intro k hk
    have no : k ∉ X := fun a => dis k a k hk rfl
    simp [join,no]
  simp [diagAdd,eq,join,hi]
private theorem fl_parity (X : List Nat) (A : Mat) (v : Vec) (i : Nat) :
    parity X (flipSet A v i) = (parity X (A i) ^^ (v i && parity X v)) := by
  induction X with
  | nil => simp [parity]
  | cons j X ih =>
    simp only [parity, ih, flipSet]
    cases v i <;> cases v j <;> cases A i j <;> cases parity X (A i) <;> cases parity X v <;> rfl

theorem flip_valid {A : Mat} {v : Vec} (sym : Sym X A) (ev : Even X A)
    (odd : parity X v = true) : Sym X (flipSet A v) ∧ Even X (flipSet A v) := by
  constructor
  · intro i hi j hj
    simp [flipSet,sym i hi j hj,Bool.and_comm]
  intro i hi
  rw [fl_parity,ev i hi,odd]
  simp [flipSet]
theorem cons_aux (i : Nat) (Y : List Nat) (E : Mat) (V : Nat → Vec) (z : Vec) :
    aux (i::Y) E V z = if z i then flipSet (aux Y E V z) (V i) else aux Y E V z := by
  funext a b
  cases h : z i <;> simp [h,aux,parity,flipSet,Bool.xor_left_comm,Bool.xor_comm]
theorem valid (Y : List Nat) (h : Sym X E) (ev : Even X E)
    (odd : ∀ j ∈ Y, parity X (V j) = true) (z : Vec) :
    Sym X (aux Y E V z) ∧ Even X (aux Y E V z) := by
  induction Y with
  | nil =>
    have he : aux [] E V z = E := by funext i j; simp [aux,parity]
    rw [he]
    exact ⟨h,ev⟩
  | cons i Y ih =>
    have w := ih (fun j hj => odd j (.tail _ hj))
    rw [cons_aux]
    split
    · exact flip_valid w.1 w.2 (odd i (.head _))
    exact w
theorem positive (non : 1 ≤ U.length) (p : U.Perm (X++Y)) (f : Frame X Y D E V) :
    1 ≤ X.length := by
  have len := p.length_eq
  cases X with
  | cons => simp
  | nil =>
    cases Y with
    | nil => change U.length = 0 at len; omega
    | cons j Y => have := f.odd j (.head _); simp [parity] at this
#print axioms lemma6
#print axioms valid
end ABS.Average
