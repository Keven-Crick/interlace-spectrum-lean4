module
public import InterlaceConjecture.Average
public import InterlaceConjecture.Regular
@[expose] public section
namespace ABS.Pairs
open ABS.Sum ABS.Rank ABS.Average ABS.Structure
variable {X Y : List Nat} {E : Mat} {V : Nat → Vec}
theorem some_max {g : Vec → Nat} {J : Nat} (high : 2^Y.length * (J-1) < tally Y g) :
    ∃ z, J ≤ g z := by
  apply Classical.byContradiction
  intro none
  have h : ∀ z, g z ≤ J-1 := fun z => by
    have : ¬ J ≤ g z := fun le => none ⟨z,le⟩
    omega
  have b := Sum.le Y h
  rw [Sum.const] at b
  omega
theorem paired {g : Vec → Nat} {J : Nat} (ny : Y.Nodup)
    (up : ∀ z, g z ≤ J ∧ g z % 2 = 1) (high : 2^Y.length * (J-1) < tally Y g)
    {j : Nat} (hj : j ∈ Y) :
    ∃ z, g (upd z j false) = J ∧ g (upd z j true) = J := by
  have p := List.perm_cons_erase hj
  have len := p.length_eq
  rw [List.length_cons] at len
  rw [tperm p ny,len,tally,Nat.pow_succ,Nat.mul_assoc] at high
  obtain ⟨z,h⟩ := some_max (Y:=Y.erase j) (J:=2*(J-1)+1) (g:=fun z =>
    g (upd z j false) + g (upd z j true)) (by simpa using high)
  have a := up (upd z j false)
  have b := up (upd z j true)
  exact ⟨z,by omega,by omega⟩
theorem flip {j : Nat} (ny : Y.Nodup) (hj : j ∈ Y) (E : Mat) (V : Nat → Vec) (z : Vec) :
    aux Y E V (upd z j true) = flipSet (aux Y E V (upd z j false)) (V j) := by
  funext a b
  have p := List.perm_cons_erase hj
  have eq : parity (Y.erase j) (fun k => upd z j true k && V k a && V k b) =
      parity (Y.erase j) (fun k => upd z j false k && V k a && V k b) := by
    apply congrP
    intro k hk
    have ne : k ≠ j := fun e => ny.not_mem_erase (e ▸ hk)
    simp [upd,ne]
  unfold flipSet aux
  rw [permP p,permP p,parity,parity,eq]
  simp only [upd,↓reduceIte,Bool.false_and,Bool.true_and,Bool.false_xor]
  simp [Bool.xor_comm,Bool.xor_left_comm]

def Allowed (X : List Nat) (v : Vec) : Prop :=
  (X.filter v).length = 1 ∨ (X.length = 5 ∧ ∀ i ∈ X, v i = true)
theorem single_false {v : Vec} (one : (X.filter v).length = 1)
    {a b : Nat} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) : (v a && v b) = false := by
  apply Bool.eq_false_iff.mpr
  intro both
  have h := Bool.and_eq_true _ _ |>.mp both
  have le : [a,b].length ≤ (X.filter v).length := by
    apply List.Nodup.length_le_of_subset (by simp [ne])
    simpa [List.cons_subset,List.mem_filter] using And.intro (And.intro ha h.1) (And.intro hb h.2)
  simp [one] at le
def whole (X : List Nat) (v : Vec) : Bool := decide ((X.filter v).length ≠ 1)
def mode (X Y : List Nat) (V : Nat → Vec) (z : Vec) :=
  parity Y (fun j => z j && whole X (V j))
theorem pattern (good : ∀ j ∈ Y, Allowed X (V j))
    (E : Mat) (z : Vec) {a b : Nat} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) :
    aux Y E V z a b = (E a b ^^ mode X Y V z) := by
  unfold aux mode
  apply congrArg (fun t => E a b ^^ t)
  apply congrP
  intro j hj
  by_cases one : (X.filter (V j)).length = 1
  · simp [whole,one,Bool.and_assoc,single_false one ha hb ne]
  have all := ((good j hj).resolve_left one).2
  simp [whole,one,all a ha,all b hb]
theorem forced (desc : Descent) (nx : X.Nodup) (ny : Y.Nodup)
    (sy : Sym X E) (ev : Even X E) (odd : ∀ j ∈ Y, parity X (V j) = true)
    (up : ∀ z, N X (aux Y E V z) ≤ jac X.length ∧ N X (aux Y E V z) % 2 = 1)
    (high : 2^Y.length * (jac X.length-1) < tally Y (fun z => N X (aux Y E V z))) :
    ∀ j ∈ Y, Allowed X (V j) := by
  intro j hj
  obtain ⟨z,h0,h1⟩ := paired ny up high hj
  have h := valid Y sy ev odd (upd z j false)
  rw [flip ny hj] at h1
  exact flip_lemma desc nx h.1 h.2 (odd j hj) h0 h1
def OffInv : Prop := ∀ (X : List Nat) (A B : Mat), X.Nodup →
    (∀ i∈X, ∀ j∈X, i≠j → A i j = B i j) → N X A = N X B
theorem uniform (cn : OffInv) (nx : X.Nodup) (ny : Y.Nodup)
    (good : ∀ j ∈ Y, Allowed X (V j))
    (up : ∀ z, N X (aux Y E V z) ≤ jac X.length ∧ N X (aux Y E V z) % 2 = 1)
    (high : 2^Y.length * (jac X.length-1) < tally Y (fun z => N X (aux Y E V z))) :
    ∀ z, N X (aux Y E V z) = jac X.length := by
  intro z
  by_cases ex : ∃ j ∈ Y, (X.filter (V j)).length ≠ 1
  · obtain ⟨j,hj,big⟩ := ex
    obtain ⟨y,h0,h1⟩ := paired ny up high hj
    have all := ((good j hj).resolve_left big).2
    by_cases he : mode X Y V z = mode X Y V (upd y j false)
    · refine Eq.trans (cn X _ _ nx ?_) h0
      intro i hi l hl ne
      rw [pattern good E z hi hl ne,pattern good E _ hi hl ne,he]
    refine Eq.trans (cn X _ _ nx ?_) h1
    intro i hi l hl ne
    rw [flip ny hj,flipSet,pattern good E z hi hl ne,pattern good E _ hi hl ne,all i hi,all l hl]
    revert he
    cases mode X Y V z <;> cases mode X Y V (upd y j false) <;> simp
  obtain ⟨y,hy⟩ := some_max high
  refine Eq.trans (cn X _ _ nx ?_) (Nat.le_antisymm (up y).1 hy)
  intro i hi l hl ne
  unfold aux
  apply congrArg (fun a => E i l ^^ a)
  apply congrP
  intro j hj
  have one : (X.filter (V j)).length = 1 := by
    apply Classical.byContradiction; intro bad
    exact ex ⟨j,hj,bad⟩
  simp [Bool.and_assoc,single_false one hi hl ne]
#print axioms forced
#print axioms uniform
end ABS.Pairs
