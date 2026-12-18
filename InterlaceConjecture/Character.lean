module
public import InterlaceConjecture.Pair
public import InterlaceConjecture.Even
public import InterlaceConjecture.RegularConverse

@[expose] public section
namespace ABS.Character
open ABS.Rank ABS.Average ABS.Structure
variable {U X Y : List Nat} {D E : Mat} {V : Nat → Vec}

private theorem baseline (Y : List Nat) (E : Mat) (V : Nat → Vec) :
    aux Y E V (fun _ => false) = E := by
  induction Y with
  | nil => funext i j; simp [aux,parity]
  | cons i Y ih => simp [cons_aux,ih]

private theorem propagate (nd : X.Nodup) (sy : Sym X E) (ev : Even X E)
    (odd : ∀ j ∈ Y, parity X (V j) = true)
    (cy : Cycle X E) (ok : ∀ j ∈ Y, Pairs.Allowed X (V j))
    (z : Vec) : Cycle X (aux Y E V z) := by
  induction Y with
  | nil =>
    have h : aux [] E V z = E := by funext i j; simp [aux,parity]
    rwa [h]
  | cons i Y ih =>
    have hy := fun j (hj : j ∈ Y) => odd j (.tail _ hj)
    have cy' := ih hy (fun j hj => ok j (.tail _ hj))
    rw [cons_aux]
    split
    · exact (cycle_flip_iff nd (valid Y sy ev hy z).1 _ (odd i (.head _)) cy').mpr
        (ok i (.head _))
    exact cy'

/-- Proposition 10, including the exceptional weight-five columns. -/
theorem proposition10 (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) (big : 3 ≤ X.length) :
    q U D = 2^Y.length * jac X.length ↔
      Cycle X E ∧ ∀ j ∈ Y, Pairs.Allowed X (V j) := by
  obtain ⟨nx,ny,_⟩ := List.nodup_append.mp (p.nodup_iff.mp nd)
  have size := positive pos p f
  have up (z : Vec) := Diag.upper X _ nx (valid Y f.symm f.even f.odd z).1
    (valid Y f.symm f.even f.odd z).2 size
  rw [lemma6 nd sym p f]
  constructor
  · intro eq
    have high : 2^Y.length * (jac X.length-1) < tally Y (fun z => N X (aux Y E V z)) := by
      rw [eq]
      have := up (fun _ => false)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    have ok := Pairs.forced Diag.eq_erase nx ny f.symm f.even f.odd up high
    have mx := Pairs.uniform Diag.N_congr nx ny ok up high (fun _ => false)
    rw [baseline] at mx
    exact ⟨(cycle_iff nx f.symm f.even big).mp mx,ok⟩
  rintro ⟨cy,ok⟩
  have eq (z : Vec) : N X (aux Y E V z) = jac X.length := by
    have h := valid Y f.symm f.even f.odd z
    exact cycle_maximal nx h.1 h.2 big (propagate nx f.symm f.even f.odd cy ok z)
  simp only [eq]
  exact Sum.const _ _

theorem low_rank (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) (small : X.length ≤ 2) :
    q U D = 2^Y.length * jac X.length := by
  have nx := (List.nodup_append.mp (p.nodup_iff.mp nd)).1
  have size := positive pos p f
  have J : jac X.length = 1 := by
    rcases (show X.length = 1 ∨ X.length = 2 by omega) with l|l <;> rw [l] <;> decide
  have eq (z : Vec) : N X (aux Y E V z) = jac X.length := by
    have up := Diag.upper X _ nx (valid Y f.symm f.even f.odd z).1
      (valid Y f.symm f.even f.odd z).2 size
    omega
  rw [lemma6 nd sym p f]
  simp only [eq]
  exact Sum.const _ _

/-- At rank one the closed adjacency matrix is the all-ones matrix. -/
theorem one_clique (sym : Sym U D) (p : U.Perm (X++Y))
    (f : Frame X Y D E V) (one : X.length = 1) :
    ∀ i ∈ U, ∀ j ∈ U, D i j = true := by
  obtain ⟨a,X,rfl⟩ := List.exists_cons_of_ne_nil (l:=X) (by intro h; simp [h] at one)
  have e : X = [] := by simpa using one
  subst X
  have ea := f.inv a (by simp) a (by simp)
  simp [dot,parity] at ea
  have all (i : Nat) (hi : i ∈ U) : D i a = true := by
    have mem := p.mem_iff.mp hi
    simp at mem
    rcases mem with rfl|mem
    · exact ea.2
    have odd := f.odd i mem
    simp [parity] at odd
    rw [sym _ hi _ (p.mem_iff.mpr (by simp)),f.cols i mem a (by simp)]
    simp [dot,parity,ea.2,odd]
  intro i hi j hj
  have mem := p.mem_iff.mp hj
  simp at mem
  rcases mem with rfl|mem
  · exact all i hi
  have odd := f.odd j mem
  simp [parity] at odd
  rw [f.cols j mem i (p.mem_iff.mp hi)]
  simp [dot,parity,all i hi,odd]

/-- At rank two the two nonempty fibers of a Boolean labeling are precisely
    the two cliques, including the diagonal of the closed adjacency matrix. -/
theorem two_cliques (nd : U.Nodup) (sym : Sym U D) (p : U.Perm (X++Y))
    (f : Frame X Y D E V) (two : X.length = 2) :
    ∃ c : Vec, (∃ i ∈ U, c i = false) ∧ (∃ j ∈ U, c j = true) ∧
      ∀ i ∈ U, ∀ j ∈ U, D i j = (c i == c j) := by
  obtain ⟨a,X,rfl⟩ := List.exists_cons_of_ne_nil (l:=X) (by intro h; simp [h] at two)
  obtain ⟨b,X,rfl⟩ := List.exists_cons_of_ne_nil (l:=X) (by intro h; simp [h] at two)
  have e : X = [] := by simpa using two
  subst X
  have na := (List.nodup_append.mp (p.nodup_iff.mp nd)).1
  have ab : a ≠ b := by simpa using na
  have ha : a ∈ U := p.mem_iff.mpr (by simp)
  have hb : b ∈ U := p.mem_iff.mpr (by simp)
  have ea := f.even a (by simp)
  have eab : E a b = false := by
    cases aa : E a a <;> cases d : E a b <;> simp [parity,aa,d] at ea ⊢
  have eba := (f.symm b (by simp) a (by simp)).trans eab
  have da := f.inv a (by simp) a (by simp)
  have db := f.inv b (by simp) b (by simp)
  simp [dot,parity,eab,eba] at da db
  have dba := f.inv a (by simp) b (by simp)
  simp [dot,parity,eab,da.1,show (a == b) = false by simp [ab]] at dba
  have dab := (sym a ha b hb).trans dba
  have vb (i : Nat) (hi : i ∈ Y) : D i b = V i b := by
    rw [sym _ (p.mem_iff.mpr (by simp [hi])) _ hb,f.cols i hi b (by simp)]
    simp [dot,parity,db.2,dba]
  have va (i : Nat) (hi : i ∈ Y) : V i a = !V i b := by
    have odd := f.odd i hi
    cases l : V i a <;> cases r : V i b <;> simp [parity,l,r] at odd ⊢
  have both (i : Nat) (hi : i ∈ U) : D i a = !D i b := by
    have mem := p.mem_iff.mp hi
    simp at mem
    rcases mem with rfl|rfl|mem
    · simp [da.2,dab]
    · simp [db.2,dba]
    rw [vb i mem,sym i hi a ha,f.cols i mem a (by simp)]
    simp [dot,parity,da.2,dab,va i mem]
  refine ⟨fun i => D i b,⟨a,ha,dab⟩,⟨b,hb,db.2⟩,?_⟩
  intro i hi j hj
  have mem := p.mem_iff.mp hj
  simp at mem
  rcases mem with rfl|rfl|mem
  · simp [dab,both i hi]
  · simp [db.2]
  change D i j = (D i b == D j b)
  rw [vb j mem,f.cols j mem i (p.mem_iff.mp hi)]
  simp only [dot,parity,va j mem,both i hi]
  cases D i b <;> cases V j b <;> rfl

#print axioms proposition10
#print axioms low_rank
#print axioms one_clique
#print axioms two_cliques
end ABS.Character

namespace ABS.Character
open ABS.Structure
variable {X : List Nat} {A : Mat}

private theorem par_count (X : List Nat) (v : Vec) :
    parity X v = ((X.filter v).length % 2 == 1) := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    simp only [parity, ih, List.filter_cons]
    cases h : v i
    · simp
    simp only [↓reduceIte, List.length_cons]
    by_cases h : (X.filter v).length % 2 = 1
    · have h' : ((X.filter v).length + 1) % 2 = 0 := by omega
      simp [h,h']
    have h' : ((X.filter v).length + 1) % 2 = 1 := by omega
    simp [h',h]

private theorem regular_parity (nd : X.Nodup) (cy : Cycle X A)
    (i : Nat) (hi : i ∈ X) : parity X (A i) = A i i := by
  have d := cy.1 i hi
  rw [((List.perm_cons_erase hi).filter (off A i)).length_eq,List.filter_cons,
    show off A i i = false by simp [off], ite_eq_right (by decide : ¬ false = true)] at d
  have same : (X.erase i).filter (off A i) = (X.erase i).filter (A i) := by
    apply List.filter_congr
    intro j hj
    have ne : i ≠ j := by intro e; subst j; exact nd.not_mem_erase hj
    simp [off,ne]
  rw [same] at d
  rw [par_count, ((List.perm_cons_erase hi).filter (A i)).length_eq,List.filter_cons]
  cases h : A i i <;> simp [d]

private theorem support_parity (X : List Nat) (u v : Vec) :
    parity X (fun i => u i ^^ v i) = (parity X u ^^ parity X v) := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    rw [parity,ih,parity,parity]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]

/-- Lemma 9 for arbitrary support of size at least two. Oddness is forced
    by preservation of the vertex degrees. -/
theorem lemma9 (nd : X.Nodup) (sy : Sym X A) (cy : Cycle X A)
    (v : Vec) (size : 2 ≤ (X.filter v).length) :
    Cycle X (flipSet A v) ↔ X.length = 5 ∧ ∀ i ∈ X, v i = true := by
  constructor
  · intro b
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (by omega : 0 < (X.filter v).length)
    obtain ⟨hi,vi⟩ := List.mem_filter.mp hi
    have odd : parity X v = true := by
      have h := regular_parity nd b _ hi
      have e : flipSet A v i = (fun j => A i j ^^ v j) := by
        funext j
        simp [flipSet,vi]
      rw [e,support_parity,regular_parity nd cy i hi] at h
      cases a : A i i <;> cases p : parity X v <;> simp [a,p,vi] at h ⊢
    exact ((cycle_flip_iff nd sy v odd cy).mp b).resolve_left (by omega)
  rintro ⟨five,all⟩
  exact five_complement nd cy.1 five v all
#print axioms lemma9
end ABS.Character
