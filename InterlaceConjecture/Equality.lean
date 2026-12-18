module
public import InterlaceConjecture.Spectrum
public import InterlaceConjecture.Degree
public import InterlaceConjecture.RankPoly
public import InterlaceConjecture.Character
public import InterlaceConjecture.Slices
@[expose] public section
namespace ABS
open Rank Average
variable {U X Y : List Nat} {D E : Mat} {V : Nat → Vec}

/-- The largest exponent in the principal nullity expansion is at most two. -/
def LowDegree (U : List Nat) (D : Mat) : Prop :=
  ∀ z : Vec, ¬ KSize (U.filter z) (off D) 5

theorem low_iff (U : List Nat) (D : Mat) (nd : U.Nodup) :
    LowDegree U D ↔ ∀ z, nullity (U.filter z) (off D) ≤ 2 := by
  unfold LowDegree
  exact forall_congr' (fun z => (nullity_le_two _ _ (List.filter_sublist.nodup nd)).symm)

theorem high_criterion (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V)
    (hi : 2^Y.length * (jac X.length-1) < q U D) :
    ∀ z, N X (aux Y E V z) = jac X.length := by
  rcases dichotomy nd pos sym p f with lo|h
  · exact False.elim (Nat.not_le_of_gt hi lo)
  exact h.2.2
theorem all_terms (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (diag : UnitDiag U D) (p : U.Perm (X++Y)) (f : Frame X Y D E V) :
    LowDegree U D ↔ ∀ z, N X (aux Y E V z) = jac X.length := by
  have nx := (List.nodup_append.mp (nd.perm p)).1
  have h (z) := valid Y f.symm f.even f.odd z
  have ee (z) := Degree.equality X _ nx (h z).1 (h z).2 (positive pos p f)
  constructor
  · intro low z
    apply (ee z).mpr
    intro t large
    apply low (Sum.join X t z)
    rw [kernel_iff nd sym diag p f]
    rw [size_congr (B:=diagAdd (aux Y E V z) t) _]
    · exact large
    intro i hi j _
    have eq : aux Y E V (Sum.join X t z) i j = aux Y E V z i j := by
      unfold aux
      apply congrArg (fun a => E i j ^^ a)
      apply Sum.congrP
      intro k hk
      have no : k ∉ X := fun h => (List.nodup_append.mp (nd.perm p)).2.2 k h k hk rfl
      simp [Sum.join,no]
    simp [diagAdd,eq,Sum.join,hi]
  intro h z
  rw [kernel_iff nd sym diag p f]
  exact (ee z).mp (h z) z

theorem lemma5 (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (diag : UnitDiag U D) (p : U.Perm (X++Y)) (f : Frame X Y D E V) :
    q U D ≤ 2^Y.length * jac X.length ∧
    (q U D = 2^Y.length * jac X.length ↔ LowDegree U D) := by
  refine ⟨extrema nd pos sym p f,?_⟩
  rw [all_terms nd pos sym diag p f]
  constructor
  · intro eq
    apply high_criterion nd pos sym p f
    rw [eq]
    have t := terms nd pos p f (fun _ => false)
    have gt : 1 ≤ jac X.length := by omega
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  intro all
  rw [lemma6 nd sym p f]
  simp only [all,Sum.const]

theorem theorem4 (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (diag : UnitDiag U D) :
    (LowDegree U D → q U D = 2^(U.length-rank U D) * jac (rank U D)) ∧
    (¬LowDegree U D → q U D ≤ 2^(U.length-rank U D) * (jac (rank U D)-1)) := by
  obtain ⟨X,Y,E,V,p,f⟩ := frame_exists U nd D sym diag
  have len := p.length_eq
  rw [List.length_append] at len
  rw [frame_rank nd sym p f,show U.length-X.length=Y.length by omega]
  refine ⟨(lemma5 nd pos sym diag p f).2.mpr,?_⟩
  intro bad
  exact Nat.le_of_not_gt (fun h =>
    bad ((all_terms nd pos sym diag p f).mpr (high_criterion nd pos sym p f h)))
theorem corollary3 (circle : Bool) (n k : Nat) (pos : 1 ≤ n) (pk : 1 ≤ k) :
    Slices.Top circle n k ↔ 2*k-1 ≤ n :=
  Slices.corollary3 (@above) circle n k pos pk

#print axioms low_iff
#print axioms lemma5
#print axioms theorem4
#print axioms corollary3
end ABS
