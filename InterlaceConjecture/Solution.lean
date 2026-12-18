module
public import InterlaceConjecture.AttainFloor
public import InterlaceConjecture.FixedRank
public import InterlaceConjecture.Bonus
public import InterlaceConjecture.FiniteChecks

@[expose] public section
namespace ABS

/-- One statement of record for the spectrum, stabilization and rank bound,
    the structural and algebraic steps, the five-cycle and the lower tail. -/
theorem interlace :
    (∀ (n a : Nat) (circle : Bool), 1 ≤ n →
      ((Realized n a circle ∧ 2^n < 3*a) ↔
        ∃ r, 1 ≤ r ∧ r ≤ n ∧ r%2=1 ∧ 3*a = 2^n + 2^(n-r))) ∧
    (∀ (circle : Bool) (n k : Nat), 1 ≤ n → 1 ≤ k →
      (Slices.Top circle n k ↔ 2*k-1 ≤ n)) ∧
    (∀ r n : Nat, 1 ≤ r → r ≤ n →
      ∃ U : List Nat, ∃ D : Mat, U.Nodup ∧ U.length = n ∧ Sym U D ∧ UnitDiag U D ∧
        Realize.Circle U D ∧ Rank.rank U D = r ∧ LowDegree U D ∧ q U D = 2^(n-r)*jac r) ∧
    (∀ (U : List Nat) (D : Mat), U.Nodup → 1 ≤ U.length → Sym U D → UnitDiag U D →
      (LowDegree U D ↔ ∀ z, Rank.nullity (U.filter z) (off D) ≤ 2) ∧
      (2 ≤ U.length → (q U D = 2^U.length / 3 ↔
        LowDegree U D ∧ Rank.rank U D = 2*(U.length/2))) ∧
      Rank.qAt U D 0 = q U D ∧ Rank.qAt U D 1 = 2^U.length ∧
      (∀ z, Free U D z ↔ Regular (U.filter z) (off D)) ∧
      (∃ X Y : List Nat, ∃ E : Mat, ∃ V : Nat → Vec, U.Perm (X ++ Y) ∧ Frame X Y D E V) ∧
      ∀ (X Y : List Nat) (E : Mat) (V : Nat → Vec), U.Perm (X++Y) → Frame X Y D E V →
        Rank.rank U D = X.length ∧
        (∀ t, Rank.qAt U D t = tally Y (fun y => Rank.FAt X (Rank.aux Y E V y) t)) ∧
        (∀ z k, Rank.KSize (U.filter z) (off D) k ↔
          Rank.KSize X (diagAdd (Rank.aux Y E V z) z) k) ∧
        (∀ z, Even X (Rank.aux Y E V z)) ∧
        q U D = tally Y (fun y => N X (Rank.aux Y E V y)) ∧
        q U D ≤ 2^Y.length * jac X.length ∧
        (q U D = 2^Y.length * jac X.length ↔ LowDegree U D) ∧
        (¬LowDegree U D → q U D ≤ 2^Y.length * (jac X.length-1)) ∧
        (2^U.length < 3*q U D →
          X.length % 2 = 1 ∧ 3*q U D = 2^U.length + 2^Y.length) ∧
        (X.length ≤ 2 → q U D = 2^Y.length * jac X.length) ∧
        (X.length = 1 → ∀ i ∈ U, ∀ j ∈ U, D i j = true) ∧
        (X.length = 2 → ∃ c : Vec, (∃ i ∈ U, c i = false) ∧ (∃ j ∈ U, c j = true) ∧
          ∀ i ∈ U, ∀ j ∈ U, D i j = (c i == c j)) ∧
        (3 ≤ X.length → (q U D = 2^Y.length * jac X.length ↔
          Structure.Cycle X E ∧ ∀ j ∈ Y, Pairs.Allowed X (V j)))) ∧
    (∀ (X : List Nat) (A : Mat), X.Nodup → Sym X A → Even X A → 1 ≤ X.length →
      (N X A ≤ jac X.length ∧ N X A % 2 = 1) ∧
      (3 ≤ X.length → (N X A = jac X.length ↔ Structure.Cycle X A))) ∧
    (∀ (X : List Nat) (A : Mat), X.Nodup → Sym X A → Structure.Cycle X A →
      ∀ v : Vec, 2 ≤ (X.filter v).length →
       (Structure.Cycle X (flipSet A v) ↔ X.length = 5 ∧ ∀ i ∈ X, v i = true)) ∧
    (Finite.Simple Finite.c5 5 ∧
      (∀ i j : Fin 5, (Finite.c5[i.val]?.getD 0).testBit j.val =
       (((i.val+1)%5 == j.val) || ((j.val+1)%5 == i.val)))) ∧
    (∀ t : Nat, Rank.qAt (List.range 5) (Finite.mat Finite.c5) t = 11 + 16*t + 5*t^2) ∧
    (∀ x : Int, 11 + 16*(x-1) + 5*(x-1)^2 = 6*x + 5*x^2) ∧
    (¬ Finite.FactorsThroughFour Finite.c5) ∧
    (∀ n m : Nat, 2 ≤ n → n ≤ 7 → 1 ≤ m → 3*m < 2^n →
        Realized n m false) ∧
    (∀ n : Nat, 2 ≤ n → Realized n (2^n/3) true ∧ 3*(2^n/3) < 2^n) ∧
    (∀ n : Nat, 8 ≤ n → Gap.FirstHole n) ∧
    (∀ n : Nat, 8 ≤ n → jac n - 2 = 2^n/3 - (2 - n%2)) ∧
    (∀ n : Nat, 8 ≤ n → n%2=1 → Realized n (jac n - 3) true) ∧
    (∀ n m : Nat, 1 ≤ n →
      (((∃ k : Vec, q (List.range n) (Realize.graph k) = m) ∧ 3*m < 2^n) ↔
        ∃ r, 1 ≤ r ∧ r ≤ n ∧ r%2=0 ∧ 3*m + 2^(n-r) = 2^n)) := by
  refine ⟨theorem2,corollary3,Realize.fixed_rank,?_,?_,?_,Finite.c5_data,Finite.cycle_eval,Finite.c5_polynomial,
    Finite.c5_obstruction, @Finite.initial_segment, fun n hn => (Slices.corollary12 true n hn).1,
    Gap.first_hole, Gap.hole_index, Gap.below_hole_odd, Realize.binary_below⟩
  · intro U D nd pos sy di
    refine ⟨low_iff U D nd, fun h => Slices.corollary12_cases nd h sy di,
      Rank.qAt_one nd di, Rank.qAt_two _ _,fun z => Rank.principal_iff U D z nd di,Rank.frame_exists U nd D sy di,?_⟩
    intro X Y E V p f
    have l5 := lemma5 nd pos sy di p f
    refine ⟨Rank.frame_rank nd sy p f,Rank.polynomial nd sy di p f,Rank.kernel_iff nd sy di p f,fun z => (Average.valid Y f.symm f.even f.odd z).2,
      Average.lemma6 nd sy p f,l5.1,l5.2,?_,rank_spectrum nd pos sy p f,
      Character.low_rank nd pos sy p f, Character.one_clique sy p f, Character.two_cliques nd sy p f,
      Character.proposition10 nd pos sy p f⟩
    intro bad
    rcases dichotomy nd pos sy p f with h|h
    · exact h
    exact False.elim (bad (l5.2.mp h.1))
  · intro X A nd sy ev pos
    exact ⟨Diag.upper X A nd sy ev pos,Structure.cycle_iff nd sy ev⟩
  · intro X A nd sy cy v hv
    exact Character.lemma9 nd sy cy v hv

#print axioms interlace
end ABS
