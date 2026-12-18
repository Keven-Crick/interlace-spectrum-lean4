module
public import InterlaceConjecture.Equality
public import InterlaceConjecture.AttainSpectrum
@[expose] public section
namespace ABS.Realize
open Rank

/-- In the padded construction the first n−r+1 vertices are true twins. -/
private theorem twins (n r i j : Nat) (hi : i ≤ n-r) (hj : j ≤ n-r) (le : r ≤ n) :
    graph (key n r) i = graph (key n r) j := by
  have const (a : Nat) (ha : a ≤ n-r) : key n r a = (r%2 == 0) := by
    unfold key
    rw [Nat.min_eq_right (by omega : r ≤ n-a)]
  funext a
  by_cases h : a ≤ n-r
  · simp only [graph,const i hi,const j hj,const a h]
    split <;> split <;> rfl
  simp [graph,show i ≤ a by omega,show j ≤ a by omega,const i hi,const j hj]

private theorem upper_rank {n r : Nat} (pos : 1 ≤ r) (le : r ≤ n) {X Y : List Nat} {E V : Mat}
    (p : (List.range n).Perm (X++Y)) (f : Frame X Y (graph (key n r)) E V) :
    X.length ≤ r := by
  have nx := (List.nodup_append.mp (List.nodup_range.perm p)).1
  have lt (i : Nat) (hi : i ∈ X) : i < n :=
    List.mem_range.mp (p.mem_iff.mpr (List.mem_append_left Y hi))
  let index := fun i : Nat => i - (n-r)
  have nd : (X.map index).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have a := List.getElem_mem (l:=X) (n:=i) hi
    have b := List.getElem_mem (l:=X) (n:=j) hj
    have ne : X[i] ≠ X[j] := List.pairwise_iff_getElem.mp nx i j hi hj ij
    intro h
    change X[i] - (n-r) = X[j] - (n-r) at h
    have eq := twins n r X[i] X[j] (by omega) (by omega) le
    have offdiag := f.inv X[i] a X[j] b
    rw [←eq,f.inv X[i] a X[i] a] at offdiag
    simp [beq_eq_false_iff_ne.mpr ne] at offdiag
  have sub : X.map index ⊆ List.range r := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := lt j hj
    apply List.mem_range.mpr
    unfold index
    omega
  simpa using nd.length_le_of_subset sub

/-- The rank as well as the count is prescribed for the circle witnesses. -/
theorem fixed_rank (r n : Nat) (pos : 1 ≤ r) (le : r ≤ n) :
    ∃ U : List Nat, ∃ D : Mat, U.Nodup ∧ U.length = n ∧ Sym U D ∧ UnitDiag U D ∧
      Circle U D ∧ rank U D = r ∧ LowDegree U D ∧ q U D = 2^(n-r)*jac r := by
  let U := List.range n
  let D := graph (key n r)
  have sy : Sym U D := by
    intro i _ j _
    unfold D graph
    rcases Nat.lt_trichotomy i j with h|rfl|h
    · simp [Nat.le_of_lt h,Nat.not_le.mpr h]
    · rfl
    simp [Nat.le_of_lt h,Nat.not_le.mpr h]
  have di : UnitDiag U D := by
    intro i _
    cases h : key n r i <;> simp [D,graph,h]
  have atU : q U D = 2^(n-r)*jac r := by
    have hp := padded n r (n-r) 0 (by omega) pos
    rw [show r+(n-r)=n by omega,←List.range_eq_range',←count_score] at hp
    exact hp
  have nd : U.Nodup := List.nodup_range
  have len : U.length = n := List.length_range
  have nu : 1 ≤ U.length := by omega
  obtain ⟨X,Y,E,V,p,f⟩ := frame_exists U nd D sy di
  have sizes := p.length_eq
  rw [List.length_append] at sizes
  have rx := upper_rank pos le p f
  have px := Average.positive nu p f
  have small : 2^n ≤ 3*q U D + 2^(n-r) ∧ 3*q U D ≤ 2^n + 2^(n-r) := by
    have j := jac_eq r pos
    have ll := Nat.mul_le_mul_left (2^(n-r)) (show 2^r ≤ 3*jac r + 1 by omega)
    have rr := Nat.mul_le_mul_left (2^(n-r)) (show 3*jac r ≤ 2^r + 1 by omega)
    rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add,Nat.sub_add_cancel le,Nat.mul_left_comm _ 3,←atU] at ll rr
    exact ⟨ll,rr⟩
  have eq : X.length = r := by
    by_cases h : X.length = r
    · exact h
    have lt : 2^(n-r) < 2^Y.length := Nat.pow_lt_pow_right (by decide) (by omega)
    have j := jac_eq _ px
    have jp : 2 ≤ 2^X.length := Nat.pow_le_pow_right (by decide : 0 < 2) px
    rcases dichotomy nd nu sy p f with low|⟨atX,_⟩
    · have bad := Nat.mul_le_mul_left (2^Y.length) (show 3*(jac X.length-1)+1 ≤ 2^X.length by omega)
      rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add,show Y.length+X.length=n by omega,
        Nat.mul_left_comm _ 3] at bad
      omega
    have t := congrArg (fun a => 2^Y.length * a) j
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,←Nat.pow_add,show Y.length+X.length=n by omega,
        Nat.mul_left_comm _ 3,←atX] at t
    rcases (show X.length%2=0 ∨ X.length%2=1 by omega) with e|e <;>
      simp only [e,Nat.mul_zero,Nat.mul_one,Nat.mul_two] at t <;> omega
  refine ⟨U,D,nd,len,sy,di,circle_graph _ _,(frame_rank nd sy p f).trans eq,?_,atU⟩
  apply (lemma5 nd nu sy di p f).2.mp
  rw [atU,eq,show Y.length = n-r by omega]

#print axioms fixed_rank
end ABS.Realize
