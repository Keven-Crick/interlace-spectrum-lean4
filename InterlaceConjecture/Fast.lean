module
public import Init
@[expose] public section
namespace ABS.Finite
abbrev Rows := List Nat

def Simple (g : Rows) (n : Nat) : Prop :=
  g.length = n ∧ ∀ i j : Fin n,
    ((g[i.val]?.getD 0).testBit j.val = (g[j.val]?.getD 0).testBit i.val) ∧
    (g[i.val]?.getD 0).testBit i.val = false

instance (g : Rows) (n : Nat) : Decidable (Simple g n) := by
  unfold Simple; infer_instance


def c5 : Rows := [18,5,10,20,9]

def closed (g : Rows) (i j : Fin 5) := (i == j) || (g[i.val]?.getD 0).testBit j.val

/-- Includes every clique replacement of any graph on at most four vertices. -/
def FactorsThroughFour (g : Rows) : Prop :=
  ∃ (f : Fin 5 → Fin 4) (B : Fin 4 → Fin 4 → Bool),
    ∀ i j, closed g i j = B (f i) (f j)

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

theorem c5_data :
    Simple c5 5 ∧
    (∀ i j : Fin 5, (c5[i.val]?.getD 0).testBit j.val =
       (((i.val+1)%5 == j.val) || ((j.val+1)%5 == i.val))) := by decide +kernel

theorem c5_polynomial (x : Int) :
    11 + 16 * (x-1) + 5 * (x-1)^2 = 6*x + 5*x^2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

theorem c5_obstruction : ¬ FactorsThroughFour c5 := by
  rintro ⟨f,B,h⟩
  have sep : ∀ i j : Fin 5, i ≠ j → ∃ k, closed c5 i k ≠ closed c5 j k := by decide
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j eq
    apply Classical.byContradiction
    intro no
    obtain ⟨k,ne⟩ := sep i j no
    exact ne (by rw [h,h,eq])
  have nd : ((List.finRange 5).map f).Nodup :=
    (List.nodup_finRange _).map f (fun i j h e => h (inj i j e))
  have le := nd.length_le_of_subset (show ((List.finRange 5).map f) ⊆ List.finRange 4 from
    fun _ _ => List.mem_finRange _)
  simp at le

#print axioms c5_data
#print axioms c5_polynomial
#print axioms c5_obstruction
end ABS.Finite
