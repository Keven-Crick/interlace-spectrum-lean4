module
public import InterlaceConjecture.Bridge
@[expose] public section
namespace ABS.Finite

/- Each group is a separate kernel reduction to bound peak memory.
   Row i of the witness list realizes i + 1. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def examples2 : List Rows := [
  [0, 0]
]

private theorem batch2_0 (i : Fin 1) :
    Simple (examples2[(i.val + 0)]?.getD []) 2 ∧
    regularCount (examples2[(i.val + 0)]?.getD []) = (i.val + 0) + 1 := by
  revert i
  decide +kernel

theorem witness2 (m : Nat) (pos : 1 ≤ m) (hi : 3*m < 2^2) :
    Realized 2 m false := by
  have bound : m ≤ 1 := by omega
  · obtain ⟨sg,eq⟩ := batch2_0 ⟨m-1,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-1+0+1=m
    omega
def examples3 : List Rows := [
  [0, 0, 0],
  [0, 4, 2]
]

private theorem batch3_0 (i : Fin 2) :
    Simple (examples3[(i.val + 0)]?.getD []) 3 ∧
    regularCount (examples3[(i.val + 0)]?.getD []) = (i.val + 0) + 1 := by
  revert i
  decide +kernel

theorem witness3 (m : Nat) (pos : 1 ≤ m) (hi : 3*m < 2^3) :
    Realized 3 m false := by
  have bound : m ≤ 2 := by omega
  · obtain ⟨sg,eq⟩ := batch3_0 ⟨m-1,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-1+0+1=m
    omega
def examples4 : List Rows := [
  [0, 0, 0, 0],
  [0, 0, 8, 4],
  [0, 8, 8, 6],
  [0, 12, 10, 6],
  [4, 8, 9, 6]
]

private theorem batch4_0 (i : Fin 5) :
    Simple (examples4[(i.val + 0)]?.getD []) 4 ∧
    regularCount (examples4[(i.val + 0)]?.getD []) = (i.val + 0) + 1 := by
  revert i
  decide +kernel

theorem witness4 (m : Nat) (pos : 1 ≤ m) (hi : 3*m < 2^4) :
    Realized 4 m false := by
  have bound : m ≤ 5 := by omega
  · obtain ⟨sg,eq⟩ := batch4_0 ⟨m-1,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-1+0+1=m
    omega
def examples5 : List Rows := [
  [0, 0, 0, 0, 0],
  [0, 0, 0, 16, 8],
  [0, 0, 16, 16, 12],
  [0, 0, 24, 20, 12],
  [0, 8, 16, 18, 12],
  [0, 16, 24, 20, 14],
  [8, 16, 16, 17, 14],
  [0, 28, 26, 22, 14],
  [8, 16, 24, 21, 14],
  [2, 17, 24, 20, 14]
]

private theorem batch5_0 (i : Fin 5) :
    Simple (examples5[(i.val + 0)]?.getD []) 5 ∧
    regularCount (examples5[(i.val + 0)]?.getD []) = (i.val + 0) + 1 := by
  revert i
  decide +kernel

private theorem batch5_5 (i : Fin 5) :
    Simple (examples5[(i.val + 5)]?.getD []) 5 ∧
    regularCount (examples5[(i.val + 5)]?.getD []) = (i.val + 5) + 1 := by
  revert i
  decide +kernel

theorem witness5 (m : Nat) (pos : 1 ≤ m) (hi : 3*m < 2^5) :
    Realized 5 m false := by
  have bound : m ≤ 10 := by omega
  by_cases h0 : m ≤ 5
  · obtain ⟨sg,eq⟩ := batch5_0 ⟨m-1,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-1+0+1=m
    omega
  · obtain ⟨sg,eq⟩ := batch5_5 ⟨m-6,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-6+5+1=m
    omega
def examples6 : List Rows := [
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 32, 16],
  [0, 0, 0, 32, 32, 24],
  [0, 0, 0, 48, 40, 24],
  [0, 0, 16, 32, 36, 24],
  [0, 0, 32, 48, 40, 28],
  [0, 16, 32, 32, 34, 28],
  [0, 0, 56, 52, 44, 28],
  [0, 16, 32, 48, 42, 28],
  [0, 4, 34, 48, 40, 28],
  [0, 12, 18, 34, 36, 24],
  [0, 32, 56, 52, 44, 30],
  [2, 33, 24, 36, 36, 26],
  [4, 32, 33, 48, 40, 30],
  [2, 33, 48, 48, 44, 30],
  [0, 60, 58, 54, 46, 30],
  [4, 40, 49, 50, 44, 30],
  [8, 48, 56, 53, 46, 30],
  [6, 17, 33, 48, 42, 28],
  [2, 33, 56, 52, 44, 30],
  [6, 41, 49, 50, 44, 30]
]

private theorem batch6_0 (i : Fin 5) :
    Simple (examples6[(i.val + 0)]?.getD []) 6 ∧
    regularCount (examples6[(i.val + 0)]?.getD []) = (i.val + 0) + 1 := by
  revert i
  decide +kernel

private theorem batch6_5 (i : Fin 5) :
    Simple (examples6[(i.val + 5)]?.getD []) 6 ∧
    regularCount (examples6[(i.val + 5)]?.getD []) = (i.val + 5) + 1 := by
  revert i
  decide +kernel

private theorem batch6_10 (i : Fin 5) :
    Simple (examples6[(i.val + 10)]?.getD []) 6 ∧
    regularCount (examples6[(i.val + 10)]?.getD []) = (i.val + 10) + 1 := by
  revert i
  decide +kernel

private theorem batch6_15 (i : Fin 5) :
    Simple (examples6[(i.val + 15)]?.getD []) 6 ∧
    regularCount (examples6[(i.val + 15)]?.getD []) = (i.val + 15) + 1 := by
  revert i
  decide +kernel

private theorem batch6_20 (i : Fin 1) :
    Simple (examples6[(i.val + 20)]?.getD []) 6 ∧
    regularCount (examples6[(i.val + 20)]?.getD []) = (i.val + 20) + 1 := by
  revert i
  decide +kernel

theorem witness6 (m : Nat) (pos : 1 ≤ m) (hi : 3*m < 2^6) :
    Realized 6 m false := by
  have bound : m ≤ 21 := by omega
  by_cases h0 : m ≤ 5
  · obtain ⟨sg,eq⟩ := batch6_0 ⟨m-1,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-1+0+1=m
    omega
  by_cases h5 : m ≤ 10
  · obtain ⟨sg,eq⟩ := batch6_5 ⟨m-6,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-6+5+1=m
    omega
  by_cases h10 : m ≤ 15
  · obtain ⟨sg,eq⟩ := batch6_10 ⟨m-11,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-11+10+1=m
    omega
  by_cases h15 : m ≤ 20
  · obtain ⟨sg,eq⟩ := batch6_15 ⟨m-16,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-16+15+1=m
    omega
  · obtain ⟨sg,eq⟩ := batch6_20 ⟨m-21,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-21+20+1=m
    omega
def examples7 : List Rows := [
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 64, 32],
  [0, 0, 0, 0, 64, 64, 48],
  [0, 0, 0, 0, 96, 80, 48],
  [0, 0, 0, 32, 64, 72, 48],
  [0, 0, 0, 64, 96, 80, 56],
  [0, 0, 32, 64, 64, 68, 56],
  [0, 0, 0, 112, 104, 88, 56],
  [0, 0, 32, 64, 96, 84, 56],
  [0, 0, 8, 68, 96, 80, 56],
  [0, 0, 24, 36, 68, 72, 48],
  [0, 0, 64, 112, 104, 88, 60],
  [0, 4, 66, 48, 72, 72, 52],
  [0, 8, 64, 66, 96, 80, 60],
  [0, 4, 66, 96, 96, 88, 60],
  [0, 0, 120, 116, 108, 92, 60],
  [0, 8, 80, 98, 100, 88, 60],
  [0, 16, 96, 112, 106, 92, 60],
  [0, 12, 34, 66, 96, 84, 56],
  [0, 4, 66, 112, 104, 88, 60],
  [0, 12, 82, 98, 100, 88, 60],
  [0, 12, 18, 98, 100, 88, 56],
  [2, 65, 88, 100, 100, 88, 62],
  [0, 64, 120, 116, 108, 92, 62],
  [2, 65, 24, 100, 100, 88, 58],
  [2, 5, 10, 68, 96, 80, 56],
  [2, 17, 40, 68, 98, 84, 56],
  [2, 9, 80, 98, 100, 88, 60],
  [4, 40, 97, 82, 104, 86, 60],
  [2, 17, 96, 112, 106, 92, 60],
  [4, 24, 41, 70, 98, 84, 56],
  [0, 124, 122, 118, 110, 94, 62],
  [12, 48, 81, 97, 102, 90, 60],
  [2, 21, 98, 112, 106, 92, 60],
  [6, 25, 97, 50, 74, 76, 52],
  [4, 68, 67, 112, 104, 88, 62],
  [10, 49, 88, 101, 102, 90, 60],
  [6, 13, 19, 98, 100, 88, 56],
  [6, 41, 81, 98, 100, 90, 60],
  [2, 65, 120, 116, 108, 92, 62],
  [14, 21, 67, 97, 98, 88, 60],
  [6, 37, 67, 112, 104, 90, 60]
]

private theorem batch7_0 (i : Fin 5) :
    Simple (examples7[(i.val + 0)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 0)]?.getD []) = (i.val + 0) + 1 := by
  revert i
  decide +kernel

private theorem batch7_5 (i : Fin 5) :
    Simple (examples7[(i.val + 5)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 5)]?.getD []) = (i.val + 5) + 1 := by
  revert i
  decide +kernel

private theorem batch7_10 (i : Fin 5) :
    Simple (examples7[(i.val + 10)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 10)]?.getD []) = (i.val + 10) + 1 := by
  revert i
  decide +kernel

private theorem batch7_15 (i : Fin 5) :
    Simple (examples7[(i.val + 15)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 15)]?.getD []) = (i.val + 15) + 1 := by
  revert i
  decide +kernel

private theorem batch7_20 (i : Fin 5) :
    Simple (examples7[(i.val + 20)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 20)]?.getD []) = (i.val + 20) + 1 := by
  revert i
  decide +kernel

private theorem batch7_25 (i : Fin 5) :
    Simple (examples7[(i.val + 25)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 25)]?.getD []) = (i.val + 25) + 1 := by
  revert i
  decide +kernel

private theorem batch7_30 (i : Fin 5) :
    Simple (examples7[(i.val + 30)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 30)]?.getD []) = (i.val + 30) + 1 := by
  revert i
  decide +kernel

private theorem batch7_35 (i : Fin 5) :
    Simple (examples7[(i.val + 35)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 35)]?.getD []) = (i.val + 35) + 1 := by
  revert i
  decide +kernel

private theorem batch7_40 (i : Fin 2) :
    Simple (examples7[(i.val + 40)]?.getD []) 7 ∧
    regularCount (examples7[(i.val + 40)]?.getD []) = (i.val + 40) + 1 := by
  revert i
  decide +kernel

theorem witness7 (m : Nat) (pos : 1 ≤ m) (hi : 3*m < 2^7) :
    Realized 7 m false := by
  have bound : m ≤ 42 := by omega
  by_cases h0 : m ≤ 5
  · obtain ⟨sg,eq⟩ := batch7_0 ⟨m-1,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-1+0+1=m
    omega
  by_cases h5 : m ≤ 10
  · obtain ⟨sg,eq⟩ := batch7_5 ⟨m-6,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-6+5+1=m
    omega
  by_cases h10 : m ≤ 15
  · obtain ⟨sg,eq⟩ := batch7_10 ⟨m-11,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-11+10+1=m
    omega
  by_cases h15 : m ≤ 20
  · obtain ⟨sg,eq⟩ := batch7_15 ⟨m-16,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-16+15+1=m
    omega
  by_cases h20 : m ≤ 25
  · obtain ⟨sg,eq⟩ := batch7_20 ⟨m-21,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-21+20+1=m
    omega
  by_cases h25 : m ≤ 30
  · obtain ⟨sg,eq⟩ := batch7_25 ⟨m-26,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-26+25+1=m
    omega
  by_cases h30 : m ≤ 35
  · obtain ⟨sg,eq⟩ := batch7_30 ⟨m-31,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-31+30+1=m
    omega
  by_cases h35 : m ≤ 40
  · obtain ⟨sg,eq⟩ := batch7_35 ⟨m-36,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-36+35+1=m
    omega
  · obtain ⟨sg,eq⟩ := batch7_40 ⟨m-41,by omega⟩
    refine realize sg (eq.trans ?_)
    change m-41+40+1=m
    omega

/-- All positive integers strictly below the threshold through order seven,
    using exactly the graph predicate of Theorem 2. -/
theorem initial_segment {n m : Nat} (lo : 2 ≤ n) (hi : n ≤ 7)
    (pos : 1 ≤ m) (mx : 3*m < 2^n) : Realized n m false := by
  have cases : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact witness2 m pos mx
  · exact witness3 m pos mx
  · exact witness4 m pos mx
  · exact witness5 m pos mx
  · exact witness6 m pos mx
  · exact witness7 m pos mx

#print axioms initial_segment
end ABS.Finite
