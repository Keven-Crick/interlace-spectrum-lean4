module
public import InterlaceConjecture.Fast
public import InterlaceConjecture.Spectrum
public import InterlaceConjecture.RankPoly
@[expose] public section
namespace ABS.Finite
open Rank

/-- Closed adjacency for a graph encoded by its open-neighborhood masks. -/
def mat (g : Rows) : Mat := fun i j => (i == j) || (g[i]?.getD 0).testBit j

def vectors : List Nat → List Vec
| [] => [fun _ => false]
| i :: X => ((vectors X).map (fun x => upd x i false)) ++ ((vectors X).map (fun x => upd x i true))

private theorem table (X : List Nat) (nd : X.Nodup) :
    let T := vectors X
    (T.map (fun x => X.map x)).Nodup ∧
      (∀ v : Vec, X.map v ∈ T.map (fun x => X.map x)) ∧ T.length = 2^X.length := by
  induction X with
  | nil => simp [vectors]
  | cons i X ih =>
    obtain ⟨h,nd'⟩ := List.nodup_cons.mp nd
    let T := vectors X
    obtain ⟨nt,all,len⟩ := ih nd'
    let key := fun x : Vec => X.map x
    let side := fun b => T.map (fun x => upd x i b)
    have side_map (b : Bool) :
        (side b).map (fun x => (i::X).map x) = (T.map key).map (List.cons b) := by
      unfold side
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, List.map_cons, key]
      congr 1
      · simp [upd]
      apply List.map_congr_left
      intro j hj
      have ne : j ≠ i := by intro e; subst j; contradiction
      simp [upd,ne]
    have side_nd (b : Bool) : ((T.map key).map (List.cons b)).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp (fun neq eq => neq (List.cons.inj eq).2) nt)
    change ((side false ++ side true).map (fun w => (i::X).map w)).Nodup ∧ (∀ v : Vec, (i::X).map v ∈ (side false ++ side true).map (fun w => (i::X).map w)) ∧ (side false ++ side true).length = 2^(i::X).length
    refine ⟨?_,?_,?_⟩
    · rw [List.map_append,side_map,side_map]
      apply List.nodup_append.mpr
      refine ⟨side_nd false,side_nd true,?_⟩
      intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp
    · intro v
      rw [List.map_append,side_map,side_map,List.map_cons]
      apply List.mem_append.mpr
      cases v i
      · exact Or.inl (List.mem_map.mpr ⟨_,all v,rfl⟩)
      exact Or.inr (List.mem_map.mpr ⟨_,all v,rfl⟩)
    simp [side, T, len,Nat.pow_succ,Nat.mul_two]


def mask : List Nat → Nat
| [] => 0
| i :: X => 2^i ||| mask X
/-- One row sum per coefficient vector, including multiplicities. -/
def sums (g : Rows) : List Nat → List Nat
| [] => [0]
| i :: X => let ys := sums g X; ys ++ ys.map (fun s => (g[i]?.getD 0) ^^^ s)
/-- Restrict the row sums to X. Count the ones vanishing on X. -/
def cnt (g : Rows) (X : List Nat) := ((sums g X).filter fun s => s &&& mask X == 0).length
/-- Subsets in the same recursive order as the Boolean cube. -/
def subsets : List Nat → List (List Nat)
| [] => [[]]
| i :: X => let ys := subsets X; ys ++ ys.map (List.cons i)
def regularCount (g : Rows) := ((subsets (List.range g.length)).filter fun X => cnt g X == 1).length

private def word (g : Rows) (w : Vec) : List Nat → Nat
  | [] => 0
  | i :: X => if w i then (g[i]?.getD 0) ^^^ word g w X else word g w X

private theorem word_eq (g : Rows) (i : Nat) (b : Bool) (X : List Nat)
    (h : i ∉ X) (w : Vec) : word g (upd w i b) X = word g w X := by
  induction X with
  | nil => rfl
  | cons j X ih =>
    simp only [List.mem_cons,not_or] at h
    rw [word, word, ih h.2, show upd w i b j = w j by simp [upd,Ne.symm h.1]]

private theorem sums_eq (g : Rows) (X : List Nat) (nd : X.Nodup) :
    sums g X = (vectors X).map (fun w => word g w X) := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    simp only [sums,vectors,List.map_append,List.map_map,ih n,Function.comp_def]
    congr 1 <;> apply List.map_congr_left <;> intro w _ <;>
      simp only [word,word_eq g i _ X h] <;> simp [upd]

private theorem mask_ok (X : List Nat) (j : Nat) : (mask X).testBit j = true ↔ j ∈ X := by
  induction X with
  | nil => simp [mask]
  | cons i X ih => simp [mask,Nat.testBit_or,Nat.testBit_two_pow,ih]; grind

private theorem masked {a : Nat} (X : List Nat) :
    a &&& mask X = 0 ↔ ∀ j ∈ X, a.testBit j = false := by
  constructor
  · intro h j hj
    have := congrArg (fun x : Nat => x.testBit j) h
    simpa [Nat.testBit_and,(mask_ok X j).mpr hj] using this
  intro h
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j ∈ X
  · simp [Nat.testBit_and,h j hj]
  simp [Nat.testBit_and,Bool.eq_false_iff.mpr (mt (mask_ok X j).mp hj)]

private theorem word_bit (g : Rows) (X : List Nat) (w : Vec) (j : Nat) :
    (word g w X).testBit j = dot X (fun i => (g[i]?.getD 0).testBit j) w := by
  unfold dot
  induction X with
  | nil => simp [word,parity]
  | cons i X ih =>
    cases h : w i <;> simp [word,parity,h,Nat.testBit_xor,ih]

theorem ok {g : Rows} {n : Nat} (sg : Simple g n) :
    Sym (List.range n) (mat g) ∧ UnitDiag (List.range n) (mat g) := by
  refine ⟨?_,fun i _ => by simp [mat]⟩
  intro i hi j hj
  have eq := (sg.2 ⟨i,List.mem_range.mp hi⟩ ⟨j,List.mem_range.mp hj⟩).1
  by_cases e : i = j
  · subst j; rfl
  simp [mat, eq, beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr (Ne.symm e)]

theorem count_eq {g : Rows} {n : Nat} (sg : Simple g n) (X : List Nat) (nd : X.Nodup)
    (sub : X ⊆ List.range n) : cnt g X = card X (off (mat g)) := by
  let P := fun w => word g w X &&& mask X == 0
  let K := (vectors X).filter P
  have test (w : Vec) : P w = true ↔ ∀ j ∈ X, dot X (off (mat g) j) w = false := by
    unfold P
    rw [beq_iff_eq,masked]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [word_bit]
    suffices dot X (fun i => (g[i]?.getD 0).testBit j) w = dot X (off (mat g) j) w by rw [this]
    apply Sum.congrP
    intro i hi
    obtain ⟨e,d⟩ := sg.2 ⟨i,List.mem_range.mp (sub hi)⟩ ⟨j,List.mem_range.mp (sub hj)⟩
    by_cases eq : j = i
    · subst j; simp [off, d]
    simp [mat,off,bne,beq_eq_false_iff_ne.mpr eq,e]
  have size : cnt g X = K.length := by
    rw [cnt,sums_eq _ _ nd,List.filter_map,List.length_map]
    rfl
  rw [size]
  obtain ⟨nt,all,_⟩ := table X nd
  apply Nat.le_antisymm
  · apply (size_iff _ _ _).mp
    exact ⟨K,rfl,((List.filter_sublist (p:=P) (l:=vectors X)).map _).nodup nt,
      fun w hw => (test w).mp (List.mem_filter.mp hw).2⟩
  obtain ⟨l,len,nl,hl⟩ := (size_iff X (off (mat g)) (card X (off (mat g)))).mpr (Nat.le_refl _)
  have sub' : l.map (fun w => X.map w) ⊆ K.map (fun w => X.map w) := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (all w)
    refine List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,(test x).mpr ?_⟩,e⟩
    intro j hj
    refine Eq.trans ?_ (hl w hw j hj)
    exact Sum.congrP fun i hi => by rw [List.map_eq_map_iff.mp e i hi]
  simpa only [List.length_map,len] using nl.length_le_of_subset sub'

private theorem sum_add (L : List (List Nat)) (f h : List Nat → Nat) :
    (L.map (fun x => f x + h x)).sum = (L.map f).sum + (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem expand (U : List Nat) (nd : U.Nodup) (f : List Nat → Nat) :
    tally U (fun z => f (U.filter z)) = ((subsets U).map f).sum := by
  induction U generalizing f with
  | nil => simp [tally,subsets]
  | cons i X ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    have e (z : Vec) (b : Bool) : X.filter (upd z i b) = X.filter z := by
      apply List.filter_congr
      intro j hj
      have ne : j ≠ i := by intro a; subst j; contradiction
      simp [upd,ne]
    have a (z : Vec) (b : Bool) : upd z i b i = b := by simp [upd]
    rw [tally,subsets]
    simp only [List.filter_cons,a,e,ite_true,Bool.false_eq_true,ite_false,
      List.map_append,List.map_map,List.sum_append]
    exact (ih n (fun L => f L + f (i::L))).trans (sum_add _ f (f ∘ List.cons i))

theorem eval_eq {g : Rows} {n : Nat} (sg : Simple g n) (t : Nat) :
    qAt (List.range n) (mat g) t =
      ((subsets (List.range n)).map (fun X => t ^ Nat.log2 (cnt g X))).sum := by
  rw [← expand _ List.nodup_range (fun X => t ^ Nat.log2 (cnt g X)), qAt]
  congr 1
  funext z
  rw [count_eq sg _ (List.filter_sublist.nodup List.nodup_range) List.filter_sublist.subset]
  rfl

private theorem zero_eval (g : Rows) (L : List (List Nat)) (p : ∀ X ∈ L, 0 < cnt g X) :
    (L.map (fun X => 0 ^ Nat.log2 (cnt g X))).sum = (L.filter (fun X => cnt g X == 1)).length := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    have pos := p X (by simp)
    rw [List.map_cons,List.sum_cons,ih (fun Y h => p Y (by simp [h])),List.filter_cons]
    by_cases e : cnt g X = 1
    · simp [e,Nat.add_comm]
    have h : 0 < Nat.log2 (cnt g X) := by
      rw [show 0 < Nat.log2 (cnt g X) ↔ 1 ≤ Nat.log2 (cnt g X) by omega,
         Nat.le_log2 (Nat.ne_of_gt pos)]
      omega
    simp [beq_eq_false_iff_ne.mpr e,Nat.zero_pow h]

private theorem member_sub {U X : List Nat} (h : X ∈ subsets U) : X.Sublist U := by
  induction U generalizing X with
  | nil => simp [subsets] at h; subst X; simp
  | cons i U ih =>
    rw [subsets] at h
    rcases List.mem_append.mp h with h|h
    · exact (ih h).cons i
    obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp h
    exact (ih hy).cons_cons i

theorem regularCount_eq {g : Rows} {n : Nat} (sg : Simple g n) :
    q (List.range n) (mat g) = regularCount g := by
  rw [← qAt_one List.nodup_range (ok sg).2,eval_eq sg,regularCount,sg.1]
  apply zero_eval
  intro X h
  have sub := member_sub h
  rw [count_eq sg _ (sub.nodup List.nodup_range) sub.subset]
  exact card_pos _ _

theorem realize {g : Rows} {n m : Nat} (sg : Simple g n) (h : regularCount g = m) : Realized n m false :=
  ⟨List.range n, mat g, List.nodup_range, List.length_range, (ok sg).1, (ok sg).2,
    fun h => by contradiction, (regularCount_eq sg).trans h⟩

set_option maxHeartbeats 600000 in
/-- Coefficients in the principal-nullity expansion, proved directly
    for the same polynomial and graph encoding as the general theorem. -/
theorem cycle_eval (t : Nat) :
    qAt (List.range 5) (mat c5) t = 11 + 16*t + 5*t^2 := by
  rw [eval_eq c5_data.1]
  have h : (subsets (List.range 5)).map (fun X => Nat.log2 (cnt c5 X)) =
    [0, 1, 1, 0, 1, 2, 0, 1, 1, 2, 2, 1, 0, 1, 1, 0, 1, 0, 2, 1, 2, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1] := by decide +kernel
  have e := congrArg (fun L : List Nat => (L.map (fun d => t^d)).sum) h
  simp only [List.map_map,Function.comp_def] at e
  rw [e]
  clear e h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.pow_zero,Nat.pow_one]
  omega

#print axioms count_eq
#print axioms regularCount_eq
#print axioms cycle_eval
end ABS.Finite
