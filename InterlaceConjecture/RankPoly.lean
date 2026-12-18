module
public import InterlaceConjecture.Sums
public import InterlaceConjecture.Rank
@[expose] public section
namespace ABS.Rank
variable {X Y U : List Nat} {D E : Mat} {V : Nat → Vec}

/-- The binary nullity is log base two of the kernel cardinality. -/
noncomputable def nullity (X : List Nat) (A : Mat) := Nat.log2 (card X A)

/-- The vertex-nullity interlace polynomial at 1+t. -/
noncomputable def qAt (U : List Nat) (D : Mat) (t : Nat) :=
  tally U fun z => t ^ nullity (U.filter z) (off D)

/-- Nullity enumerator of diagonal completions. -/
noncomputable def FAt (X : List Nat) (A : Mat) (t : Nat) :=
  tally X fun x => t ^ nullity X (diagAdd A x)

private theorem zero (X : List Nat) (v : Vec) : dot X v (fun _ => false) = false := by
  induction X with
  | nil => rfl
  | cons _ _ ih => unfold dot at *; rw [parity,ih]; simp

theorem card_pos (X : List Nat) (A : Mat) : 0 < card X A := by
  apply (size_iff X A 1).mp
  refine ⟨[fun _ => false],rfl,by simp,?_⟩
  intro w hw i _
  rw [List.mem_singleton.mp hw]
  exact zero X (A i)

theorem card_one (X : List Nat) (A : Mat) : card X A = 1 ↔ Regular X A := by
  constructor
  · intro h w hw i hi
    by_cases e : w i = false
    · exact e
    have ne : X.map w ≠ X.map (fun _ => false) :=
      fun eq => e (List.map_eq_map_iff.mp eq i hi)
    have two : KSize X A 2 := by
      refine ⟨[w,fun _ => false],rfl,by simp [ne],?_⟩
      intro v hv j hj
      rcases List.mem_cons.mp hv with rfl|eq
      · exact hw j hj
      rw [List.mem_singleton.mp eq]
      exact zero X (A j)
    have := (size_iff X A 2).mp two
    omega
  intro reg
  obtain ⟨l,len,nd,all⟩ := (size_iff X A (card X A)).mpr (Nat.le_refl _)
  have sub : l.map (fun w => X.map w) ⊆ [X.map (fun _ => false)] := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact List.mem_singleton.mpr (List.map_congr_left (reg x (all x hx)))
  have h := nd.length_le_of_subset sub
  rw [List.length_map,len,List.length_singleton] at h
  exact Nat.le_antisymm h (card_pos X A)

theorem nullity_zero (X : List Nat) (A : Mat) : nullity X A = 0 ↔ Regular X A := by
  rw [nullity, Nat.log2_eq_iff (Nat.ne_of_gt (card_pos X A)),← card_one]
  simp only [Nat.pow_zero,Nat.zero_add,Nat.pow_one]
  omega

private theorem at_zero (X : List Nat) (A : Mat) :
    0 ^ nullity X A = bit (Regular X A) := by
  unfold bit
  split
  · rename_i h
    rw [(nullity_zero X A).mpr h,Nat.pow_zero]
  rename_i no
  exact Nat.zero_pow (Nat.pos_of_ne_zero (fun h => no ((nullity_zero X A).mp h)))

theorem qAt_one (nd : U.Nodup) (diag : UnitDiag U D) : qAt U D 0 = q U D := by
  unfold qAt q
  congr 1
  funext z
  rw [at_zero,principal_iff U D z nd diag]

theorem qAt_two (U : List Nat) (D : Mat) : qAt U D 1 = 2^U.length := by
  simp [qAt, Sum.const]

theorem FAt_zero (X : List Nat) (A : Mat) : FAt X A 0 = N X A := by
  simp only [FAt,N,at_zero]

theorem nullity_iff {k : Nat} (X : List Nat) (A : Mat) :
    k ≤ nullity X A ↔ KSize X A (2^k) := by
  rw [size_iff,nullity,Nat.le_log2 (Nat.ne_of_gt (card_pos X A))]

theorem card_eq {L M : List Nat} {A B : Mat} (h : ∀ k, KSize L A k ↔ KSize M B k) :
    card L A = card M B := by
  have le (k) : k ≤ card L A ↔ k ≤ card M B := by rw [← size_iff,← size_iff,h]
  exact Nat.le_antisymm ((le _).mp (Nat.le_refl _)) ((le _).mpr (Nat.le_refl _))

theorem size_congr {X : List Nat} {A B : Mat} (h : ∀ i ∈ X, ∀ j ∈ X, A i j = B i j) (k : Nat) :
    KSize X A k ↔ KSize X B k := by
  have eq (i : Nat) (hi : i ∈ X) (w : Vec) : dot X (A i) w = dot X (B i) w :=
    Sum.congrP fun j hj => by rw [h i hi j hj]
  unfold KSize
  simp +contextual only [eq]

theorem polynomial (nd : U.Nodup) (sym : Sym U D) (diag : UnitDiag U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) (t : Nat) :
    qAt U D t = tally Y (fun y => FAt X (aux Y E V y) t) := by
  obtain ⟨nx,_,dis⟩ := List.nodup_append.mp (nd.perm p)
  unfold qAt FAt
  rw [Sum.tperm p nd,Sum.split X Y nx]
  congr 1
  funext y
  congr 1
  funext x
  unfold nullity
  rw [card_eq (kernel_iff nd sym diag p f (Sum.join X x y))]
  apply congrArg (fun c => t ^ Nat.log2 c)
  apply card_eq
  intro k
  apply size_congr
  intro i hi j _
  have eq : aux Y E V (Sum.join X x y) i j = aux Y E V y i j := by
    unfold aux
    apply congrArg (fun a => E i j ^^ a)
    apply Sum.congrP
    intro a ha
    have no : a ∉ X := fun h => dis a h a ha rfl
    simp [Sum.join,no]
  simp [diagAdd,eq,Sum.join,hi]

#print axioms qAt_one
#print axioms qAt_two
#print axioms FAt_zero
#print axioms nullity_iff
#print axioms polynomial

theorem card_nullity (X : List Nat) (A : Mat) (nd : X.Nodup) :
    card X A = 2^(nullity X A) := by
  obtain ⟨n,h⟩ := card_power X A nd
  rw [nullity,h,Nat.log2_two_pow]

theorem nullity_le_two (X : List Nat) (A : Mat) (nd : X.Nodup) :
    nullity X A ≤ 2 ↔ ¬ KSize X A 5 := by
  rw [size_iff,card_nullity _ _ nd, ← Nat.pow_le_pow_iff_right (n:=nullity X A)
    (m:=2) (by decide : 1 < 2)]
  omega

/-- Dimension of the image of the closed adjacency matrix. -/
noncomputable def rank (U : List Nat) (D : Mat) : Nat := U.length - nullity U D

theorem frame_rank {U X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : U.Nodup) (sym : Sym U D) (p : U.Perm (X++Y))
    (f : Frame X Y D E V) : rank U D = X.length := by
  rw [rank,nullity,frame_card nd sym p f,Nat.log2_two_pow,p.length_eq,List.length_append]
  omega

#print axioms card_nullity
#print axioms nullity_le_two
#print axioms frame_rank
end ABS.Rank
