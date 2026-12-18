module
public import InterlaceConjecture.Base
@[expose] public section

namespace ABS.Rank

private theorem congrP {X : List Nat} {v w : Vec} (eq : ∀ i ∈ X, v i = w i) :
    parity X v = parity X w := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, parity, eq x (by simp), ih (fun i hi => eq i (by simp [hi]))]

private theorem permP {X Y : List Nat} (h : X.Perm Y) (v : Vec) :
    parity X v = parity Y v := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [parity, ih]
  | swap i j l => simp only [parity, Bool.xor_left_comm]
  | trans _ _ ih ij => exact ih.trans ij

private theorem xorP (X : List Nat) (v w : Vec) :
    parity X (fun i => v i ^^ w i) = (parity X v ^^ parity X w) := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    simp only [parity,ih,Bool.xor_assoc]
    rw [Bool.xor_left_comm (w x) (parity xs v)]

private theorem andP (X : List Nat) (a : Bool) (v : Vec) :
    parity X (fun i => a && v i) = (a && parity X v) := by
  induction X with
  | nil => simp [parity]
  | cons x xs ih => simp only [parity,ih,Bool.and_xor_distrib_left]

private theorem zeroP {X : List Nat} {v : Vec} (h : ∀ i ∈ X, v i = false) :
    parity X v = false := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, h x (by simp), ih (fun i hi => h i (by simp [hi]))]
    rfl

private theorem exchange (X Y : List Nat) (A : Mat) :
    parity X (fun i => parity Y (A i)) =
      parity Y (fun j => parity X (fun i => A i j)) := by
  induction X with
  | nil => exact (zeroP (fun _ _ => rfl)).symm
  | cons x xs ih => simp only [parity, ih, xorP]

theorem commute {X : List Nat} {D : Mat} (symm : Sym X D) (v w : Vec) :
    dot X v (fun j => dot X (D j) w) = dot X w (fun j => dot X (D j) v) := by
  unfold dot
  simp only [← andP]
  rw [exchange]
  apply congrP
  intro j hj
  apply congrP
  intro i hi
  rw [symm i hi j hj]
  ac_rfl

private theorem contract {X : List Nat} {D : Mat} (symm : Sym X D)
    (diag : UnitDiag X D) (v : Vec) :
    dot X v (fun i => dot X (D i) v) = parity X v := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    have S : Sym X D := fun a ha b hb => symm a (by simp [ha]) b (by simp [hb])
    have d : UnitDiag X D := fun a ha => diag a (by simp [ha])
    specialize ih S d
    have e : parity X (fun j => v j && (D j i && v i)) = (v i && dot X (D i) v) := by
      unfold dot
      rw [← andP]
      apply congrP
      intro j hj
      rw [symm j (by simp [hj]) i (by simp)]
      ac_rfl
    unfold dot at *
    simp only [parity, Bool.and_xor_distrib_left, xorP, e, ih, diag i (by simp)]
    generalize parity X (fun j => D i j && v j) = a
    generalize parity X v = b
    cases v i <;> cases a <;> cases b <;> rfl

theorem dot_swap (X : List Nat) (v w : Vec) : dot X v w = dot X w v := by
  exact congrP (fun _ _ => Bool.and_comm _ _)

theorem dot_add (X : List Nat) (u v w : Vec) :
    dot X u (fun i => v i ^^ w i) = (dot X u v ^^ dot X u w) := by
  simp only [dot, Bool.and_xor_distrib_left, xorP]

theorem dot_delta {X : List Nat} (nd : X.Nodup) {i : Nat} (hi : i ∈ X) (w : Vec) :
    dot X w (fun j => i == j) = w i := by
  have z : parity (X.erase i) (fun j => w j && (i == j)) = false := by
    apply zeroP
    intro j hj
    have ne : i ≠ j := by intro eq; subst j; exact nd.not_mem_erase hj
    simp [ne]
  rw [dot,permP (List.perm_cons_erase hi),parity,z]
  simp

private def Spans (U X : List Nat) (D : Mat) : Prop :=
  ∀ i ∈ U, ∃ v : Vec, ∀ j ∈ U, D j i = dot X (D j) v

private def Independent (U X : List Nat) (D : Mat) : Prop :=
  ∀ v : Vec, (∀ j ∈ U, dot X (D j) v = false) → ∀ i ∈ X, v i = false

private theorem choose_basis (U : List Nat) (nd : U.Nodup) (D : Mat) :
    ∃ X Y : List Nat, U.Perm (X ++ Y) ∧ Spans U X D ∧ Independent U X D := by
  suffices red : ∀ n : Nat, ∀ X Y : List Nat, X.length ≤ n →
      U.Perm (X ++ Y) → Spans U X D →
      ∃ X Y : List Nat, U.Perm (X ++ Y) ∧ Spans U X D ∧ Independent U X D by
    apply red U.length U [] (by omega) (by simp)
    exact fun i hi => ⟨fun j => i == j,fun j _ => (dot_delta nd hi (D j)).symm⟩
  intro n
  induction n with
  | zero =>
    intro X Y hn per span
    exact ⟨X,Y,per,span,by have e : X = [] := by simpa using hn
                           simp [Independent,e]⟩
  | succ n ih =>
    intro X Y hn per span
    by_cases ind : Independent U X D
    · exact ⟨X,Y,per,span,ind⟩
    have bad : ∃ v : Vec, (∀ j ∈ U, dot X (D j) v = false) ∧ ∃ i ∈ X, v i = true := by
      apply Classical.byContradiction
      intro no
      exact ind (fun v h i hi => Bool.eq_false_iff.mpr (fun e => no ⟨v,h,i,hi,e⟩))
    obtain ⟨v,kill,i,hi,one⟩ := bad
    have move : X.Perm (i :: X.erase i) := List.perm_cons_erase hi
    apply ih (X.erase i) (i::Y) (by rw [List.length_erase_of_mem hi]; omega)
      (per.trans ((move.append_right _).trans List.perm_middle.symm))
    intro a ha
    obtain ⟨w,rep⟩ := span a ha
    let f := if w i then (fun j => w j ^^ v j) else w
    have f0 : f i = false := by unfold f; cases h : w i <;> simp [h,one]
    refine ⟨f,fun j hj => ?_⟩
    have rep' : D j a = dot X (D j) f := by
      rw [rep _ hj]
      unfold f
      split
      · rw [dot_add,kill _ hj,Bool.xor_false]
      rfl
    rw [rep',dot,permP move,parity,f0,Bool.and_false,Bool.false_xor]
    rfl

/-- A duplicate-free table containing a representative of each restriction. -/
private theorem table (X : List Nat) :
    ∃ T : List Vec, (T.map (fun x => X.map x)).Nodup ∧
    ∀ v : Vec, X.map v ∈ T.map (fun x => X.map x) := by
  have any : ∀ Y : List Nat, ∃ T : List Vec,
      ∀ v : Vec, Y.map v ∈ T.map (fun x => Y.map x) := by
    intro Y
    induction Y with
    | nil => exact ⟨[fun _ => false], by simp⟩
    | cons a Y ih =>
      obtain ⟨T,h⟩ := ih
      refine ⟨(T.map fun x => upd x a true) ++ (T.map fun x => upd x a false), ?_⟩
      intro v
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (h v)
      refine List.mem_map.mpr ⟨upd x a (v a),?_,?_⟩
      · apply List.mem_append.mpr
        cases v a
        · exact Or.inr (List.mem_map.mpr ⟨x,hx,rfl⟩)
        · exact Or.inl (List.mem_map.mpr ⟨x,hx,rfl⟩)
      apply List.map_congr_left
      intro i hi
      by_cases hia : i = a
      · simp [upd,hia]
      simp [upd,hia,List.map_eq_map_iff.mp e i ((List.mem_cons.mp hi).resolve_left hia)]
  have thin (L : List Vec) :
      ∃ T : List Vec, (T.map (fun x => X.map x)).Nodup ∧
        (L.map (fun x => X.map x)) ⊆ T.map (fun x => X.map x) := by
    induction L with
    | nil => exact ⟨[],by simp⟩
    | cons a L ih =>
      obtain ⟨T,nd,sub⟩ := ih
      by_cases h : X.map a ∈ T.map (fun x => X.map x)
      · exact ⟨T,nd,List.cons_subset.mpr ⟨h,sub⟩⟩
      exact ⟨a::T,List.nodup_cons.mpr ⟨h,nd⟩,List.cons_subset_cons _ sub⟩
  obtain ⟨L,h⟩ := any X
  obtain ⟨T,nd,sub⟩ := thin L
  exact ⟨T,nd,fun v => sub (h v)⟩

theorem solve {X : List Nat} {D : Mat} (reg : Regular X D) (b : Vec) :
    ∃ v : Vec, ∀ i ∈ X, dot X (D i) v = b i := by
  obtain ⟨T,nd,all⟩ := table X
  let key (v : Vec) := X.map (fun i => dot X (D i) v)
  have inj : ∀ v w, key v = key w → X.map v = X.map w := by
    intro v w e
    have h := reg (fun i => v i ^^ w i) (by
      intro i hi
      rw [dot_add,List.map_eq_map_iff.mp e i hi,Bool.xor_self])
    apply List.map_congr_left
    intro i hi
    specialize h i hi
    cases a : v i <;> cases b : w i <;> simp_all only [Bool.false_xor,Bool.true_xor,
      Bool.not_false,Bool.not_true, reduceCtorEq]
  have nd' : (T.map key).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp nd).imp (fun h e => h (inj _ _ e))
  have mem : X.map b ∈ T.map key := by
    apply Classical.byContradiction
    intro no
    have sub : X.map b :: T.map key ⊆ T.map (fun x => X.map x) := by
      apply List.cons_subset.mpr
      refine ⟨all b,?_⟩
      intro y hy
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
      exact all _
    have le := (List.nodup_cons.mpr ⟨no,nd'⟩).length_le_of_subset sub
    simp at le
    omega
  obtain ⟨v,_,e⟩ := List.mem_map.mp mem
  exact ⟨v,List.map_eq_map_iff.mp e⟩

private theorem nonsingular {U X : List Nat} {D : Mat}
    (s : X ⊆ U) (symm : Sym U D) (span : Spans U X D) (ind : Independent U X D) :
    Regular X D := by
  have S : Sym X D := fun i hi j hj => symm i (s hi) j (s hj)
  intro v hv
  apply ind v
  intro j hj
  obtain ⟨w,h⟩ := span j hj
  rw [dot_swap]
  have e : dot X v (D j) = dot X v (fun i => dot X (D i) w) := by
    apply congrP
    intro i hi
    rw [symm _ hj _ (s hi),h _ (s hi)]
  rw [e,commute S]
  apply zeroP
  intro i hi
  simp [hv _ hi]

theorem inverse {X : List Nat} {D : Mat} (nd : X.Nodup) (symm : Sym X D)
    (diag : UnitDiag X D) (reg : Regular X D) :
    ∃ E : Mat, Sym X E ∧ Even X E ∧ Inv X E D := by
  obtain ⟨E,he⟩ := Classical.axiomOfChoice (fun i : Nat => solve reg (fun j => i == j))
  have action (i : Nat) (hi : i ∈ X) (w : Vec) :
      dot X w (fun j => dot X (D j) (E i)) = w i := by
    rw [← dot_delta nd hi w]
    apply congrP
    intro j hj
    simp only [he i j hj]
  refine ⟨E,?_,?_,?_⟩
  · intro i hi j hj
    exact (action j hj (E i)).symm.trans ((commute symm (E i) (E j)).trans (action i hi (E j)))
  · intro i hi
    exact (contract symm diag (E i)).symm.trans (action i hi (E i))
  intro i _ j hj
  rw [dot_swap,he i j hj]

theorem frame_exists (U : List Nat) (nd : U.Nodup) (D : Mat)
    (symm : Sym U D) (diag : UnitDiag U D) :
    ∃ X Y : List Nat, ∃ E : Mat, ∃ V : Nat → Vec,
      U.Perm (X ++ Y) ∧ Frame X Y D E V := by
  obtain ⟨X,Y,per,span,ind⟩ := choose_basis U nd D
  have s : X ⊆ U := fun _ h => per.mem_iff.mpr (List.mem_append.mpr (.inl h))
  have S : Sym X D := fun i hi j hj => symm i (s hi) j (s hj)
  have d : UnitDiag X D := fun i hi => diag i (s hi)
  have nd' : X.Nodup := (List.nodup_append.mp (nd.perm per)).1
  obtain ⟨E,sE,even,inv⟩ := inverse nd' S d (nonsingular s symm span ind)
  have reps (j : Nat) : ∃ v : Vec, j ∈ U → ∀ i ∈ U, D i j = dot X (D i) v := by
    by_cases hj : j ∈ U
    · obtain ⟨v,h⟩ := span _ hj
      exact ⟨v,fun _ => h⟩
    exact ⟨fun _ => false,fun h => (hj h).elim⟩
  obtain ⟨V,cols⟩ := Classical.axiomOfChoice reps
  have t : Y ⊆ U := fun _ h => per.mem_iff.mpr (List.mem_append.mpr (.inr h))
  refine ⟨X,Y,E,V,per,sE,even,inv,fun j hj i hi =>
    cols j (t hj) i (per.mem_iff.mpr hi),?_⟩
  intro j hj
  have u := t hj
  rw [← contract S d (V j), ← diag j u, cols j u j u,dot_swap X (D j)]
  apply congrP
  intro i hi
  rw [symm _ u _ (s hi), cols j u i (s hi)]

#print axioms frame_exists

private theorem dot_filter (U : List Nat) (z x w : Vec) :
    dot U x (fun j => z j && w j) = dot (U.filter z) x w := by
  induction U with
  | nil => rfl
  | cons i l ih =>
    unfold dot at *
    cases h : z i <;> simp [parity,h,ih]

private theorem restrict_dot (X : List Nat) (v : Vec) {a b : Vec}
    (h : ∀ i ∈ X, a i = b i) : dot X v a = dot X v b :=
  congrP (fun i hi => congrArg (v i && ·) (h i hi))

private theorem principal_eq (U : List Nat) (D : Mat) (z : Vec)
    (nd : U.Nodup) (diag : UnitDiag U D) (w : Vec) (i : Nat) (hi : i ∈ U.filter z) :
    dot (U.filter z) (off D i) w = false ↔ dot U (D i) (fun j => z j && w j) = w i := by
  rw [dot_filter, dot_swap (U.filter z) (off D i)]
  have h : dot (U.filter z) w (off D i) =
      dot (U.filter z) w (fun j => D i j ^^ (i == j)) := by
    apply restrict_dot
    intro j _
    by_cases e : i = j
    · subst j
      simp [off,diag _ (List.mem_filter.mp hi).1]
    simp [off, bne_iff_ne.mpr e, beq_eq_false_iff_ne.mpr e]
  rw [h, dot_add, dot_delta (List.filter_sublist.nodup nd) hi, dot_swap _ w (D i)]
  cases dot (U.filter z) (D i) w <;> cases w i <;> decide

/-- Fixed vectors for D·Diag(z) are determined by their restrictions to the
selected vertices, where they are precisely the kernel vectors of A[S]. -/
theorem principal_iff (U : List Nat) (D : Mat) (z : Vec) (nd : U.Nodup) (diag : UnitDiag U D) :
    Free U D z ↔ Regular (U.filter z) (off D) := by
  constructor
  · intro free w h
    let x := fun i => dot (U.filter z) (D i) w
    have eq (i : Nat) (hi : i ∈ U.filter z) : x i = w i := by
      unfold x
      rw [← dot_filter]
      exact (principal_eq U D z nd diag w i hi).mp (h i hi)
    have fixed (i : Nat) (_ : i ∈ U) :
        dot U (D i) (fun j => z j && x j) = x i := by
      rw [dot_filter]
      exact restrict_dot _ _ eq
    intro i hi
    exact (eq i hi).symm.trans (free x fixed _ (List.mem_filter.mp hi).1)
  intro reg w h
  have van := reg w (fun i hi => (principal_eq U D z nd diag w i hi).mpr
    (h i (List.mem_filter.mp hi).1))
  intro i hi
  rw [← h i hi,dot_filter]
  apply zeroP
  intro j hj
  simp [van j hj]

def aux (Y : List Nat) (E : Mat) (V : Nat → Vec) (z : Vec) : Mat :=
  fun i j => E i j ^^ parity Y (fun k => z k && V k i && V k j)

private theorem pair_lists (X Y : List Nat) (A : Mat) (v w : Vec) :
    dot X v (fun i => dot Y (A i) w) = dot Y w (fun j => dot X v (fun i => A i j)) := by
  unfold dot
  simp only [← andP]
  rw [exchange]
  apply congrP
  intro j _
  apply congrP
  intro i _
  ac_rfl

private theorem dot_append (X Y : List Nat) (a b : Vec) :
    dot (X ++ Y) a b = (dot X a b ^^ dot Y a b) := by
  induction X with
  | nil => simp [dot,parity]
  | cons _ _ ih =>
    unfold dot at *
    simp only [List.cons_append,parity,ih,Bool.xor_assoc]

private theorem right_inv {X : List Nat} {D E : Mat} (nd : X.Nodup)
    (sym : Sym X D) (inv : Inv X E D) (v : Vec) (i : Nat) (hi : i ∈ X) :
    dot X (E i) (fun j => dot X (D j) v) = v i := by
  rw [pair_lists]
  refine Eq.trans (restrict_dot X v (b:=fun j => i == j) ?_) (dot_delta nd hi v)
  intro j hj
  exact (restrict_dot X _ (b:=D j) (fun k hk => sym k hk j hj)).trans (inv i hi j hj)

private theorem eval_inv {X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : (X++Y).Nodup) (sym : Sym (X++Y) D) (f : Frame X Y D E V) (v : Vec)
    (i : Nat) (hi : i ∈ X) :
    dot X (E i) (fun k => dot (X++Y) (D k) v) =
      (v i ^^ dot Y v (fun j => V j i)) := by
  have lhs : X ⊆ X ++ Y := fun _ h => List.mem_append.mpr (.inl h)
  have sX : Sym X D := fun a ha b hb => sym a (lhs ha) b (lhs hb)
  have elim := right_inv (List.nodup_append.mp nd).1 sX f.inv
  simp only [dot_append,dot_add,elim _ i hi]
  rw [pair_lists X Y D (E i) v]
  congr 1
  apply restrict_dot
  intro j hj
  exact (restrict_dot X (E i) (b:=fun k => dot X (D k) (V j))
      (fun k hk => f.cols j hj k (lhs hk))).trans (elim (V j) i hi)

private theorem extend_range {X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (sym : Sym (X++Y) D) (f : Frame X Y D E V) (v : Vec) (j : Nat) (hj : j ∈ Y) :
    dot X (V j) (fun k => dot (X++Y) (D k) v) = dot (X++Y) (D j) v := by
  rw [pair_lists, dot_swap _ (D j)]
  apply restrict_dot
  intro i hi
  rw [sym j (List.mem_append.mpr (.inr hj)) i hi, f.cols j hj i hi, dot_swap X (D i)]
  apply restrict_dot
  exact fun k hk => sym k (List.mem_append.mpr (.inl hk)) i hi

private theorem eval_aux {X : List Nat} (Y : List Nat) (E : Mat) (V : Nat → Vec)
    (nd : X.Nodup) (w z : Vec) (ext : ∀ j ∈ Y, dot X (V j) w = w j)
    (i : Nat) (hi : i ∈ X) :
    dot X (diagAdd (aux Y E V z) z i) w = false ↔
    dot X (E i) w = ((z i && w i) ^^ dot Y (fun j => z j && w j) (fun j => V j i)) := by
  have lift : dot X w (fun j => parity Y (fun k => z k && V k i && V k j)) =
      dot Y (fun j => z j && w j) (fun j => V j i) := by
    unfold dot
    simp only [← andP]
    rw [exchange]
    apply congrP
    intro k hk
    have e : (fun j => w j && (z k && V k i && V k j)) =
        (fun j => z k && V k i && (V k j && w j)) := by funext j; ac_rfl
    rw [e, andP]
    change ((z k && V k i) && dot X (V k) w) = _
    rw [ext _ hk]
    ac_rfl
  have delta : dot X w (fun j => (i == j) && z i) = (z i && w i) := by
    cases h : z i
    · simp only [Bool.and_false,Bool.false_and]
      apply zeroP
      intros
      simp
    simpa using dot_delta nd hi w
  unfold diagAdd aux
  rw [dot_swap, dot_add, dot_add, lift, delta, dot_swap _ w (E i)]
  generalize dot X (E i) w = a
  generalize (z i && w i) = b
  generalize dot Y (fun j => z j && w j) (fun j => V j i) = c
  cases a <;> cases b <;> cases c <;> decide


private theorem fixed_iff {X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : (X++Y).Nodup) (sym : Sym (X++Y) D) (f : Frame X Y D E V) (z w : Vec) :
    (∀ i ∈ X ++ Y, dot (X++Y) (D i) (fun j => z j && w j) = w i) ↔
    (∀ i ∈ X, dot X (diagAdd (aux Y E V z) z i) w = false) ∧
      ∀ j ∈ Y, dot X (V j) w = w j := by
  let v : Vec := fun j => z j && w j
  let a : Vec := fun i => dot (X++Y) (D i) v
  have ndX := (List.nodup_append.mp nd).1
  have range : ∀ j ∈ Y, dot X (V j) a = a j := extend_range sym f v
  have lhs : X ⊆ X ++ Y := fun _ h => List.mem_append.mpr (.inl h)
  have rhs : Y ⊆ X ++ Y := fun _ h => List.mem_append.mpr (.inr h)
  constructor
  · intro fixed
    have ext (j : Nat) (hj : j ∈ Y) : dot X (V j) w = w j := by
      rw [← fixed j (rhs hj)]
      exact (restrict_dot X (V j) (b:=a) (fun i hi => (fixed i (lhs hi)).symm)).trans (range j hj)
    refine ⟨?_,ext⟩
    intro i hi
    apply (eval_aux Y E V ndX w z ext i hi).mpr
    exact (restrict_dot X (E i) (b:=a) (fun j hj => (fixed j (lhs hj)).symm)).trans
      (eval_inv nd sym f v i hi)
  rintro ⟨kill,ext⟩
  have inv' : Inv X D E := by
    intro i hi j hj
    rw [dot_swap, f.inv j hj i hi]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    exact eq_comm
  have xeq (i : Nat) (hi : i ∈ X) : a i = w i := by
    have heq (j : Nat) (hj : j ∈ X) : dot X (E j) a = dot X (E j) w :=
      (eval_inv nd sym f v j hj).trans ((eval_aux Y E V ndX w z ext j hj).mp (kill j hj)).symm
    have elim := right_inv ndX f.symm inv'
    exact (elim a i hi).symm.trans ((restrict_dot X (D i) heq).trans (elim w i hi))
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact xeq i h
  exact (range i h).symm.trans ((restrict_dot X (V i) xeq).trans (ext i h))

/-- The reduction preserves the zero-nullity test for each individual choice
of the original diagonal, including the empty principal submatrix. -/
theorem pointwise {X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : (X++Y).Nodup) (sym : Sym (X++Y) D) (f : Frame X Y D E V) (z : Vec) :
    Free (X++Y) D z ↔ Regular X (diagAdd (aux Y E V z) z) := by
  constructor
  · intro free w kill
    let u : Vec := fun i => if i ∈ X then w i else dot X (V i) w
    have same (i : Nat) (hi : i ∈ X) : u i = w i := ite_eq_left hi
    have ker (i : Nat) (hi : i ∈ X) :
        dot X (diagAdd (aux Y E V z) z i) u = false :=
      (restrict_dot _ _ same).trans (kill _ hi)
    have ext (j : Nat) (hj : j ∈ Y) : dot X (V j) u = u j := by
      have h : j ∉ X := fun hx => (List.nodup_append.mp nd).2.2 j hx j hj rfl
      exact (restrict_dot X (V j) same).trans (ite_eq_right h).symm
    intro i hi
    exact (same i hi).symm.trans (free u ((fixed_iff nd sym f z u).mpr ⟨ker,ext⟩)
      i (List.mem_append.mpr (.inl hi)))
  intro reg w fixed
  obtain ⟨kill,ext⟩ := (fixed_iff nd sym f z w).mp fixed
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact reg w kill i h
  rw [← ext i h]
  apply zeroP
  intro j hj
  simp [reg w kill j hj]

#print axioms principal_iff
#print axioms pointwise

private theorem exact_table (X : List Nat) (nd : X.Nodup) :
    ∃ T : List Vec, (T.map (fun x => X.map x)).Nodup ∧
      (∀ v : Vec, X.map v ∈ T.map (fun x => X.map x)) ∧ T.length = 2^X.length := by
  induction X with
  | nil => exact ⟨[fun _ => false],by simp⟩
  | cons i X ih =>
    obtain ⟨h,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨T,nt,all,len⟩ := ih nd'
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
    refine ⟨side false ++ side true,?_,?_,?_⟩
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
    simp [side, len,Nat.pow_succ,Nat.mul_two]

/-- The frame size dominates the size of every regular principal submatrix. -/
theorem principal_bound {X Y W : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : (X++Y).Nodup) (sym : Sym (X++Y) D) (f : Frame X Y D E V)
    (nw : W.Nodup) (s : W ⊆ X ++ Y) (reg : Regular W D) : W.length ≤ X.length := by
  obtain ⟨TX,_,all,lenX⟩ := exact_table X (List.nodup_append.mp nd).1
  obtain ⟨TW,nt,_,lenW⟩ := exact_table W nw
  let extend (x : Vec) : Vec := fun i => if i ∈ X then x i else dot X (V i) x
  have sub : TW.map (fun w => W.map w) ⊆ TX.map (fun x => W.map (extend x)) := by
    intro row mrow
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp mrow
    obtain ⟨v,agree⟩ := solve reg w
    let a : Vec := fun i => dot W (D i) v
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (all a)
    refine List.mem_map.mpr ⟨x,hx,List.map_congr_left ?_⟩
    intro i hi
    change (if i ∈ X then x i else dot X (V i) x) = w i
    rw [← agree i hi]
    split
    · exact List.map_eq_map_iff.mp e _ (by assumption)
    rename_i no
    have iy := (List.mem_append.mp (s hi)).resolve_left no
    rw [restrict_dot X (V i) (a:=x) (b:=a) (List.map_eq_map_iff.mp e)]
    unfold a
    rw [pair_lists,dot_swap _ (D i)]
    apply restrict_dot
    intro j hj
    rw [sym i (s hi) j (s hj),f.cols i iy j (s hj),dot_swap X (D j)]
    apply restrict_dot
    exact fun k hk => sym k (List.mem_append.mpr (.inl hk)) j (s hj)
  have le := nt.length_le_of_subset sub
  rw [List.length_map,List.length_map,lenW,lenX] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem frame_regular {X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : (X++Y).Nodup) (sym : Sym (X++Y) D) (f : Frame X Y D E V) : Regular X D := by
  have sub : X ⊆ X ++ Y := fun _ h => List.mem_append.mpr (.inl h)
  have s : Sym X D := fun i hi j hj => sym i (sub hi) j (sub hj)
  intro w h i hi
  rw [← right_inv (List.nodup_append.mp nd).1 s f.inv w i hi]
  apply zeroP
  intro j hj
  simp [h j hj]

theorem frame_length {X Y W Z : List Nat} {D E F : Mat} {V R : Nat → Vec}
    (nd : (X++Y).Nodup) (sym : Sym (X++Y) D)
    (perm : (X++Y).Perm (W++Z)) (f : Frame X Y D E V) (g : Frame W Z D F R) :
    X.length = W.length := by
  have nw := nd.perm perm
  have sw : Sym (W++Z) D := fun i hi j hj => sym i (perm.mem_iff.mpr hi) j (perm.mem_iff.mpr hj)
  have xw : X ⊆ W ++ Z := fun _ h => perm.mem_iff.mp (List.mem_append.mpr (.inl h))
  have wx : W ⊆ X ++ Y := fun _ h => perm.mem_iff.mpr (List.mem_append.mpr (.inl h))
  exact Nat.le_antisymm
    (principal_bound nw sw g (List.nodup_append.mp nd).1 xw (frame_regular nd sym f))
    (principal_bound nd sym f (List.nodup_append.mp nw).1 wx (frame_regular nw sw g))

#print axioms principal_bound
#print axioms frame_length

/-- At least k distinct elements of the kernel, counting only coordinates on X. -/
def KSize (X : List Nat) (A : Mat) (k : Nat) : Prop :=
  ∃ l : List Vec, l.length = k ∧ (l.map (fun w => X.map w)).Nodup ∧
    ∀ w ∈ l, ∀ i ∈ X, dot X (A i) w = false

private def Distinct (X : List Nat) (P : Vec → Prop) (k : Nat) : Prop :=
  ∃ l : List Vec, l.length = k ∧ (l.map (fun w => X.map w)).Nodup ∧ ∀ w ∈ l, P w

private theorem restrict_distinct (U X : List Nat) (P Q : Vec → Prop)
    (sub : X ⊆ U)
    (project : ∀ w, P w → Q w)
    (extend : ∀ w, Q w → ∃ v : Vec, P v ∧ ∀ i ∈ X, v i = w i)
    (uniq : ∀ v w : Vec, P v → P w → (∀ i ∈ X, v i = w i) → ∀ i ∈ U, v i = w i)
    (k : Nat) : Distinct U P k ↔ Distinct X Q k := by
  constructor
  · rintro ⟨l,len,nd,all⟩
    refine ⟨l,len,?_,fun w hw => project w (all w hw)⟩
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp nd)
    intro a b ha hb ne e
    apply ne
    exact List.map_congr_left (uniq _ _ (all a ha) (all b hb) (List.map_eq_map_iff.mp e))
  rintro ⟨l,len,nd,all⟩
  have ext (w : Vec) : ∃ v : Vec, Q w → P v ∧ ∀ i ∈ X, v i = w i := by
    by_cases h : Q w
    · obtain ⟨v,hv⟩ := extend w h
      exact ⟨v,fun _ => hv⟩
    exact ⟨w,fun hw => False.elim (h hw)⟩
  obtain ⟨lift,hl⟩ := Classical.axiomOfChoice ext
  refine ⟨l.map lift,by simpa using len,?_,?_⟩
  · rw [List.map_map]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp nd)
    intro a b ha hb ne e
    apply ne
    apply List.map_congr_left
    intro i hi
    have heq := List.map_eq_map_iff.mp (show U.map (lift a) = U.map (lift b) from e) i (sub hi)
    exact ((hl a (all a ha)).2 i hi).symm.trans (heq.trans ((hl b (all b hb)).2 i hi))
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact (hl v (all v hv)).1

private def Fixed (U : List Nat) (D : Mat) (z w : Vec) : Prop :=
  ∀ i ∈ U, dot U (D i) (fun j => z j && w j) = w i

private theorem principal_size (U : List Nat) (D : Mat) (z : Vec)
    (nd : U.Nodup) (diag : UnitDiag U D) (k : Nat) :
    Distinct U (Fixed U D z) k ↔ KSize (U.filter z) (off D) k := by
  let S := U.filter z
  apply restrict_distinct U S _ (fun w => ∀ i ∈ S, dot S (off D i) w = false)
    List.filter_sublist.subset
  · intro w h i hi
    exact (principal_eq U D z nd diag w i hi).mpr (h i (List.mem_filter.mp hi).1)
  · intro w ker
    let v := fun i => dot S (D i) w
    have eq (i) (hi : i ∈ S) : v i = w i :=
      (dot_filter U z (D i) w).symm.trans ((principal_eq U D z nd diag w i hi).mp (ker i hi))
    refine ⟨v,?_,eq⟩
    intro i _
    rw [dot_filter]
    exact restrict_dot _ _ eq
  intro v w hv hw eq i hi
  rw [← hv i hi, ← hw i hi, dot_filter,dot_filter]
  exact restrict_dot _ _ eq

private theorem aux_size {X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : (X++Y).Nodup) (sym : Sym (X++Y) D) (f : Frame X Y D E V) (z : Vec) (k : Nat) :
    Distinct (X++Y) (Fixed (X++Y) D z) k ↔ KSize X (diagAdd (aux Y E V z) z) k := by
  let M := diagAdd (aux Y E V z) z
  apply restrict_distinct (X++Y) X _ (fun w => ∀ i ∈ X, dot X (M i) w = false)
    (fun _ h => List.mem_append.mpr (.inl h))
  · exact fun w h => ((fixed_iff nd sym f z w).mp h).1
  · intro w ker
    let v : Vec := fun i => if i ∈ X then w i else dot X (V i) w
    have eq (i : Nat) (hi : i ∈ X) : v i = w i := ite_eq_left hi
    refine ⟨v,(fixed_iff nd sym f z v).mpr ⟨?_,?_⟩,eq⟩
    · exact fun i hi => (restrict_dot X (M i) eq).trans (ker i hi)
    intro j hj
    have no : j ∉ X := fun hx => (List.nodup_append.mp nd).2.2 j hx j hj rfl
    exact (restrict_dot _ _ eq).trans (ite_eq_right no).symm
  intro v w hv hw eq i hi
  rcases List.mem_append.mp hi with h | h
  · exact eq i h
  have va := ((fixed_iff nd sym f z v).mp hv).2 i h
  have wa := ((fixed_iff nd sym f z w).mp hw).2 i h
  exact va.symm.trans ((restrict_dot _ _ eq).trans wa)

theorem size_perm {X Y : List Nat} (p : X.Perm Y) (A : Mat) (k : Nat) :
    KSize X A k ↔ KSize Y A k := by
  have impl {L M : List Nat} (q : L.Perm M) (h : KSize L A k) : KSize M A k := by
    obtain ⟨l,len,nd,all⟩ := h
    refine ⟨l,len,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.pairwise_map.mp nd)
      intro a b ne eq
      exact ne (List.map_congr_left fun i hi => List.map_eq_map_iff.mp eq i (q.mem_iff.mp hi))
    intro v hv i hi
    rw [dot, ← permP q]
    exact all v hv i (q.mem_iff.mpr hi)
  exact ⟨impl p,impl p.symm⟩

/-- Lemma 6 pointwise in every possible cardinality threshold, not only
at the nonsingularity threshold. Hence the two nullities agree. -/
theorem kernel_iff {U X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : U.Nodup) (sym : Sym U D) (diag : UnitDiag U D) (p : U.Perm (X++Y))
    (f : Frame X Y D E V) (z : Vec) (k : Nat) :
    KSize (U.filter z) (off D) k ↔ KSize X (diagAdd (aux Y E V z) z) k := by
  have nd' := nd.perm p
  have s : Sym (X++Y) D := fun i hi j hj => sym i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj)
  have d : UnitDiag (X++Y) D := fun i hi => diag i (p.mem_iff.mpr hi)
  exact (size_perm (p.filter z) _ _).trans
    ((principal_size _ _ z nd' d k).symm.trans (aux_size nd' s f z k))

#print axioms kernel_iff

theorem size_max (X : List Nat) (A : Mat) :
    ∃ c : Nat, KSize X A c ∧ ∀ k, KSize X A k → k ≤ c := by
  obtain ⟨T,_,all⟩ := table X
  have bound (k : Nat) (hk : KSize X A k) : k ≤ T.length := by
    obtain ⟨l,rfl,n,_⟩ := hk
    have sub : l.map (fun w => X.map w) ⊆ T.map (fun w => X.map w) := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact all _
    simpa using n.length_le_of_subset sub
  suffices exists_max : ∀ n : Nat, (∀ k, KSize X A k → k ≤ n) →
      ∃ c : Nat, KSize X A c ∧ ∀ k, KSize X A k → k ≤ c from exists_max _ bound
  intro n
  induction n with
  | zero => exact fun h => ⟨0,⟨[],rfl,by simp⟩,h⟩
  | succ n ih =>
    intro h
    by_cases e : KSize X A (n+1)
    · exact ⟨n+1,e,h⟩
    apply ih
    intro k hk
    have ne : k ≠ n+1 := fun eq => e (eq ▸ hk)
    have := h _ hk
    omega

/-- Cardinality on the specified coordinates. Equal restrictions count only once. -/
noncomputable def card (X : List Nat) (A : Mat) : Nat :=
  Classical.epsilon (fun c => KSize X A c ∧ ∀ k, KSize X A k → k ≤ c)

theorem size_iff (X : List Nat) (A : Mat) (k : Nat) : KSize X A k ↔ k ≤ card X A := by
  obtain ⟨h,le⟩ := Classical.epsilon_spec (size_max X A)
  refine ⟨le k,?_⟩
  intro small
  obtain ⟨l,len,nd,all⟩ := h
  unfold card at small
  refine ⟨l.take k,?_,?_,fun x hx => all x (List.mem_of_mem_take hx)⟩
  · rw [List.length_take,len,Nat.min_eq_left small]
  rw [List.map_take]
  exact (List.take_sublist _ _).nodup nd

theorem card_le (X : List Nat) (A : Mat) (nd : X.Nodup) : card X A ≤ 2^X.length := by
  obtain ⟨T,_,all,len⟩ := exact_table X nd
  obtain ⟨l,h,nd',_⟩ := (size_iff X A (card X A)).mpr (Nat.le_refl _)
  have sub : l.map (fun w => X.map w) ⊆ T.map (fun w => X.map w) := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact all _
  simpa only [List.length_map,h,len] using nd'.length_le_of_subset sub


private theorem free_card {X Y : List Nat} {A : Mat} {V : Mat}
    (nd : (X++Y).Nodup)
    (cols : ∀ j ∈ Y, ∀ i ∈ X ++ Y, A i j = dot X (A i) (V j))
    (ind : Independent (X++Y) X A) : card (X++Y) A = 2^Y.length := by
  let val (v : Vec) : Vec := fun i => dot Y v (fun j => V j i)
  let ker (w : Vec) := ∀ i ∈ X ++ Y, dot (X++Y) (A i) w = false
  have iff_ker (w : Vec) : ker w ↔ ∀ i ∈ X, w i = val w i := by
    have eq (i : Nat) (hi : i ∈ X++Y) :
        dot (X++Y) (A i) w = dot X (A i) (fun j => w j ^^ val w j) := by
      rw [dot_append,dot_add,dot_swap Y]
      congr 1
      have rep := pair_lists X Y (fun i j => V j i) (A i) w
      simp only [dot_swap Y (fun j => V j _) w] at rep
      exact (restrict_dot _ _ (b:=fun j => dot X (A i) (V j)) (fun j hj => cols j hj i hi)).trans rep.symm
    constructor
    · intro h i hi
      have e := ind (fun j => w j ^^ val w j) (fun j hj => (eq _ hj).symm.trans (h j hj)) i hi
      cases a : w i <;> cases b : val w i <;> simp [a,b] at e ⊢
    intro h i hi
    rw [eq i hi]
    apply zeroP
    intro j hj
    simp [h j hj]
  have reduction (k : Nat) : KSize (X++Y) A k ↔ Distinct Y (fun _ => True) k := by
    apply restrict_distinct _ _ ker _ (fun _ h => List.mem_append.mpr (.inr h)) (fun _ _ => trivial)
    · intro v _
      let w := fun i => if i ∈ X then val v i else v i
      have same (i : Nat) (hi : i ∈ Y) : w i = v i :=
        ite_eq_right (fun hx => (List.nodup_append.mp nd).2.2 i hx i hi rfl)
      refine ⟨w,(iff_ker w).mpr ?_,same⟩
      intro i hi
      have e : val w i = val v i := by
        unfold val
        rw [dot_swap _ w,dot_swap _ v]
        exact restrict_dot _ _ same
      exact (ite_eq_left hi).trans e.symm
    intro v w hv hw h i hi
    rcases List.mem_append.mp hi with e|e
    · rw [(iff_ker v).mp hv i e,(iff_ker w).mp hw i e]
      unfold val
      rw [dot_swap _ v,dot_swap _ w]
      exact restrict_dot _ _ h
    exact h i e
  obtain ⟨T,nt,all,len⟩ := exact_table Y (List.nodup_append.mp nd).2.1
  apply Nat.le_antisymm
  · obtain ⟨L,h,nd',_⟩ := (reduction _).mp ((size_iff _ _ (card (X++Y) A)).mpr (Nat.le_refl _))
    have sub : L.map (fun v => Y.map v) ⊆ T.map (fun v => Y.map v) := by
      intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      exact all v
    simpa only [List.length_map,len,h] using nd'.length_le_of_subset sub
  exact (size_iff _ _ _).mp ((reduction _).mpr ⟨T,len,nt,fun _ _ => trivial⟩)

theorem card_perm {U X : List Nat} (p : U.Perm X) (A : Mat) : card U A = card X A := by
  have e (k : Nat) : k ≤ card U A ↔ k ≤ card X A := by
    rw [← size_iff,← size_iff,size_perm p]
  exact Nat.le_antisymm ((e _).mp (Nat.le_refl _)) ((e _).mpr (Nat.le_refl _))

theorem card_power (U : List Nat) (A : Mat) (nd : U.Nodup) : ∃ d : Nat, card U A = 2^d := by
  obtain ⟨X,Y,p,span,ind⟩ := choose_basis U nd A
  have reps (j : Nat) : ∃ v : Vec, j ∈ Y → ∀ i ∈ X++Y, A i j = dot X (A i) v := by
    by_cases hj : j ∈ Y
    · obtain ⟨v,hv⟩ := span _ (p.mem_iff.mpr (List.mem_append.mpr (.inr hj)))
      exact ⟨v,fun _ i hi => hv _ (p.mem_iff.mpr hi)⟩
    exact ⟨fun _ => false,fun h => False.elim (hj h)⟩
  obtain ⟨V,cols⟩ := Classical.axiomOfChoice reps
  refine ⟨Y.length,(card_perm p A).trans (free_card (nd.perm p) cols ?_)⟩
  exact fun w h => ind w (fun i hi => h i (p.mem_iff.mp hi))

theorem frame_card {U X Y : List Nat} {D E : Mat} {V : Nat → Vec}
    (nd : U.Nodup) (sym : Sym U D) (p : U.Perm (X++Y))
    (f : Frame X Y D E V) : card U D = 2^Y.length := by
  have s : Sym (X++Y) D := fun i hi j hj => sym i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj)
  refine (card_perm p D).trans (free_card (nd.perm p) f.cols ?_)
  exact fun w h => frame_regular (nd.perm p) s f w (fun i hi => h i (List.mem_append.mpr (.inl hi)))

#print axioms card_power
#print axioms frame_card
end ABS.Rank
