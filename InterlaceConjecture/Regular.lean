module
public import InterlaceConjecture.Base

@[expose] public section
namespace ABS.Structure

def Descent : Prop :=
  ∀ (u : Nat) (X : List Nat) (A : Mat), X.Nodup → Sym X A → Even X A →
    3 ≤ X.length → N X A = jac X.length → u ∈ X →
    (∃ v ∈ X.erase u, A u v = true) ∧
    N (X.erase u) (flipSet A (A u)) = jac (X.erase u).length ∧
    Sym (X.erase u) (flipSet A (A u)) ∧ Even (X.erase u) (flipSet A (A u))

def Two (X : List Nat) (A : Mat) : Prop :=
  ∀ i ∈ X, (X.filter (off A i)).length = 2

def Connected (X : List Nat) (A : Mat) : Prop :=
  ∀ c : Vec, (∀ i ∈ X, ∀ j ∈ X, A i j = true → c i = c j) →
    ∀ i ∈ X, ∀ j ∈ X, c i = c j

def Cycle (X : List Nat) (A : Mat) : Prop := Two X A ∧ Connected X A

variable {X : List Nat} {A : Mat} {i j k : Nat}

private theorem parity_length (X : List Nat) (v : Vec) :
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

private theorem off_degree (hi : i ∈ X) (nd : X.Nodup) :
    (X.filter (off A i)).length = ((X.erase i).filter (A i)).length := by
  rw [((List.perm_cons_erase hi).filter (off A i)).length_eq]
  simp only [List.filter_cons,show off A i i = false by simp [off],Bool.false_eq_true,↓reduceIte]
  congr 1
  apply List.filter_congr
  intro j hj
  have d : i ≠ j := by intro e; exact nd.not_mem_erase (e.symm ▸ hj)
  simp [off,d]

private theorem size_three (nd : X.Nodup) (ev : Even X A)
    (pos : ∀ i ∈ X, ∃ j ∈ X.erase i, A i j = true)
    (len : X.length = 3) (hi : i ∈ X) : (X.filter (off A i)).length = 2 := by
  rw [off_degree hi nd]
  have small := List.length_filter_le (A i) (X.erase i)
  rw [List.length_erase_of_mem hi,len] at small
  obtain ⟨j,hj,adj⟩ := pos i hi
  have big : 0 < ((X.erase i).filter (A i)).length :=
    List.length_pos_iff.mpr (fun e => by
      have : j ∈ (X.erase i).filter (A i) := List.mem_filter.mpr ⟨hj,adj⟩
      simp [e] at this)
  have h := ev i hi
  rw [parity_length, ((List.perm_cons_erase hi).filter (A i)).length_eq,
    List.filter_cons] at h
  cases d : A i i <;> simp [d] at h <;> omega

private theorem has_neighbor (deg : Two X A) (hi : i ∈ X) :
    ∃ j ∈ X, i ≠ j ∧ A i j = true := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (by rw [deg i hi]; decide :
    0 < (X.filter (off A i)).length)
  simpa [off] using (show ∃ j, j ∈ X.filter (off A i) from ⟨j,hj⟩)

private theorem exactly (l : List Nat) (a b : Nat) (len : l.length = 2)
    (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) : ∀ x ∈ l, x = a ∨ x = b := by
  intro x hx
  by_cases xa : x = a
  · exact .inl xa
  by_cases xb : x = b
  · exact .inr xb
  have nd : [x,a,b].Nodup := by simp [xa,xb,ne]
  have sub : [x,a,b] ⊆ l := by simp [List.cons_subset,hx,ha,hb]
  have := nd.length_le_of_subset sub
  simp [len] at this

private theorem other (l : List Nat) (a : Nat) (len : l.length = 2) (nd : l.Nodup) :
    ∃ x ∈ l, x ≠ a := by
  apply Classical.byContradiction
  intro no
  have sub : l ⊆ [a] := by
    intro x hx
    simp
    exact Classical.byContradiction (fun ne => no ⟨x,hx,ne⟩)
  have := nd.length_le_of_subset sub
  simp [len] at this

private theorem two_away (sy : Sym X A)
    (step : ∀ u ∈ X, Two (X.erase u) (flipSet A (A u)))
    (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j) (miss : A i j = false) :
    (X.filter (off A i)).length = 2 := by
  have h := step j hj i ((List.mem_erase_of_ne ne).mpr hi)
  have m : A j i = false := (sy _ hj _ hi).trans miss
  have e : off (flipSet A (A j)) i = off A i := by
    funext t
    simp [off,flipSet,m]
  rw [e] at h
  rw [((List.perm_cons_erase hj).filter (off A i)).length_eq, List.filter_cons]
  simp [show off A i j = false by simp [off,miss],h]

private theorem forced (sy : Sym X A)
    (step : ∀ u ∈ X, Two (X.erase u) (flipSet A (A u)))
    (hi : i ∈ X) (bad : (X.filter (off A i)).length ≠ 2) :
    ∀ j ∈ X, i ≠ j → A i j = true := by
  intro j hj ne
  cases h : A i j
  · exact False.elim (bad (two_away sy step hi hj ne h))
  · rfl

private theorem main_step (nd : X.Nodup) (sy : Sym X A)
    (step : ∀ u ∈ X, Two (X.erase u) (flipSet A (A u)))
    (size : 4 ≤ X.length) : Two X A := by
  intro i hi
  apply Classical.byContradiction
  intro bad
  have all := forced sy step hi bad
  have rest (j : Nat) (hj : j ∈ X) (ij : i ≠ j) :
      (X.filter (off A j)).length = 2 := by
    apply Classical.byContradiction
    intro h
    have all' := forced sy step hj h
    obtain ⟨k,hk,ne,adj⟩ := has_neighbor (step i hi) ((List.mem_erase_of_ne (Ne.symm ij)).mpr hj)
    have ik : i ≠ k := by intro e; subst k; exact nd.not_mem_erase hk
    have hk' := List.mem_of_mem_erase hk
    simp [flipSet,all _ hj ij,all _ hk' ik,all' _ hk' ne] at adj
  obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos (by
    rw [List.length_erase_of_mem hi]; omega : 0 < (X.erase i).length)
  have hu' := List.mem_of_mem_erase hu
  have iu : i ≠ u := by intro e; subst u; exact nd.not_mem_erase hu
  have du := rest _ hu' iu
  obtain ⟨w,hw,wi⟩ := other _ i du (List.filter_sublist.nodup nd)
  have ⟨hw',uw,auw⟩ : w ∈ X ∧ u ≠ w ∧ A u w = true := by simpa [off] using hw
  have dw := rest _ hw' (Ne.symm wi)
  have awu := (sy _ hw' _ hu').trans auw
  have aui := (sy _ hu' _ hi).trans (all _ hu' iu)
  have awi := (sy _ hw' _ hi).trans (all _ hw' (Ne.symm wi))
  obtain ⟨x,hx,wx,adj⟩ := has_neighbor (step u hu') ((List.mem_erase_of_ne (Ne.symm uw)).mpr hw')
  have hx' := List.mem_of_mem_erase hx
  have ux : u ≠ x := by intro e; subst x; exact nd.not_mem_erase hx
  by_cases xi : x = i
  · subst x
    simp [flipSet,auw,awi,aui] at adj
  have ax : A u x = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have h := exactly _ i w du (by simp [off,hi,aui,Ne.symm iu]) hw (Ne.symm wi) x
      (by simp [off,hx',ux,e])
    exact h.elim xi (Ne.symm wx)
  have bx : A w x = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have h := exactly _ i u dw (by simp [off,hi,awi,wi]) (by simp [off,hu',Ne.symm uw,awu]) iu x
      (by simp [off,hx',wx,e])
    exact h.elim xi (Ne.symm ux)
  simp [flipSet,ax,bx] at adj

private theorem connected_three (nd : X.Nodup) (deg : Two X A) (len : X.length = 3) :
    Connected X A := by
  intro c const i hi j hj
  by_cases ne : j = i
  · rw [ne]
  apply const i hi j hj
  have d := deg i hi
  rw [off_degree hi nd] at d
  have same : (X.erase i).filter (A i) = X.erase i :=
    List.Sublist.eq_of_length_le List.filter_sublist (by rw [d,List.length_erase_of_mem hi,len]; decide)
  exact List.filter_eq_self.mp same j ((List.mem_erase_of_ne ne).mpr hj)

private theorem connected_step (nd : X.Nodup) (len : 3 ≤ X.length)
    (step : ∀ u ∈ X, Connected (X.erase u) (flipSet A (A u))) : Connected X A := by
  intro c const i hi j hj
  have ex : ∃ u ∈ X, i ≠ u ∧ j ≠ u := by
    apply Classical.byContradiction
    intro no
    have sub : X ⊆ [i,j] := by
      intro x hx
      by_cases e : x = i
      · simp [e]
      by_cases f : x = j
      · simp [f]
      exact False.elim (no ⟨x,hx,Ne.symm e,Ne.symm f⟩)
    have b := nd.length_le_of_subset sub
    simp at b
    omega
  obtain ⟨u,hu,iu,ju⟩ := ex
  apply step u hu c _ i ((List.mem_erase_of_ne iu).mpr hi) j ((List.mem_erase_of_ne ju).mpr hj)
  intro x hx y hy adj
  have hx' := List.mem_of_mem_erase hx
  have hy' := List.mem_of_mem_erase hy
  cases h : A x y
  · simp [flipSet,h] at adj
    exact (const u hu x hx' adj.1).symm.trans (const u hu y hy' adj.2)
  · exact const x hx' y hy' h

theorem maximizing_cycle (desc : Descent) {X : List Nat} {A : Mat} (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (size : 3 ≤ X.length) (mx : N X A = jac X.length) : Cycle X A := by
  by_cases s : X.length = 3
  · have deg : Two X A := fun i hi => size_three nd ev
      (fun j hj => (desc j X A nd sy ev size mx hj).1) s hi
    exact ⟨deg,connected_three nd deg s⟩
  have step (u : Nat) (hu : u ∈ X) : Cycle (X.erase u) (flipSet A (A u)) := by
    obtain ⟨_,eq,sy',ev'⟩ := desc u X A nd sy ev size mx hu
    exact maximizing_cycle desc (nd.erase u) sy' ev' (by rw [List.length_erase_of_mem hu]; omega) eq
  exact ⟨main_step nd sy (fun u hu => (step u hu).1) (by omega),
    connected_step nd size (fun u hu => (step u hu).2)⟩
termination_by X.length
decreasing_by rw [List.length_erase_of_mem hu]; omega

private theorem split_count (X : List Nat) (A : Mat) (v : Vec) (i : Nat) :
    (X.filter (off A i)).length =
    ((X.filter v).filter (off A i)).length +
    ((X.filter (fun j => !v j)).filter (off A i)).length := by
  induction X with
  | nil => rfl
  | cons j X ih =>
    cases a : off A i j <;> cases b : v j <;>
      simp only [List.filter_cons,a,b,Bool.not_true,Bool.not_false, Bool.false_eq_true, ↓reduceIte,List.length_cons] <;> omega

private theorem complement_count (Y : List Nat) (A : Mat) (v : Vec) (i : Nat)
    (vi : v i = true) (all : ∀ j ∈ Y, v j = true) :
    (Y.filter (off A i)).length + (Y.filter (off (flipSet A v) i)).length + Y.count i =
      Y.length := by
  induction Y with
  | nil => rfl
  | cons j Y ih =>
    specialize ih (fun k hk => all k (by simp [hk]))
    have vj := all j (by simp)
    by_cases ij : i = j
    · subst j
      rw [List.count_cons_self,List.length_cons,List.filter_cons,List.filter_cons]
      simp only [show off A i i = false by simp [off],
        show off (flipSet A v) i i = false by simp [off],Bool.false_eq_true,↓reduceIte]
      omega
    have h : off (flipSet A v) i j = !off A i j := by simp [off,flipSet,show (i != j) = true by simp [ij],vi,vj]
    rw [List.count_cons_of_ne (Ne.symm ij),List.length_cons,List.filter_cons,List.filter_cons,h]
    cases d : off A i j <;> simp <;> omega

private theorem internal (nd : X.Nodup) (A : Mat) (v : Vec)
    (a : Two X A) (b : Two X (flipSet A v))
    (hin : i ∈ X.filter v) :
    (X.filter v).length = 2 * ((X.filter v).filter (off A i)).length + 1 ∧
    ((X.filter v).filter (off A i)).length +
      ((X.filter (fun j => !v j)).filter (off A i)).length = 2 := by
  obtain ⟨hi,vi⟩ := List.mem_filter.mp hin
  have s := split_count X A v i
  have t := split_count X (flipSet A v) v i
  have c := complement_count (X.filter v) A v i vi (fun _ h => (List.mem_filter.mp h).2)
  have ext : (X.filter (fun j => !v j)).filter (off (flipSet A v) i) =
      (X.filter (fun j => !v j)).filter (off A i) := by
    apply List.filter_congr
    intro j hj
    have h := (List.mem_filter.mp hj).2
    simp at h
    simp [off,flipSet,h]
  rw [(List.filter_sublist.nodup nd).count,ite_eq_left hin] at c
  rw [a i hi] at s
  rw [b i hi,ext] at t
  omega

private theorem no_matching_three (Y : List Nat) (A : Mat)
    (nd : Y.Nodup) (sy : Sym Y A) (size : Y.length = 3)
    (internal_one : ∀ i ∈ Y, (Y.filter (off A i)).length = 1) : False := by
  obtain ⟨a,Y,rfl⟩ := List.exists_cons_of_ne_nil (l:=Y) (by intro h; simp [h] at size)
  obtain ⟨b,Y,rfl⟩ := List.exists_cons_of_ne_nil (l:=Y) (by intro h; simp [h] at size)
  obtain ⟨c,Y,rfl⟩ := List.exists_cons_of_ne_nil (l:=Y) (by intro h; simp [h] at size)
  have n : Y = [] := by simpa using size
  subst Y
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨ab,ac⟩,bc,_⟩ := nd
  have wa := internal_one a (by simp)
  have wb := internal_one b (by simp)
  have wc := internal_one c (by simp)
  have ba := sy b (by simp) a (by simp)
  have ca := sy c (by simp) a (by simp)
  have cb := sy c (by simp) b (by simp)
  cases a1 : A a b <;> cases a2 : A a c <;> cases a3 : A b c <;>
    simp [off,ba,ca,cb,a1,a2,a3,bne_iff_ne,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc] at wa wb wc

theorem cycle_flip (nd : X.Nodup) (sy : Sym X A) (v : Vec) (odd : parity X v = true)
    (a : Cycle X A) (b : Two X (flipSet A v)) :
    (X.filter v).length = 1 ∨ (X.length = 5 ∧ ∀ i ∈ X, v i = true) := by
  rw [parity_length] at odd
  have op := of_decide_eq_true (show decide ((X.filter v).length % 2 = 1) = true by simpa using odd)
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < (X.filter v).length by omega)
  have h := internal nd A v a.1 b hi
  have not_three : (X.filter v).length ≠ 3 := by
    intro sz
    apply no_matching_three _ A (List.filter_sublist.nodup nd) _ sz
    · intro j hj
      have := internal nd A v a.1 b hj
      omega
    exact fun x hx y hy => sy x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
  by_cases sm : (X.filter v).length = 1
  · exact Or.inl sm
  have five : (X.filter v).length = 5 := by omega
  have closed (x : Nat) (hx : x ∈ X) (y : Nat) (hy : y ∈ X) (hxy : A x y = true)
      (vx : v x = true) : v y = true := by
    by_cases ne : x = y
    · exact ne ▸ vx
    have e := internal nd A v a.1 b (List.mem_filter.mpr ⟨hx,vx⟩)
    have z : ((X.filter (fun j => !v j)).filter (off A x)).length = 0 := by omega
    cases vy : v y
    · have mem : y ∈ (X.filter (fun j => !v j)).filter (off A x) :=
        List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hy,by simp [vy]⟩,by simp [off,bne_iff_ne,ne,hxy]⟩
      simp [List.eq_nil_of_length_eq_zero z] at mem
    · rfl
  have all (j : Nat) (hj : j ∈ X) : v j = true := by
    obtain ⟨hi',vi⟩ := List.mem_filter.mp hi
    rw [← a.2 v _ i hi' j hj]
    · exact vi
    intro x hx y hy hxy
    have h₁ := closed _ hx _ hy hxy
    have h₂ := closed _ hy _ hx ((sy y hy x hx).trans hxy)
    cases wx : v x <;> cases wy : v y <;> simp [wx,wy] at *
  rw [List.filter_eq_self.mpr all] at five
  exact Or.inr ⟨five,all⟩

private theorem fl_parity (X : List Nat) (A : Mat) (v : Vec) (i : Nat) :
    parity X (flipSet A v i) = (parity X (A i) ^^ (v i && parity X v)) := by
  induction X with
  | nil => simp [parity]
  | cons j X ih =>
    simp only [parity, ih, flipSet]
    cases v i <;> cases v j <;> cases A i j <;> cases parity X (A i) <;> cases parity X v <;> rfl

theorem flip_lemma (desc : Descent) {X : List Nat} {A : Mat} {v : Vec}
    (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (odd : parity X v = true) (mx : N X A = jac X.length)
    (mx' : N X (flipSet A v) = jac X.length) :
    (X.filter v).length = 1 ∨ (X.length = 5 ∧ ∀ i ∈ X, v i = true) := by
  by_cases large : 3 ≤ X.length
  · have sy' : Sym X (flipSet A v) := by
      intro i hi j hj
      simp [flipSet,sy i hi j hj,Bool.and_comm]
    have ev' : Even X (flipSet A v) := by
      intro i hi
      rw [fl_parity,ev i hi,odd]
      simp [flipSet]
    exact cycle_flip nd sy v odd (maximizing_cycle desc nd sy ev large mx)
      (maximizing_cycle desc nd sy' ev' large mx').1
  rw [parity_length,beq_iff_eq] at odd
  have := List.length_filter_le v X
  left
  omega

#print axioms maximizing_cycle
#print axioms cycle_flip
#print axioms flip_lemma
end ABS.Structure
