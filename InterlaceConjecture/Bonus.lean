module
public import InterlaceConjecture.Degree
public import InterlaceConjecture.Spectrum
@[expose] public section

/-!
For every n at least eight, the largest missing positive value strictly below
2^n/3 is J_n - 2. Values between that number and 2^n/3 have circle witnesses.
The first step isolates a completion of nullity at least three. Its kernel
admits seven possible nonzero coordinate labels on a fixed binary 3-space.
-/

namespace ABS.Gap
open Rank
variable {X : List Nat} {A : Mat}

theorem congrD (v : Vec) {b c : Vec} (h : ∀ i ∈ X, b i = c i) :
    dot X v b = dot X v c := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    change ((v i && b i) ^^ dot X v b) = ((v i && c i) ^^ dot X v c)
    rw [h i (.head _), ih (fun j hj => h j (.tail _ hj))]

theorem lin (U : List Nat) (x y z : Vec) (e : Bool) :
    dot U (fun j => x j ^^ (e && y j)) z = (dot U x z ^^ (e && dot U y z)) := by
  cases e <;> simp only [Bool.false_and, Bool.true_and, Bool.xor_false]
  · rw [dot_swap,dot_add,dot_swap U z x,dot_swap U z y]

/-- Finite combination of linear functionals from vanishing on the common kernel. -/
theorem dual (X Y : List Nat) (nd : X.Nodup) (A : Mat) (b : Vec)
    (ann : ∀ w : Vec, (∀ i ∈ X, dot Y (A i) w = false) → dot Y b w = false)
    (ndY : Y.Nodup) :
    ∃ a : Vec, ∀ j ∈ Y, dot X (fun i => A i j) a = b j := by
  induction X generalizing b with
  | nil =>
    refine ⟨fun _ => false, ?_⟩
    intro j hj
    exact (dot_delta ndY hj b).symm.trans (ann _ (by simp)) |>.symm
  | cons i X ih =>
    have ni := (List.nodup_cons.mp nd).1
    have choose : ∃ e : Bool, ∀ z : Vec, (∀ j ∈ X, dot Y (A j) z = false) →
        dot Y b z = (e && dot Y (A i) z) := by
      have base (z : Vec) (hz : ∀ j ∈ X, dot Y (A j) z = false)
          (h : dot Y (A i) z = false) : dot Y b z = false :=
        ann z (List.forall_mem_cons.mpr ⟨h,hz⟩)
      by_cases ex : ∃ w : Vec, (∀ j ∈ X, dot Y (A j) w = false) ∧ dot Y (A i) w = true
      · obtain ⟨w,hw,hi⟩ := ex
        refine ⟨dot Y b w,fun z hz => ?_⟩
        cases e : dot Y (A i) z with
        | false => simp [base z hz e]
        | true =>
          have t := base (fun j => z j ^^ w j)
            (fun j hj => by rw [dot_add,hz j hj,hw j hj]; rfl)
            (by rw [dot_add,hi,e]; rfl)
          rw [dot_add] at t
          cases a : dot Y b z <;> cases b' : dot Y b w <;> simp_all only
            [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,Bool.and_true,reduceCtorEq]
      exact ⟨false,fun z hz => base z hz (Bool.eq_false_iff.mpr (fun e => ex ⟨z,hz,e⟩))⟩
    obtain ⟨e,he⟩ := choose
    obtain ⟨a,ha⟩ := ih (List.nodup_cons.mp nd).2 (fun j => b j ^^ (e && A i j))
      (fun z hz => by rw [lin,he z hz,Bool.xor_self])
    refine ⟨upd a i e,fun j hj => ?_⟩
    change ((A i j && upd a i e i) ^^ dot X (fun k => A k j) (upd a i e)) = b j
    have hh : dot X (fun k => A k j) (upd a i e) = dot X (fun k => A k j) a := by
      apply congrD
      intro k hk
      have ne : k ≠ i := by intro eq; exact ni (eq ▸ hk)
      simp [upd,ne]
    rw [hh,ha j hj]
    simp only [upd,↓reduceIte]
    cases A i j <;> cases e <;> cases b j <;> rfl

/-- A symmetric binary matrix whose row sums equal its diagonal. -/
theorem contract (symm : Sym X A) (even : Even X A) (v : Vec) :
    dot X v (fun i => dot X (A i) v) =
      dot X (fun _ => true) (fun i => dot X (A i) v) := by
  rw [commute symm (fun _ => true) v]
  have d (i : Nat) (hi : i ∈ X) : dot X (A i) (fun _ => true) = A i i := by
    simp [dot,even i hi]
  rw [congrD v d]
  clear d even
  induction X with
  | nil => rfl
  | cons i X ih =>
    have S : Sym X A := fun a ha b hb => symm a (.tail _ ha) b (.tail _ hb)
    specialize ih S
    change ((v i && ((A i i && v i) ^^ dot X (A i) v)) ^^
      dot X v (fun j => (A j i && v i) ^^ dot X (A j) v)) =
      ((v i && A i i) ^^ dot X v (fun j => A j j))
    rw [dot_add,ih]
    have e : dot X v (fun j => A j i && v i) = (v i && dot X (A i) v) := by
      rw [dot_swap]
      by_cases h : v i = true
      · simp only [h,Bool.and_true,Bool.true_and]
        rw [dot_swap, dot_swap X (A i)]
        exact congrD v (fun j hj => symm j (.tail _ hj) i (.head _))
      rw [Bool.eq_false_iff.mpr h]
      have z (Y : List Nat) : dot Y (fun _ => false) v = false := by
        induction Y with
        | nil => rfl
        | cons j Y h' => change (false ^^ dot Y (fun _ => false) v) = false; rw [Bool.false_xor,h']
      simp [z]
    rw [e]
    cases v i <;> cases A i i <;> cases dot X (A i) v <;> simp
end ABS.Gap

namespace ABS.Gap
open Rank
variable {X : List Nat} {A : Mat}
abbrev Bits := Bool × Bool × Bool
def add (a b : Bits) : Bits := (a.1 ^^ b.1, a.2.1 ^^ b.2.1, a.2.2 ^^ b.2.2)
def zero : Bits := (false,false,false)
def Ker (X : List Nat) (A : Mat) (w : Vec) := ∀ i ∈ X, dot X (A i) w = false
structure Triple (X : List Nat) (A : Mat) (f : Bits → Vec) : Prop where
  lin : ∀ a b i, f (add a b) i = (f a i ^^ f b i)
  ker : ∀ a, Ker X A (f a)
  ind : ∀ a, (∀ i ∈ X, f a i = false) → a = zero

def Large (X : List Nat) (A : Mat) : Prop := ∃ f, Triple X A f
def Isolated (X : List Nat) (A : Mat) : Prop :=
  ∀ v, Large X (diagAdd A v) → ∀ i ∈ X, v i = false

private theorem drow (nd : X.Nodup) (v w : Vec) (i : Nat) (hi : i ∈ X) :
    dot X (diagAdd A v i) w = (dot X (A i) w ^^ (v i && w i)) := by
  unfold diagAdd
  have eq : (fun j => A i j ^^ ((i == j) && v i)) = (fun j => A i j ^^ (v i && (i == j))) :=
    funext (fun j => by rw [Bool.and_comm])
  rw [eq,lin,dot_swap X (fun j => i == j) w,dot_delta nd hi]

variable {f : Bits → Vec}
private theorem nonzero (nd : X.Nodup) (iso : Isolated X A) (t : Triple X A f)
    {i} (hi : i ∈ X) : ∃ a, f a i = true := by
  apply Classical.byContradiction
  intro h
  have r : Large X (diagAdd A (fun j => i == j)) := by
    refine ⟨f,t.lin,?_,t.ind⟩
    intro a j hj
    rw [drow nd _ _ _ hj,t.ker _ _ hj]
    by_cases e : i = j
    · subst j
      have e' : f a i = false := Bool.eq_false_iff.mpr (fun u => h ⟨a,u⟩)
      simp [e']
    simp [e]
  have := iso _ r i hi
  simp at this

private def trans (f : Bits → Vec) (i : Nat) (w : Vec) : Bits → Vec :=
  fun a k => f a k ^^ (f a i && w k)

private theorem trans_lin (t : Triple X A f) (i : Nat) (w : Vec) (a b : Bits) (k : Nat) :
    trans f i w (add a b) k = (trans f i w a k ^^ trans f i w b k) := by
  simp only [trans,t.lin,Bool.and_xor_distrib_right]
  simp only [Bool.xor_assoc,Bool.xor_left_comm]

private theorem trans_dot (t : Triple X A f) (i : Nat) (w : Vec) (a : Bits)
    (k : Nat) (hk : k ∈ X) :
    dot X (A k) (trans f i w a) = (f a i && dot X (A k) w) := by
  unfold trans
  rw [dot_swap,lin,dot_swap X _ (A k),t.ker _ _ hk,Bool.false_xor,dot_swap]

private theorem separate (nd : X.Nodup) (iso : Isolated X A) (t : Triple X A f)
    {i j} (hi : i ∈ X) (hj : j ∈ X) (e : ∀ a, f a i = f a j)
    (w : Vec) (hw : Ker X A w) (wi : w i = true) : w j = true := by
  apply Classical.byContradiction
  intro neg
  have tr : Triple X A (trans f i w) := by
    refine ⟨trans_lin t i w,?_,?_⟩
    · intro a k hk
      rw [trans_dot t i _ _ k hk,hw k hk,Bool.and_false]
    intro a z
    have h := z j hj
    simp only [trans,Bool.eq_false_iff.mpr neg,Bool.and_false,Bool.xor_false] at h
    apply t.ind
    intro k hk
    simpa [trans,e a,h] using z k hk
  obtain ⟨a,h⟩ := nonzero nd iso tr hi
  simp [trans,wi] at h

private theorem response (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (iso : Isolated X A) (t : Triple X A f) {i j} (hi : i ∈ X) (hj : j ∈ X)
    (e : ∀ a, f a i = f a j) :
    ∃ w : Vec, w i = false ∧ w j = false ∧
      ∀ k ∈ X, dot X (A k) w = ((i == k) ^^ (j == k)) := by
  let b := fun k => (i == k) ^^ (j == k)
  have pair (z : Vec) : dot X b z = (z i ^^ z j) := by
    rw [dot_swap]
    unfold b
    rw [dot_add,dot_delta nd hi,dot_delta nd hj]
  have ann (z : Vec) (hz : Ker X A z) : dot X b z = false := by
    have ei := separate nd iso t hi hj e z hz
    have ej := separate nd iso t hj hi (fun a => (e a).symm) z hz
    rw [pair]
    by_cases h : z i = true
    · rw [h,ei h]; rfl
    rw [Bool.eq_false_iff.mpr h,Bool.eq_false_iff.mpr (fun m => h (ej m))]
    rfl
  obtain ⟨v,hv⟩ := dual X X nd A b ann nd
  have solve (k : Nat) (hk : k ∈ X) : dot X (A k) v = b k := by
    rw [← hv k hk,dot_swap,dot_swap _ (fun a => A a k)]
    exact congrD v (fun l hl => sy k hk l hl)
  have energy := contract sy ev v
  rw [congrD v solve,congrD (fun _ => true) solve,dot_swap,dot_swap _ (fun _ => true),
    pair,pair] at energy
  obtain ⟨a,ha⟩ := nonzero nd iso t hi
  cases h : v i with
  | false =>
    rw [h] at energy
    exact ⟨v,h,by simpa using energy,solve⟩
  | true =>
    rw [h] at energy
    have eq : v j = true := by simpa using energy
    exact ⟨fun k => v k ^^ f a k,by simp [h,ha],by simp [eq,← e a,ha],
      fun k hk => by rw [dot_add,solve k hk,t.ker a k hk,Bool.xor_false]⟩
private theorem distinct (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (iso : Isolated X A) (t : Triple X A f) {i j} (hi : i ∈ X) (hj : j ∈ X)
    (e : ∀ a, f a i = f a j) : i = j := by
  obtain ⟨w,wi,wj,hw⟩ := response nd sy ev iso t hi hj e
  let v := fun k => (i == k) ^^ (j == k)
  have bad : Large X (diagAdd A v) := by
    refine ⟨trans f i w,trans_lin t i w,?_,?_⟩
    · intro a k hk
      rw [drow nd _ _ k hk,trans_dot t i _ _ k hk,hw k hk]
      by_cases h : i = k
      · subst k
        simp [trans,v,wi,Bool.and_comm]
      by_cases u : j = k
      · subst k
        simp [trans,v,wj,e a,Bool.and_comm]
      simp [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr u,v]
    intro a z
    have h := z i hi
    simp [trans,wi] at h
    apply t.ind
    intro k hk
    simpa [trans,h] using z k hk
  have := iso _ bad i hi
  by_cases h : i = j
  · exact h
  simp [v,Ne.symm h] at this

def lab (f : Bits → Vec) (i : Nat) : Bits :=
  (f (true,false,false) i,f (false,true,false) i,f (false,false,true) i)

private theorem expand (t : Triple X A f) (a : Bits) (i : Nat) :
    f a i = ((a.1 && (lab f i).1) ^^ (a.2.1 && (lab f i).2.1) ^^ (a.2.2 && (lab f i).2.2)) := by
  have z : f (false,false,false) i = false := by
    have h := t.lin zero zero i
    rw [Bool.xor_self] at h
    exact h
  obtain ⟨p,q,r⟩ := a
  have dec : (p,q,r) = add (add (p,false,false) (false,q,false)) (false,false,r) := by
    cases p <;> cases q <;> cases r <;> rfl
  rw [dec,t.lin,t.lin]
  cases p <;> cases q <;> cases r <;> simp [lab,add,z]

private def palette : List Bits :=
  [(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

/-- A unique diagonal completion of nullity at least three forces order at most seven. -/
theorem order_bound (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (large : Large X A) (iso : Isolated X A) : X.length ≤ 7 := by
  obtain ⟨f,t⟩ := large
  have inj : (X.map (lab f)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne e
    apply ne
    apply distinct nd sy ev iso t hi hj
    intro a
    rw [expand t a i,expand t a j,e]
  have sub : X.map (lab f) ⊆ palette := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    have valid : ∀ a : Bits, a ≠ zero → a ∈ palette := by
      rintro ⟨p,q,r⟩
      cases p <;> cases q <;> cases r <;> decide
    apply valid
    intro h
    obtain ⟨a,ha⟩ := nonzero nd iso t hi
    rw [expand t a i,h] at ha
    simp [zero] at ha
  simpa only [List.length_map,show palette.length = 7 from rfl] using inj.length_le_of_subset sub

#print axioms order_bound
end ABS.Gap

namespace ABS.Gap
open Rank
variable {X : List Nat} {A : Mat}

private def comb (u v w : Vec) (a : Bits) : Vec :=
  fun i => (a.1 && u i) ^^ (a.2.1 && v i) ^^ (a.2.2 && w i)
private theorem comb_add (u v w : Vec) (a b : Bits) (i : Nat) :
    comb u v w (add a b) i = (comb u v w a i ^^ comb u v w b i) := by
  simp only [comb,add,Bool.and_xor_distrib_right]
  simp only [Bool.xor_assoc,Bool.xor_left_comm]
private theorem mul (z v : Vec) (a : Bool) :
    dot X z (fun i => a && v i) = (a && dot X z v) := by
  by_cases h : a = true
  · simp [h]
  rw [Bool.eq_false_iff.mpr h]
  simp only [Bool.false_and]
  induction X with
  | nil => rfl
  | cons i X ih =>
    change (z i && false ^^ dot X z (fun _ => false)) = false
    rw [ih]; simp

private theorem size_large (h : KSize X A 5) : Large X A := by
  obtain ⟨l,len,nd,ker⟩ := h
  have pick (B : List Vec) (small : B.length < 5) :
      ∃ x : Vec, Ker X A x ∧ ∀ w ∈ B, (∀ i ∈ X, x i = w i) → False := by
    apply Classical.byContradiction
    intro no
    have sub : l.map (fun v => X.map v) ⊆ B.map (fun v => X.map v) := by
      intro s hs
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
      apply Classical.byContradiction
      intro miss
      exact no ⟨v,ker _ hv,fun w hw eq =>
        miss (List.mem_map.mpr ⟨w,hw,(List.map_congr_left eq).symm⟩)⟩
    have := nd.length_le_of_subset sub
    rw [List.length_map,List.length_map] at this
    omega
  let z : Vec := fun _ => false
  obtain ⟨u,hu,nu⟩ := pick [z] (by simp)
  obtain ⟨v,hv,nv⟩ := pick [z,u] (by simp)
  obtain ⟨w,hw,nw⟩ := pick [z,u,v,fun i => u i ^^ v i] (by simp)
  refine ⟨comb u v w,comb_add u v w,?_,?_⟩
  · intro a i hi
    unfold comb
    rw [dot_add,dot_add,mul,mul,mul,hu _ hi,hv _ hi,hw _ hi]
    simp
  rintro ⟨a,b,c⟩ hz
  have ext : ∀ x y : Bool, (x ^^ y) = false → y = x := by decide
  cases c
  · cases b
    · cases a
      · rfl
      exact (nu z (by simp) (fun i hi => by simpa [comb,z] using hz i hi)).elim
    apply False.elim
    apply nv (fun i => a && u i) (by cases a <;> simp [z])
    intro i hi
    exact ext _ _ (by simpa [comb] using hz i hi)
  apply False.elim
  apply nw (fun i => (a && u i) ^^ (b && v i)) (by cases a <;> cases b <;> simp [z])
  intro i hi
  exact ext _ _ (by simpa [comb] using hz i hi)

private theorem large_size (h : Large X A) : KSize X A 5 := by
  obtain ⟨f,t⟩ := h
  let s : List Bits := [zero,(false,false,true),(false,true,false),(true,false,false),(true,true,true)]
  refine ⟨s.map f,by simp [s],?_,?_⟩
  · rw [List.map_map]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show s.Nodup by unfold s; decide +kernel)
    intro a b _ _ ne eq
    have h : add a b = zero := by
      apply t.ind
      intro i hi
      rw [t.lin,List.map_eq_map_iff.mp (show X.map (f a) = X.map (f b) from eq) i hi,
          Bool.xor_self]
    have cancel : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
    obtain ⟨x,y,c⟩ := a
    obtain ⟨d,e,g⟩ := b
    simp only [add,zero,Prod.mk.injEq] at h
    exact ne (by rw [cancel _ _ h.1,cancel _ _ h.2.1,cancel _ _ h.2.2])
  intro w hw
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
  exact t.ker a

theorem size_iff : KSize X A 5 ↔ Large X A := ⟨size_large,large_size⟩
#print axioms size_iff
end ABS.Gap

namespace ABS.Gap
open Rank
variable {X U : List Nat} {A D : Mat}

private theorem onDiag (nd : X.Nodup) (sy : Sym X A) (ev : Even X A) (z : Vec) :
    Sym X (diagAdd A z) ∧ Even X (diagAdd A z) := by
  constructor
  · intro i hi j hj
    by_cases e : i = j
    · subst i; rfl
    simp [diagAdd,beq_eq_false_iff_ne.mpr e,beq_eq_false_iff_ne.mpr (Ne.symm e),sy i hi j hj]
  intro i hi
  have p := List.perm_cons_erase hi
  have eq : parity (X.erase i) (diagAdd A z i) = parity (X.erase i) (A i) := by
    apply Sum.congrP
    intro j hj
    have ne : i ≠ j := fun e => nd.not_mem_erase (e.symm ▸ hj)
    simp [diagAdd,beq_eq_false_iff_ne.mpr ne]
  have h := ev i hi
  rw [Sum.permP p,parity] at h
  rw [Sum.permP p,parity,eq]
  cases t : parity (X.erase i) (A i) <;> simp [t] at h ⊢

theorem completion_gap (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (pos : 1 ≤ X.length) (defect : N X A + 2 = jac X.length) : X.length ≤ 7 := by
  obtain ⟨z,hz,hu⟩ := Degree.unique X A nd sy ev pos defect
  obtain ⟨s,e⟩ := onDiag nd sy ev z
  apply order_bound nd s e (size_iff.mp hz)
  intro v large i hi
  have eq : diagAdd (diagAdd A z) v = diagAdd A (fun j => z j ^^ v j) := by
    funext a b
    simp only [diagAdd,Bool.and_xor_distrib_left,Bool.xor_assoc]
  rw [eq] at large
  have h := hu _ (size_iff.mpr large) i hi
  cases x : z i <;> cases y : v i <;> simp [x,y] at h ⊢

private theorem tally_even (X : List Nat) (f : Vec → Nat) (h : ∀ z, f z % 2 = 0) :
    tally X f % 2 = 0 := by
  induction X generalizing f with
  | nil => exact h _
  | cons i X ih =>
    rw [tally]
    apply ih
    intro z
    have := h (upd z i false)
    have := h (upd z i true)
    omega

private theorem jac_odd (n : Nat) (hn : 1 ≤ n) : jac n % 2 = 1 := by
  cases n with
  | zero => contradiction
  | succ n =>
    have := Diag.jac_succ n
    rw [Nat.pow_succ] at this
    omega

theorem graph_gap (nd : U.Nodup) (sy : Sym U D)
    (di : UnitDiag U D) (pos : 1 ≤ U.length) (defect : q U D + 2 = jac U.length) :
    U.length ≤ 7 := by
  obtain ⟨X,Y,E,V,p,fr⟩ := frame_exists U nd D sy di
  have nx := (List.nodup_append.mp (p.nodup_iff.mp nd)).1
  have px := Average.positive pos p fr
  have jo := jac_odd _ pos
  rw [Average.lemma6 nd sy p fr] at defect
  cases Y with
  | nil =>
    have le : U.length = X.length := by simpa using p.length_eq
    have hz : aux [] E V (fun _ => false) = E := by funext i j; simp [aux,parity]
    rw [tally,hz,le] at defect
    rw [le]
    exact completion_gap nx fr.symm fr.even px defect
  | cons i Y =>
    have h (z : Vec) : N X (aux (i :: Y) E V z) % 2 = 1 := by
      obtain ⟨s,e⟩ := Average.valid _ fr.symm fr.even fr.odd z
      exact (Diag.upper _ _ nx s e px).2
    rw [tally] at defect
    have bad := tally_even Y (fun z => N X (aux (i::Y) E V (upd z i false)) +
        N X (aux (i::Y) E V (upd z i true))) (fun z => by
          have := h (upd z i false)
          have := h (upd z i true)
          omega)
    omega

#print axioms completion_gap
#print axioms graph_gap
end ABS.Gap

namespace ABS.Gap
open Realize
theorem closed_form (n : Nat) (h : 1 ≤ n) : 3*jac n + 1 = 2^n + 2*(n%2) := by
  cases n with
  | zero => contradiction
  | succ n => exact Diag.jac_succ _

private theorem realize_even (n k m : Nat) (pos : k < n) (even : (n-k)%2 = 0)
    (eq : 3*m+2^k = 2^n) : Realized n m true := by
  have r : 1 ≤ n-k := by omega
  obtain ⟨U,D,nd,le,sy,di,c,atU⟩ := attain (n-k) n r (by omega)
  refine ⟨U,D,nd,le,sy,di,fun _ => c,?_⟩
  have h := closed_form _ r
  rw [even] at h
  have t := congrArg (fun a => 2^k * a) h
  change 2^k * (3*jac (n-k)+1) = 2^k * (2^(n-k)+2*0) at t
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^k) 3,Nat.mul_zero,Nat.add_zero,
    ← Nat.pow_add,show k + (n-k) = n by omega] at t
  rw [atU,show n-(n-k) = k by omega]
  omega

def FirstHole (n : Nat) : Prop :=
  0 < jac n - 2 ∧ 3*(jac n - 2) < 2^n ∧ ¬ Realized n (jac n - 2) false ∧
    ∀ m : Nat, jac n - 2 < m → 3*m < 2^n → Realized n m true

theorem first_hole (n : Nat) (hn : 8 ≤ n) :
    FirstHole n := by
  have pow : 256 ≤ 2^n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have js := closed_form n (by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · rintro ⟨U,D,nd,len,sy,di,_,h⟩
    have := graph_gap nd sy di (by omega) (by rw [len]; omega)
    omega
  intro m smaller upper
  by_cases even : n%2=0
  · by_cases hi : m = jac n
    · exact realize_even n 0 m (by omega) (by omega) (by simp; omega)
    exact realize_even n 2 m (by omega) (by omega) (by simp; omega)
  exact realize_even n 1 m (by omega) (by omega) (by simp; omega)

theorem below_hole_odd (n : Nat) (hn : 8 ≤ n) (odd : n%2=1) :
    Realized n (jac n - 3) true := by
  have pow : 256 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have js := closed_form n (by omega)
  exact realize_even n 3 _ (by omega) (by omega) (by simp; omega)

theorem hole_index (n : Nat) (hn : 8 ≤ n) :
    jac n - 2 = 2^n/3 - (2 - n%2) := by
  have := closed_form n (by omega)
  omega
#print axioms first_hole
#print axioms below_hole_odd
#print axioms hole_index
end ABS.Gap
