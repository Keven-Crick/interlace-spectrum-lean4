module
public import InterlaceConjecture.Base
@[expose] public section
namespace ABS.Diag
private theorem par_eq {X : List Nat} {a b : Vec} (h : ∀ i ∈ X, a i = b i) :
    parity X a = parity X b := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    rw [parity,parity,h i (.head _),ih (fun j hj => h j (.tail _ hj))]

private theorem par_perm {X Y : List Nat} (a : Vec) (h : X.Perm Y) :
    parity X a = parity Y a := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [parity,parity,ih]
  | swap i j X => simp only [parity]; exact Bool.xor_left_comm _ _ _
  | trans _ _ p q => exact p.trans q

private theorem addVec (X : List Nat) (x y : Vec) (b : Bool) :
    parity X (fun i => x i ^^ (b && y i)) = (parity X x ^^ (b && parity X y)) := by
  induction X with
  | nil => simp [parity]
  | cons i X ih =>
    rw [parity,ih,parity,parity,Bool.and_xor_distrib_left]
    simp only [Bool.xor_assoc, Bool.xor_left_comm]

private theorem addDot (X : List Nat) (x y w : Vec) (b : Bool) :
    dot X (fun i => x i ^^ (b && y i)) w = (dot X x w ^^ (b && dot X y w)) := by
  unfold dot
  rw [← addVec]
  exact par_eq fun i _ => by simp only [Bool.and_xor_distrib_right,Bool.and_assoc]

private theorem dotArg {X : List Nat} {w w' : Vec} (h : ∀ i ∈ X, w' i = w i) (a : Vec) :
    dot X a w' = dot X a w := par_eq (fun i hi => by rw [h i hi])

private theorem dotZero {X : List Nat} {w : Vec} (a : Vec) (h : ∀ i ∈ X, w i = false) :
    dot X a w = false := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    change (a i && w i ^^ dot X a w) = false
    simp [h i (.head _), ih (fun j hj => h j (.tail _ hj))]

private theorem tallyEq (X : List Nat) {f g : Vec → Nat} (h : ∀ z, f z = g z) :
    tally X f = tally X g := by rw [funext h]

private theorem tallyAdd (X : List Nat) (f g : Vec → Nat) :
    (tally X fun z => f z + g z) = tally X f + tally X g := by
  induction X generalizing f g with
  | nil => rfl
  | cons u X ih =>
    rw [tally,tally,tally,← ih]
    apply tallyEq; intro; omega

private theorem tallyPerm {X Y : List Nat} (h : X.Perm Y) (nd : X.Nodup) (f : Vec → Nat) :
    tally X f = tally Y f := by
  induction h generalizing f with
  | nil => rfl
  | cons u _ ih => rw [tally,tally]; exact ih (List.nodup_cons.mp nd).2 _
  | trans p _ ih jh => exact (ih nd _).trans (jh (p.nodup_iff.mp nd) _)
  | swap i j X =>
    have ji : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have comm (z : Vec) (a b : Bool) : upd (upd z i a) j b = upd (upd z j b) i a := by
      funext k; unfold upd; split <;> split <;> simp_all
    simp only [tally]
    apply tallyEq
    intro z
    simp only [comm]
    omega

theorem N_perm {X Y : List Nat} (A : Mat) (nd : X.Nodup) (h : X.Perm Y) :
    N X A = N Y A := by
  unfold N
  rw [tallyPerm h nd]
  apply tallyEq
  intro z
  have eq (w : Vec) (i : Nat) : dot X (diagAdd A z i) w = dot Y (diagAdd A z i) w :=
    par_perm _ h
  simp only [Regular,h.mem_iff,eq]

private theorem tallyFlip (X : List Nat) (nd : X.Nodup) (a : Vec) (f : Vec → Nat)
    (depends : ∀ z w : Vec, (∀ i ∈ X, z i = w i) → f z = f w) :
    tally X (fun z => f (fun i => z i ^^ a i)) = tally X f := by
  induction X generalizing f with
  | nil => exact depends _ _ (by simp)
  | cons u X ih =>
    rw [tally,tally]
    have ep (b : Bool) (z : Vec) :
        (fun i => upd z u b i ^^ a i) = upd (fun i => z i ^^ a i) u (b ^^ a u) := by
      funext i; by_cases e : i = u <;> simp [upd,e]
    have dep (z w : Vec) (h : ∀ i ∈ X, z i = w i) (b : Bool) :
        f (upd z u b) = f (upd w u b) := by
      apply depends; intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · simp [upd]
      simp [upd,h _ hi]
    rw [← ih (List.nodup_cons.mp nd).2 (fun x => f (upd x u false) + f (upd x u true)) (fun z w h => by rw [dep z w h,dep z w h])]
    apply tallyEq
    intro z
    simp only [ep]
    cases a u <;> simp [Nat.add_comm]

private theorem reg_congr {X : List Nat} (A B : Mat) (h : ∀ i ∈ X, ∀ j ∈ X, A i j = B i j) :
    Regular X A = Regular X B := by
  have dotEq (w : Vec) (i : Nat) (hi : i ∈ X) : dot X (A i) w = dot X (B i) w :=
    par_eq (fun j hj => by rw [h i hi j hj])
  exact propext ⟨fun p w k => p w (fun i hi => (dotEq _ _ hi).trans (k i hi)),
    fun p w k => p w (fun i hi => (dotEq _ _ hi).symm.trans (k i hi))⟩

theorem N_congr (X : List Nat) (A B : Mat) (nd : X.Nodup)
    (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → A i j = B i j) : N X A = N X B := by
  unfold N
  let a := fun i => B i i ^^ A i i
  have dep (z w : Vec) (hz : ∀ i ∈ X, z i = w i) :
      bit (Regular X (diagAdd B z)) = bit (Regular X (diagAdd B w)) := by
    rw [reg_congr (diagAdd B z) (diagAdd B w) (fun i hi j _ => by simp [diagAdd,hz i hi])]
  rw [← tallyFlip X nd a _ dep]
  apply tallyEq
  intro z
  apply congrArg bit
  apply reg_congr
  intro i hi j hj
  by_cases e : i = j
  · subst j
    simp [diagAdd,a]
    cases A i i <;> cases B i i <;> cases z i <;> decide
  simp [diagAdd,show (i == j) = false by simp [beq_eq_false_iff_ne,e],h i hi j hj e]

private def ker (X : List Nat) (A : Mat) (w : Vec) := ∀ i ∈ X, dot X (A i) w = false

private theorem zeroXor (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem ker_eq {X : List Nat} (A : Mat) {w w' : Vec}
    (h : ∀ i ∈ X, w' i = w i) (k : ker X A w) : ker X A w' := by
  intro i hi
  rw [dotArg h]; exact k i hi

private theorem pivot1 (X : List Nat) (u : Nat) (A : Mat) (hu : u ∉ X)
    (sym : Sym (u::X) A) (h1 : A u u = true) :
    Regular (u::X) A ↔ Regular X (flipSet A (A u)) := by
  have pivot (w : Vec) : ker (u::X) A w ↔
      w u = dot X (A u) w ∧ ker X (flipSet A (A u)) w := by
    have fst : dot (u::X) (A u) w = false ↔ w u = dot X (A u) w := by
      change (A u u && w u ^^ dot X (A u) w) = false ↔ _
      rw [h1,Bool.true_and,zeroXor]
    have tail (h : w u = dot X (A u) w) (i : Nat) (hi : i ∈ X) :
        dot (u::X) (A i) w = dot X (flipSet A (A u) i) w := by
      change (A i u && w u ^^ dot X (A i) w) = (dot X (fun j => A i j ^^ (A u i && A u j)) w)
      rw [addDot,h,sym i (.tail _ hi) u (.head _),Bool.xor_comm]
    constructor
    · intro k
      have h := fst.mp (k u (.head _))
      exact ⟨h,fun i hi => (tail h i hi).symm.trans (k i (.tail _ hi))⟩
    rintro ⟨h,k⟩ i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact fst.mpr h
    exact (tail h i hi).trans (k i hi)
  constructor
  · intro reg w k i hi
    let z := upd w u (dot X (A u) w)
    have agree (j : Nat) (hj : j ∈ X) : z j = w j := by
      have : j ≠ u := fun e => hu (e ▸ hj)
      simp [z,upd,this]
    have eq : z u = dot X (A u) z := by rw [dotArg agree]; simp [z,upd]
    exact (agree i hi).symm.trans (reg z ((pivot z).mpr ⟨eq,ker_eq _ agree k⟩) i (.tail _ hi))
  intro reg w k
  obtain ⟨eq,k'⟩ := (pivot w).mp k
  have hz := reg _ k'
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact eq.trans (dotZero _ hz)
  exact hz i hi

def pairStep (A : Mat) (u v : Nat) (b : Bool) : Mat := fun i j =>
  A i j ^^ (A u i && A v j) ^^ (A v i && A u j) ^^ ((b && A u i) && A u j)

private theorem pivot2 (X : List Nat) (u v : Nat) (A : Mat) (nd : (u::v::X).Nodup)
    (sym : Sym (u::v::X) A) (h0 : A u u = false) (he : A u v = true) :
    Regular (u::v::X) A ↔ Regular X (pairStep A u v (A v v)) := by
  have rev := (sym v (by simp) u (by simp)).trans he
  let U (w : Vec) := dot X (A v) w ^^ (A v v && dot X (A u) w)
  let V (w : Vec) := dot X (A u) w
  have pivot (w : Vec) : ker (u::v::X) A w ↔
      w u = U w ∧ w v = V w ∧ ker X (pairStep A u v (A v v)) w := by
    have fst : dot (u::v::X) (A u) w = false ↔ w v = V w := by
      change (A u u && w u ^^ (A u v && w v ^^ V w)) = false ↔ _
      rw [h0,he,Bool.true_and,Bool.false_and,Bool.false_xor,zeroXor]
    have snd (hv : w v = V w) : dot (u::v::X) (A v) w = false ↔ w u = U w := by
      change (A v u && w u ^^ (A v v && w v ^^ dot X (A v) w)) = false ↔ _
      rw [rev,hv,Bool.true_and,zeroXor,Bool.xor_comm]
    have tail (hu : w u = U w) (hv : w v = V w) (i : Nat) (hi : i ∈ X) :
        dot (u::v::X) (A i) w = dot X (pairStep A u v (A v v) i) w := by
      change (A i u && w u ^^ (A i v && w v ^^ dot X (A i) w)) = _
      rw [hu,hv,sym i (by simp [hi]) u (by simp),sym i (by simp [hi]) v (by simp)]
      unfold U V pairStep
      rw [addDot,addDot,addDot]
      simp only [Bool.and_xor_distrib_left, Bool.and_comm, Bool.and_left_comm,
        Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    constructor
    · intro k
      have hv := fst.mp (k u (by simp))
      have hu := (snd hv).mp (k v (by simp))
      exact ⟨hu,hv,fun i hi => (tail hu hv i hi).symm.trans (k i (by simp [hi]))⟩
    rintro ⟨hu,hv,k⟩ i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|hi
    · exact fst.mpr hv
    · exact (snd hv).mpr hu
    exact (tail hu hv i hi).trans (k i hi)
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  constructor
  · intro reg w k i hi
    let z := upd (upd w v (V w)) u (U w)
    have agree (j : Nat) (hj : j ∈ X) : z j = w j := by
      have a : j ≠ u := fun e => nd.1.2 (e ▸ hj)
      have b : j ≠ v := fun e => nd.2.1 (e ▸ hj)
      simp [z,upd,a,b]
    have p : z u = U z := by unfold U; rw [dotArg agree,dotArg agree]; simp [z,upd,U]
    have q : z v = V z := by unfold V; rw [dotArg agree]; simp [z,upd,V,Ne.symm nd.1.1]
    exact (agree i hi).symm.trans (reg z ((pivot z).mpr ⟨p,q,ker_eq _ agree k⟩) i (by simp [hi]))
  intro reg w k
  obtain ⟨p,q,k'⟩ := (pivot w).mp k
  have hz := reg _ k'
  intro i hi
  simp only [List.mem_cons] at hi
  rcases hi with rfl|rfl|hi
  · rw [p]; simp [U,dotZero _ hz]
  · exact q.trans (dotZero _ hz)
  exact hz i hi

private theorem daOff (A : Mat) (z : Vec) {i j : Nat} (h : i ≠ j) :
    diagAdd A z i j = A i j := by
  simp [diagAdd, show (i == j) = false by simp [beq_eq_false_iff_ne,h]]

private theorem daSym {X : List Nat} {A : Mat} (sym : Sym X A) (z : Vec) :
    Sym X (diagAdd A z) := by
  intro i hi j hj
  by_cases e : i = j
  · rw [e]
  rw [daOff _ _ e, daOff _ _ (Ne.symm e), sym i hi j hj]

private theorem tallySplit (u : Nat) (X : List Nat) (b : Bool) (f : Vec → Nat) :
    tally (u::X) f = (tally X fun z => f (upd z u (b ^^ true))) +
      (tally X fun z => f (upd z u (b ^^ false))) := by
  rw [tally,← tallyAdd]
  apply tallyEq
  intro z; cases b <;> simp [Nat.add_comm]

private theorem first (u : Nat) (X : List Nat) (A : Mat) (hu : u ∉ X) (sym : Sym (u::X) A) :
    N (u::X) A = N X (flipSet A (A u)) +
      (tally X fun z => bit (Regular (u::X) (diagAdd A (upd z u (A u u ^^ false))))) := by
  unfold N
  rw [tallySplit u X (A u u)]
  apply congrArg (· + _)
  apply tallyEq; intro z
  let w := upd z u (A u u ^^ true)
  have hh : diagAdd A w u u = true := by
    simp [w,diagAdd,upd]
  apply congrArg bit
  rw [propext (pivot1 X u _ hu (daSym sym w) hh)]
  apply reg_congr
  intro i hi j hj
  have a : u ≠ i := fun e => hu (e.symm ▸ hi)
  have b : u ≠ j := fun e => hu (e.symm ▸ hj)
  unfold flipSet
  rw [daOff _ w a,daOff _ w b]
  simp only [diagAdd,w,upd,ite_eq_right (Ne.symm a),Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private theorem second (u v : Nat) (X : List Nat) (A : Mat) (nd : (u::v::X).Nodup)
    (sym : Sym (u::v::X) A) (he : A u v = true) (z : Vec) (b : Bool) :
    Regular (u::v::X) (diagAdd A (upd (upd z v (A v v ^^ b)) u (A u u ^^ false))) =
    Regular X (diagAdd (pairStep A u v b) z) := by
  have n := nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at n
  let w := upd (upd z v (A v v ^^ b)) u (A u u ^^ false)
  have h0 : diagAdd A w u u = false := by simp [diagAdd,w,upd]
  have he' : diagAdd A w u v = true := (daOff _ _ n.1.1).trans he
  have hb : diagAdd A w v v = b := by
    simp [diagAdd,w,upd,Ne.symm n.1.1]
  rw [propext (pivot2 X u v _ nd (daSym sym w) h0 he'),hb]
  apply reg_congr
  intro i hi j hj
  have a : u ≠ i := fun e => n.1.2 (e.symm ▸ hi)
  have d : u ≠ j := fun e => n.1.2 (e.symm ▸ hj)
  have c : v ≠ i := fun e => n.2.1 (e.symm ▸ hi)
  have f : v ≠ j := fun e => n.2.1 (e.symm ▸ hj)
  unfold pairStep
  rw [daOff _ w a,daOff _ w d,daOff _ w c,daOff _ w f]
  simp only [diagAdd,w,upd,ite_eq_right (Ne.symm a),ite_eq_right (Ne.symm c),
    Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem recurrence (u v : Nat) (X : List Nat) (A : Mat) (nd : (u::v::X).Nodup)
    (sym : Sym (u::v::X) A) (he : A u v = true) :
    N (u::v::X) A = N (v::X) (flipSet A (A u)) + N X (pairStep A u v false) +
      N X (pairStep A u v true) := by
  rw [first _ _ _ (List.nodup_cons.mp nd).1 sym,tallySplit v X (A v v),Nat.add_assoc]
  simp only [second u v X A nd sym he]
  rw [Nat.add_comm (N X (pairStep A u v false))]
  rfl

private theorem tallyZero (X : List Nat) : tally X (fun _ => 0) = 0 := by
  induction X with
  | nil => rfl
  | cons i X ih => exact ih

theorem isolated (u : Nat) (X : List Nat) (A : Mat) (nd : (u::X).Nodup)
    (sym : Sym (u::X) A) (iso : ∀ i ∈ X, A u i = false) : N (u::X) A = N X A := by
  obtain ⟨hu,nd'⟩ := List.nodup_cons.mp nd
  rw [first _ _ _ hu sym,N_congr X (flipSet A (A u)) A nd'
    (fun i hi j _ _ => by simp [flipSet,iso i hi])]
  apply Nat.add_eq_left.mpr
  rw [← tallyZero X]
  apply tallyEq; intro z
  let w := upd z u (A u u ^^ false)
  let e := upd (fun _ => false) u true
  have ne (i : Nat) (hi : i ∈ X) : i ≠ u := fun h => hu (h ▸ hi)
  have ez : ∀ i ∈ X, e i = false := fun i hi => by simp [e,upd,ne i hi]
  have nz : ¬Regular (u::X) (diagAdd A w) := by
    intro reg
    have zero := reg e (by
      intro i hi
      change (diagAdd A w i u && e u ^^ dot X (diagAdd A w i) e) = false
      rw [dotZero _ ez]
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [diagAdd,w,upd]
      rw [daOff _ w (ne i hi),sym i (by simp [hi]) u (by simp),iso i hi]
      rfl) u (.head _)
    simp [e,upd] at zero
  exact ite_eq_right nz

theorem N_edgeless (X : List Nat) (A : Mat) (nd : X.Nodup)
    (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → A i j = false) : N X A = 1 := by
  induction X with
  | nil =>
    have e : Regular [] (diagAdd A (fun _ => false)) := fun _ _ _ i => by simp at i
    exact ite_eq_left e
  | cons u X ih =>
    have sy : Sym (u::X) A := by
      intro i hi j hj
      by_cases e : i = j
      · rw [e]
      rw [h i hi j hj e,h j hj i hi (Ne.symm e)]
    obtain ⟨hu,ne⟩ := List.nodup_cons.mp nd
    rw [isolated u X A nd sy (fun i hi => h _ (.head _) _ (.tail _ hi) (fun e => hu (e.symm ▸ hi)))]
    exact ih ne fun i hi j hj => h i (.tail _ hi) j (.tail _ hj)

theorem step (u : Nat) (X : List Nat) (A : Mat) (_nd : (u::X).Nodup) (sym : Sym (u::X) A)
    (ev : Even (u::X) A) : Sym X (flipSet A (A u)) ∧ Even X (flipSet A (A u)) := by
  constructor
  · intro i hi j hj
    unfold flipSet
    rw [sym i (.tail _ hi) j (.tail _ hj),Bool.and_comm]
  intro i hi
  have eu := ev u (.head _)
  have ei := ev i (.tail _ hi)
  rw [parity] at eu ei
  rw [sym i (.tail _ hi) u (.head _)] at ei
  unfold flipSet
  rw [addVec]
  rw [← ei]
  have p : parity X (A u) = false := (show ∀ a b : Bool, (a ^^ b) = a → b = false by decide) _ _ eu
  rw [p]
  cases A u i <;> cases parity X (A i) <;> decide

theorem step2 (u v : Nat) (X : List Nat) (A : Mat) (sym : Sym (u::v::X) A)
    (ev : Even (u::v::X) A) (he : A u v = true) (b : Bool) :
    Sym X (pairStep A u v b) ∧ Even X (pairStep A u v b) ∧ 0 < X.length := by
  have rev := (sym v (by simp) u (by simp)).trans he
  have eu := ev u (by simp)
  have ev' := ev v (by simp)
  simp only [parity,he,rev] at eu ev'
  have au : parity X (A u) = true :=
    (show ∀ a d : Bool, (a ^^ (true ^^ d)) = a → d = true by decide) _ _ eu
  have av : parity X (A v) = true :=
    (show ∀ a d : Bool, (true ^^ (a ^^ d)) = a → d = true by decide) _ _ ev'
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    unfold pairStep
    rw [sym i (by simp [hi]) j (by simp [hj])]
    simp only [Bool.and_comm,Bool.and_left_comm,Bool.xor_assoc,
      Bool.xor_left_comm,Bool.xor_comm]
  · intro i hi
    have ei := ev i (by simp [hi])
    rw [parity,parity,sym i (by simp [hi]) u (by simp),sym i (by simp [hi]) v (by simp)] at ei
    unfold pairStep
    rw [addVec,addVec,addVec,au,av,← ei]
    cases A u i <;> cases A v i <;> cases parity X (A i) <;> cases b <;> decide
  cases X with
  | nil => contradiction
  | cons => simp

theorem jac_succ (s : Nat) :
    3*jac (s+1) + 1 = 2^(s+1) + 2*((s+1)%2) := by
  induction s with
  | zero => decide
  | succ s ih =>
    unfold jac at *
    rw [Nat.pow_succ 2 (s+1)]
    have h : (s+1+1)%2 + (s+1)%2 = 1 := by omega
    omega

theorem jac_rec (s : Nat) :
    jac (s+2) = jac (s+1) + 2*jac s := by
  cases s with
  | zero => decide
  | succ s =>
    have a := jac_succ s
    have b := jac_succ (s+1)
    have c := jac_succ (s+2)
    rw [Nat.pow_succ 2 (s+1)] at b
    rw [Nat.pow_succ 2 (s+2),Nat.pow_succ 2 (s+1)] at c
    have h : (s+1+1)%2 + (s+1)%2 = 1 := by omega
    have k : (s+2+1)%2 = (s+1)%2 := by omega
    change jac (s+2+1) = jac (s+1+1) + 2*jac (s+1)
    omega

private theorem jac_pos (s : Nat) (hs : 0 < s) : 0 < jac s := by
  cases s with
  | zero => contradiction
  | succ s =>
    have := jac_succ s
    have := Nat.two_pow_pos (s+1)
    omega

private theorem perm_se {X Y : List Nat} {A : Mat} (h : X.Perm Y)
    (sym : Sym X A) (ev : Even X A) : Sym Y A ∧ Even Y A := by
  constructor
  · intro i hi j hj
    exact sym _ (h.mem_iff.mpr hi) _ (h.mem_iff.mpr hj)
  intro i hi
  exact (par_perm _ h.symm).trans (ev i (h.mem_iff.mpr hi))

private theorem jac_le (s : Nat) : jac s ≤ jac (s+1) := by
  cases s with
  | zero => decide
  | succ s => rw [jac_rec]; omega

theorem upper (X : List Nat) (A : Mat) (nd : X.Nodup) (sym : Sym X A) (ev : Even X A)
    (pos : 1 ≤ X.length) : N X A ≤ jac X.length ∧ N X A % 2 = 1 := by
  suffices h : ∀ n : Nat, ∀ Y : List Nat, Y.length = n → ∀ B : Mat, Y.Nodup →
      Sym Y B → Even Y B → 1 ≤ n → N Y B ≤ jac n ∧ N Y B % 2 = 1 from
    h _ X rfl A nd sym ev pos
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y len B hn sy ee p
    cases Y with
    | nil => simp at len; omega
    | cons u X =>
      simp only [List.length_cons] at len
      subst n
      obtain ⟨hu,nx⟩ := List.nodup_cons.mp hn
      by_cases edge : ∃ v ∈ X, B u v = true
      · obtain ⟨v,hv,e⟩ := edge
        let Z := X.erase v
        have per : X.Perm (v::Z) := List.perm_cons_erase hv
        have l : X.length = Z.length + 1 := per.length_eq
        have nd' := (per.cons u).nodup_iff.mp hn
        obtain ⟨s,t⟩ := perm_se (per.cons u) sy ee
        have nx' := per.nodup_iff.mp nx
        have nz := (List.nodup_cons.mp nx').2
        obtain ⟨sf,ef⟩ := step u (v::Z) B nd' s t
        have a := ih _ (by simp [l]) (v::Z) rfl _ nx' sf ef (by simp)
        have q (b : Bool) : N Z (pairStep B u v b) ≤ jac Z.length ∧
            N Z (pairStep B u v b) % 2 = 1 := by
          obtain ⟨sp,ep,rp⟩ := step2 u v Z B s t e b
          exact ih Z.length (by omega) Z rfl _ nz sp ep rp
        have d := q true
        have f := q false
        rw [N_perm B hn (per.cons u),recurrence u v Z B nd' s e,l,jac_rec]
        simp only [List.length_cons] at a
        omega
      have iso : ∀ i ∈ X, B u i = false := fun i hi => Bool.eq_false_iff.mpr fun h => edge ⟨i,hi,h⟩
      rw [isolated u X B hn sy iso]
      cases X with
      | nil =>
        rw [N_edgeless [] B (by simp) (by simp)]
        decide
      | cons v Z =>
        obtain ⟨sf,ef⟩ := step u (v::Z) B hn sy ee
        have c := ih _ (by simp) (v::Z) rfl _ nx sf ef (by simp)
        rw [N_congr _ _ B nx (fun i hi j _ _ => by simp [flipSet,iso i hi])] at c
        exact ⟨Nat.le_trans c.1 (jac_le _), c.2⟩

theorem descent (u : Nat) (X : List Nat) (A : Mat) (nd : (u::X).Nodup)
    (sym : Sym (u::X) A) (ev : Even (u::X) A) (edge : ∃ v ∈ X, A u v = true) :
    N (u::X) A + jac X.length ≤ jac (u::X).length + N X (flipSet A (A u)) := by
  obtain ⟨v,hv,e⟩ := edge
  let Z := X.erase v
  have per : X.Perm (v::Z) := List.perm_cons_erase hv
  have l : X.length = Z.length + 1 := per.length_eq
  have nd' := (per.cons u).nodup_iff.mp nd
  obtain ⟨s,t⟩ := perm_se (per.cons u) sym ev
  have nx := (List.nodup_cons.mp nd).2
  have nz := (List.nodup_cons.mp (per.nodup_iff.mp nx)).2
  have q (b : Bool) : N Z (pairStep A u v b) ≤ jac Z.length := by
    obtain ⟨sp,ep,rp⟩ := step2 u v Z A s t e b
    exact (upper Z _ nz sp ep rp).1
  have d := q true
  have f := q false
  rw [N_perm A nd (per.cons u),recurrence u v Z A nd' s e,N_perm _ nx per,
    List.length_cons,l,jac_rec]
  omega

theorem eq_step (u : Nat) (X : List Nat) (A : Mat) (nd : (u::X).Nodup)
    (sym : Sym (u::X) A) (ev : Even (u::X) A) (big : 2 ≤ X.length)
    (eq : N (u::X) A = jac (u::X).length) :
    (∃ v ∈ X, A u v = true) ∧ N X (flipSet A (A u)) = jac X.length := by
  obtain ⟨s,t⟩ := step u X A nd sym ev
  have nx := (List.nodup_cons.mp nd).2
  have h := (upper X _ nx s t (by omega)).1
  by_cases edge : ∃ v ∈ X, A u v = true
  · have d := descent u X A nd sym ev edge
    exact ⟨edge,by omega⟩
  have iso : ∀ i ∈ X, A u i = false := fun i hi => Bool.eq_false_iff.mpr fun hi' => edge ⟨i,hi,hi'⟩
  rw [N_congr _ _ A nx (fun i hi j _ _ => by simp [flipSet,iso i hi])] at h
  rw [isolated u X A nd sym iso,List.length_cons] at eq
  have step := jac_rec (X.length-1)
  have pos := jac_pos (X.length-1) (by omega)
  rw [show X.length-1+2 = X.length+1 by omega,show X.length-1+1 = X.length by omega] at step
  omega

theorem eq_erase (u : Nat) (X : List Nat) (A : Mat) (nd : X.Nodup) (sym : Sym X A)
    (ev : Even X A) (big : 3 ≤ X.length) (eq : N X A = jac X.length) (mem : u ∈ X) :
    (∃ v ∈ X.erase u, A u v = true) ∧
      N (X.erase u) (flipSet A (A u)) = jac (X.erase u).length ∧
      Sym (X.erase u) (flipSet A (A u)) ∧ Even (X.erase u) (flipSet A (A u)) := by
  have p := List.perm_cons_erase mem
  have n := p.nodup_iff.mp nd
  obtain ⟨s,t⟩ := perm_se p sym ev
  rw [N_perm A nd p, p.length_eq] at eq
  obtain ⟨edge, child⟩ := eq_step u _ A n s t (by rw [List.length_erase_of_mem mem]; omega) eq
  exact ⟨edge, child, step u _ A n s t⟩

#print axioms N_perm
#print axioms N_congr
#print axioms N_edgeless
#print axioms step
#print axioms step2
#print axioms recurrence
#print axioms upper
#print axioms descent
#print axioms eq_step
#print axioms eq_erase
end ABS.Diag
