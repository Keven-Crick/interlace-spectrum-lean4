module
public import InterlaceConjecture.Base
@[expose] public section

namespace ABS.Realize

/- The interlace graph of two lists, with the second obtained by stable
   sorting the first by a binary key. Entries of D include the diagonal. -/

def graph (k : Vec) : Mat :=
  fun i j => if i ≤ j then (!k i || k j) else (!k j || k i)

abbrev State := Bool × Bool
def readBit (c : Bool) (s : State) : Bool := if c then s.2 else s.1
def shift (c h : Bool) (s : State) : State :=
  (s.1 ^^ (c && h), s.2 ^^ (!c && h))
def move (c z : Bool) (s : State) : State :=
  shift c (z && readBit c s) s
def run (k z : Vec) : List Nat → State → State
  | [], s => s
  | i::l, s => run k z l (move (k i) (z i) s)

def startS (a b u o : Bool) : State := (a ^^ u, b ^^ o)
def endS (a b u o : Bool) : State := (a ^^ u ^^ o, b ^^ u)
def boundary (s : State) : State := (s.1 ^^ s.2, s.1)
abbrev values (z w : Vec) : Vec := fun i => z i && w i

def Rel (k z w : Vec) (X : List Nat) (a b : Bool) : Prop :=
  ∀ i ∈ X, w i = ((if k i then b else a) ^^ dot X (graph k i) (values z w))

def Fits (k z w : Vec) (X : List Nat) (a b : Bool) (s t : State) : Prop :=
  Rel k z w X a b ∧
  s = startS a b (parity X (values z w)) (dot X k (values z w)) ∧
  t = endS a b (parity X (values z w)) (dot X k (values z w))

theorem pcongr (l : List Nat) (x y : Vec)
    (h : ∀ i ∈ l, x i = y i) : parity l x = parity l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [parity, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem rel_step (k z w : Vec) (a b : Bool) (i : Nat) (X : List Nat)
    (less : ∀ j ∈ X, i < j) :
    Rel k z w (i::X) a b ↔
      w i = readBit (k i) (startS a b (parity (i::X) (values z w)) (dot (i::X) k (values z w))) ∧
      Rel k z w X (a ^^ (!k i && values z w i)) (b ^^ values z w i) := by
  have head : dot (i::X) (graph k i) (values z w) =
      if k i then dot (i::X) k (values z w) else parity (i::X) (values z w) := by
    split <;> rename_i h <;> apply pcongr <;> intro j hj
    all_goals
      have le : i ≤ j := by
        rcases List.mem_cons.mp hj with rfl|m
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (less j m)
      simp [graph,le,h]
  have tail (j : Nat) (hj : j ∈ X) :
      ((if k j then b else a) ^^ dot (i::X) (graph k j) (values z w)) =
      ((if k j then b ^^ values z w i else a ^^ (!k i && values z w i)) ^^
        dot X (graph k j) (values z w)) := by
    rw [show dot (i::X) (graph k j) (values z w) =
      ((graph k j i && values z w i) ^^ dot X (graph k j) (values z w)) from rfl]
    simp [graph,Nat.not_le.mpr (less j hj)]
    cases k j <;> simp
  unfold Rel
  rw [List.forall_mem_cons, head]
  apply and_congr
  · cases k i <;> simp [readBit,startS]
  · exact forall_congr' fun j => forall_congr' fun hj => by rw [tail j hj]

private theorem updateState : ∀ a b c h u o : Bool,
    shift c h (startS a b (h ^^ u) ((c && h) ^^ o)) =
      startS (a ^^ (!c && h)) (b ^^ h) u o ∧
    endS a b (h ^^ u) ((c && h) ^^ o) =
      endS (a ^^ (!c && h)) (b ^^ h) u o := by decide

private theorem cancelShift (c h : Bool) (x : State) :
    shift c h (shift c h x) = x := by
  rcases x with ⟨x,y⟩
  cases c <;> cases h <;> cases x <;> cases y <;> rfl

theorem fits_step (k z w : Vec) (a b : Bool) (s t : State) (i : Nat) (X : List Nat)
    (less : ∀ j ∈ X, i < j) :
    Fits k z w (i::X) a b s t ↔
      w i = readBit (k i) s ∧
      Fits k z w X (a ^^ (!k i && values z w i)) (b ^^ values z w i)
        (shift (k i) (values z w i) s) t := by
  obtain ⟨us,ut⟩ := updateState a b (k i) (values z w i)
    (parity X (values z w)) (dot X k (values z w))
  unfold Fits
  rw [rel_step k z w a b i X less, ←ut, ←us]
  constructor
  · rintro ⟨⟨hi,rel⟩,rfl,ht⟩
    exact ⟨hi,rel,rfl,ht⟩
  rintro ⟨hi,rel,h,ht⟩
  have hh := congrArg (shift (k i) (values z w i)) h
  rw [cancelShift,cancelShift] at hh
  subst s
  exact ⟨⟨hi,rel⟩,rfl,ht⟩

theorem replace {k z w w' : Vec} {a b : Bool} {s t : State} {X : List Nat}
    (hw : ∀ i ∈ X, w i = w' i) (fits : Fits k z w X a b s t) :
    Fits k z w' X a b s t := by
  have eq (i : Nat) (hi : i ∈ X) : values z w i = values z w' i := by simp [values,hw i hi]
  have ep := pcongr _ _ _ eq
  have ed (v : Vec) : dot X v (values z w) = dot X v (values z w') :=
    pcongr _ _ _ (fun i hi => by simp [eq i hi])
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [←hw i hi, ←ed]
    exact fits.1 i hi
  · rw [←ep,←ed]; exact fits.2.1
  · rw [←ep,←ed]; exact fits.2.2

def target (a b : Bool) (s : State) : State :=
  (s.1 ^^ s.2 ^^ b, b ^^ s.1 ^^ a)
private theorem target_step : ∀ a b x y h c : Bool,
    target (a ^^ (!c && h)) (b ^^ h) (shift c h (x,y)) =
      target a b (x,y) := by decide

theorem build (k z : Vec) (a b : Bool) (s : State) (X : List Nat)
    (ord : X.Pairwise (· < ·)) (h : run k z X s = target a b s) :
    ∃ w : Vec, Fits k z w X a b s (target a b s) := by
  induction X generalizing a b s with
  | nil =>
    rcases s with ⟨x,y⟩
    suffices ∀ a b x y : Bool, (x,y) = target a b (x,y) →
        (x,y) = startS a b false false ∧ target a b (x,y) = endS a b false false from
      ⟨fun _ => false, by simp [Rel], this a b x y h⟩
    decide
  | cons i X ih =>
    obtain ⟨lt,lt'⟩ := List.pairwise_cons.mp ord
    let v := readBit (k i) s
    let d := z i && v
    let a' := a ^^ (!k i && d)
    let b' := b ^^ d
    let s' := shift (k i) d s
    have ht : target a' b' s' = target a b s := target_step a b s.1 s.2 d (k i)
    obtain ⟨w,hw⟩ := ih a' b' s' lt' (ht.symm ▸ h)
    rw [ht] at hw
    refine ⟨upd w i v, (fits_step _ _ _ _ _ _ _ _ _ lt).mpr ⟨by simp [upd,v],?_⟩⟩
    rw [show values z (upd w i v) i = d by simp [values,upd,d]]
    apply replace (w:=w) _ hw
    intro j hj
    simp [upd,Ne.symm (Nat.ne_of_lt (lt j hj))]

theorem valid (k z w : Vec) (a b : Bool) (s t : State) (X : List Nat)
    (ord : X.Pairwise (· < ·)) (h : Fits k z w X a b s t) :
    run k z X s = t ∧ (s = (false,false) → ∀ i ∈ X, w i = false) := by
  induction X generalizing a b s with
  | nil =>
    simp [Fits,parity,dot,startS,endS,Rel] at h
    simp [run,h]
  | cons i X ih =>
    obtain ⟨lt,lt'⟩ := List.pairwise_cons.mp ord
    obtain ⟨hv,hw⟩ := (fits_step _ _ _ _ _ _ _ _ _ lt).mp h
    rw [show values z w i = (z i && readBit (k i) s) by simp [values,hv]] at hw
    obtain ⟨res,forced⟩ := ih _ _ _ lt' hw
    refine ⟨res,?_⟩
    rintro rfl
    rw [List.forall_mem_cons]
    exact ⟨by simp [hv,readBit], forced (by simp [readBit,shift])⟩

def Test (f : State → State) := ∀ s, f s = boundary s → s = (false,false)

theorem free_iff (k z : Vec) (X : List Nat) (ord : X.Pairwise (· < ·)) :
    Free X (graph k) z ↔ Test (run k z X) := by
  constructor
  · intro h s hs
    obtain ⟨w,hw⟩ := build k z false false s X ord (by simpa [target,boundary] using hs)
    have f := h w (fun i hi => by simpa using! (hw.1 i hi).symm)
    have pp : ∀ x : Vec, (∀ i ∈ X, x i = false) → parity X x = false := by
      clear hw f hs h ord
      induction X with
      | nil => exact fun _ _ => rfl
      | cons i X ih =>
        intro x hx
        simp [parity,hx i (by simp),ih x fun j hj => hx j (by simp [hj])]
    have u := pp (values z w) (fun i hi => by simp [values,f i hi])
    have o : dot X k (values z w) = false :=
      pp _ (fun i hi => by simp [values,f i hi])
    rw [hw.2.1,u,o]; rfl
  intro test w hw
  let s : State := (parity X (values z w), dot X k (values z w))
  have fit : Fits k z w X false false s (boundary s) := by
    refine ⟨fun i hi => ?_,by simp [startS,s],by simp [boundary,s,endS]⟩
    simpa using! (hw i hi).symm
  obtain ⟨h,finish⟩ := valid _ _ _ _ _ _ _ _ ord fit
  exact finish (test s h)

/- The two elementary shears permute the three nonzero states. There
   are six transformations to track when counting the boundary test. -/

def act (p : Fin 6) (s : State) : State :=
  let (x,y) := s
  match p.val with
  | 0 => (x,y)
  | 1 => (x ^^ y,y)
  | 2 => (y,x)
  | 3 => (y,x ^^ y)
  | 4 => (x ^^ y,x)
  | _ => (x,x ^^ y)

def next (c : Bool) (p : Fin 6) : Fin 6 :=
  if c then
    match p.val with
    | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | _ => 3
  else ⟨5-p.val,by omega⟩

private theorem act_step : ∀ (c : Bool) (p : Fin 6) (x y : Bool),
    move c true (act p (x,y)) = act (next c p) (x,y) := by decide
private theorem nextTwice : ∀ (c : Bool) (p : Fin 6), next c (next c p) = p := by decide

noncomputable def score (X : List Nat) (k : Vec) (p : Fin 6) :=
  tally X fun z => bit (Test (fun s => run k z X (act p s)))

private theorem tally_add (X : List Nat) (f g : Vec → Nat) :
    (tally X fun z => f z + g z) = tally X f + tally X g := by
  induction X generalizing f g with
  | nil => rfl
  | cons i X ih =>
    simp only [tally]
    rw [←ih]
    apply congrArg (tally X)
    funext
    omega

private theorem run_upd (X : List Nat) (i : Nat) (h : i ∉ X)
    (k z : Vec) (b : Bool) (s : State) :
    run k (upd z i b) X s = run k z X s := by
  induction X generalizing s with
  | nil => rfl
  | cons j X ih =>
    have ne : j ≠ i := by intro e; subst i; simp at h
    simp only [run,ih (fun m => h (by simp [m]))]
    simp [upd,ne]

theorem score_cons (i : Nat) (X : List Nat) (k : Vec) (p : Fin 6) (h : i ∉ X) :
    score (i::X) k p = score X k p + score X k (next (k i) p) := by
  unfold score
  rw [tally,←tally_add]
  apply congrArg (tally X)
  funext z
  have hf (s : State) : run k (upd z i false) (i::X) (act p s) = run k z X (act p s) := by
    rw [run,run_upd _ _ h]
    simp [move,shift,upd]
  have ht (s : State) : run k (upd z i true) (i::X) (act p s) =
      run k z X (act (next (k i) p) s) := by
    rw [run,run_upd _ _ h,show upd z i true i = true by simp [upd]]
    rw [act_step (k i) p s.1 s.2]
  simp only [hf,ht]

def winning (p : Fin 6) : Bool := p == 0 || p == 3
private theorem wins : ∀ (p : Fin 6),
    (∀ x y : Bool, act p (x,y) = boundary (x,y) → (x,y) = (false,false)) ↔
    winning p = true := by decide

theorem score_nil (k : Vec) (p : Fin 6) :
    score [] k p = (winning p).toNat := by
  have h : Test (act p) ↔ winning p = true := by
    rw [← wins]
    constructor
    · exact fun hp x y => hp (x,y)
    · exact fun hp s => hp s.1 s.2
  change bit (Test (act p)) = _
  unfold bit
  simp only [h]
  cases winning p <;> decide

def key (n r : Nat) (i : Nat) := (min (n-i) r % 2 == 0)
def bonus (c : Bool) (p : Fin 6) : Nat :=
  if c then (p == 3 || p == 5).toNat else (p != 1 && p != 4).toNat
def cost (c : Bool) := if c then 1 else (2 : Nat)

private theorem extra : ∀ (c : Bool) (p : Fin 6),
    3 * (bonus (!c) p + bonus (!c) (next c p)) + cost c =
      3 * bonus c p + 2 * cost (!c) := by decide

theorem alternating (n r m i : Nat) (sum : i + m = n) (le : m ≤ r) (pos : 1 ≤ m)
    (p : Fin 6) :
    3 * score (List.range' i m) (key n r) p + cost (m%2 == 0) =
      2^m + 3 * bonus (m%2 == 0) p := by
  induction m generalizing i p with
  | zero => omega
  | succ m ih =>
    rw [List.range'_succ,score_cons]
    · have keyi : key n r i = ((m+1)%2 == 0) := by
        unfold key
        rw [show n-i = m+1 by omega,Nat.min_eq_left le]
      rw [keyi]
      by_cases z : m = 0
      · subst m
        simp only [List.range'_zero,score_nil]
        exact (by decide : ∀ p : Fin 6,
          3 * ((winning p).toNat + (winning (next false p)).toNat) + cost false =
            2^1 + 3 * bonus false p) p
      let c := ((m+1)%2 == 0)
      have flip : (m%2 == 0) = !c := by
        unfold c
        by_cases e : m%2 = 0
        · simp [e,show (m+1)%2 = 1 by omega]
        simp [e,show (m+1)%2 = 0 by omega]
      have a := ih (i+1) (by omega) (by omega) (by omega) p
      have b := ih (i+1) (by omega) (by omega) (by omega) (next c p)
      rw [flip] at a b
      have d := extra c p
      rw [Nat.pow_succ]
      change 3 * (_ + score _ _ (next c p)) + cost c = _ + 3 * bonus c p
      omega
    intro h
    obtain ⟨j,_,hj⟩ := List.mem_range'.mp h
    omega

private theorem score_repeat (i : Nat) (X : List Nat) (k : Vec) (p : Fin 6)
    (hi : i ∉ (i+1)::X) (hj : i+1 ∉ X) (eq : k i = k (i+1)) :
    score (i::(i+1)::X) k p = 2 * score ((i+1)::X) k p := by
  rw [score_cons _ _ _ _ hi, score_cons _ _ _ _ hj, score_cons _ _ _ _ hj, eq, nextTwice]
  omega

theorem padded (n r d i : Nat) (sum : i + (r + d) = n) (pos : 1 ≤ r) :
    score (List.range' i (r+d)) (key n r) 0 = 2^d * jac r := by
  induction d generalizing i with
  | zero =>
    have h := alternating n r r i sum (Nat.le_refl _) pos 0
    unfold jac
    by_cases hr : r % 2 = 0
    · simp [hr,cost,bonus] at h
      simp only [Nat.pow_zero,Nat.one_mul,hr,Nat.add_zero]
      omega
    simp [hr,cost,bonus] at h
    simp only [Nat.pow_zero,Nat.one_mul]
    rw [show r%2 = 1 by omega,←h]
    exact (Nat.mul_div_cancel_left _ (by decide : 0 < 3)).symm
  | succ d ih =>
    have eq : key n r i = key n r (i+1) := by
      unfold key
      rw [Nat.min_eq_right (by omega : r ≤ n-i),
          Nat.min_eq_right (by omega : r ≤ n-(i+1))]
    have hdup : score (List.range' i (r+d.succ)) (key n r) 0 =
        2 * score (List.range' (i+1) (r+d)) (key n r) 0 := by
      rw [show r+d.succ = (r+d)+1 by omega,List.range'_succ,show r+d = (r+d-1)+1 by omega,List.range'_succ]
      apply score_repeat _ _ _ _ _ _ eq
      · intro m
        rcases List.mem_cons.mp m with e|m
        · omega
        obtain ⟨j,_,hj⟩ := List.mem_range'.mp m
        omega
      · intro m
        obtain ⟨j,_,hj⟩ := List.mem_range'.mp m
        omega
    rw [hdup,ih (i+1) (by omega),Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]

def Circle (U : List Nat) (D : Mat) : Prop :=
  ∃ left right : Nat → Nat,
    (∀ i ∈ U, left i < right i) ∧
    (∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      left i ≠ left j ∧ right i ≠ right j ∧ left i ≠ right j ∧
      (D i j = true ↔
       (left i < left j ∧ left j < right i ∧ right i < right j) ∨
       (left j < left i ∧ left i < right j ∧ right j < right i)))

theorem circle_graph (n : Nat) (k : Vec) : Circle (List.range n) (graph k) := by
  refine ⟨id,fun i => if k i then n+n+i else n+i,?_,?_⟩
  · intro i hi
    have := List.mem_range.mp hi
    simp only [id]
    split <;> omega
  intro i hi j hj ne
  have il := List.mem_range.mp hi
  have jl := List.mem_range.mp hj
  cases x : k i <;> cases y : k j <;> simp [graph,id,x,y] <;> omega

theorem attain (r n : Nat) (pos : 1 ≤ r) (le : r ≤ n) :
    ∃ U : List Nat, ∃ D : Mat, U.Nodup ∧ U.length = n ∧ Sym U D ∧ UnitDiag U D ∧
      Circle U D ∧ q U D = 2^(n-r)*jac r := by
  let k := key n r
  refine ⟨List.range n,graph k,List.nodup_range,List.length_range,?_,?_,circle_graph n k,?_⟩
  · intro i _ j _
    unfold graph
    rcases Nat.lt_trichotomy i j with h|rfl|h
    · simp [Nat.le_of_lt h,Nat.not_le.mpr h]
    · rfl
    simp [Nat.le_of_lt h,Nat.not_le.mpr h]
  · intro i _
    cases h : k i <;> simp [graph,h]
  have count : q (List.range n) (graph k) = score (List.range n) k 0 := by
    unfold q score
    apply congrArg (tally _)
    funext z
    exact congrArg bit (propext (free_iff k z _ List.pairwise_lt_range))
  have hp := padded n r (n-r) 0 (by omega) pos
  rw [show r + (n-r) = n by omega, ← List.range_eq_range'] at hp
  exact count.trans hp

#print axioms attain
end ABS.Realize
