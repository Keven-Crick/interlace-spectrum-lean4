module
public import InterlaceConjecture.Even
public import InterlaceConjecture.Rank

@[expose] public section
namespace ABS.Degree
open Rank Diag
private theorem par_eq {X : List Nat} {a b : Vec} (h : ∀ i ∈ X, a i = b i) :
    parity X a = parity X b := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    rw [parity,parity,h i (.head _),ih (fun j hj => h j (.tail _ hj))]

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

private def ker (X : List Nat) (A : Mat) (w : Vec) := ∀ i ∈ X, dot X (A i) w = false

private theorem zeroXor (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem ker_eq {X : List Nat} (A : Mat) {w w' : Vec}
    (h : ∀ i ∈ X, w' i = w i) (k : ker X A w) : ker X A w' := by
  intro i hi
  rw [dotArg h]; exact k i hi

private theorem pivot1 (X : List Nat) (u : Nat) (A : Mat) (hu : u ∉ X)
    (sym : Sym (u::X) A) (h1 : A u u = true) :
    KSize (u::X) A 5 ↔ KSize X (flipSet A (A u)) 5 := by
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

  apply restrict_distinct (u::X) X (ker _ A) (ker _ (flipSet A (A u))) (fun _ h => .tail _ h)
  · exact fun w k => ((pivot w).mp k).2
  · intro w k
    let z := upd w u (dot X (A u) w)
    have agree (j : Nat) (hj : j ∈ X) : z j = w j := by
      have : j ≠ u := fun e => hu (e ▸ hj)
      simp [z,upd,this]
    have eq : z u = dot X (A u) z := by rw [dotArg agree]; simp [z,upd]

    exact ⟨z,(pivot z).mpr ⟨eq,ker_eq _ agree k⟩,agree⟩
  intro w z k l h j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · rw [((pivot w).mp k).1,((pivot z).mp l).1,dotArg h]
  exact h j hj

private theorem pivot2 (X : List Nat) (u v : Nat) (A : Mat) (nd : (u::v::X).Nodup)
    (sym : Sym (u::v::X) A) (h0 : A u u = false) (he : A u v = true) :
    KSize (u::v::X) A 5 ↔ KSize X (pairStep A u v (A v v)) 5 := by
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

  apply restrict_distinct (u::v::X) X (ker _ A) (ker _ (pairStep A u v (A v v))) (fun _ h => .tail _ (.tail _ h))
  · exact fun w k => ((pivot w).mp k).2.2
  · intro w k
    let z := upd (upd w v (V w)) u (U w)
    have agree (j : Nat) (hj : j ∈ X) : z j = w j := by
      have a : j ≠ u := fun e => nd.1.2 (e ▸ hj)
      have b : j ≠ v := fun e => nd.2.1 (e ▸ hj)
      simp [z,upd,a,b]
    have p : z u = U z := by unfold U; rw [dotArg agree,dotArg agree]; simp [z,upd,U]
    have q : z v = V z := by unfold V; rw [dotArg agree]; simp [z,upd,V,Ne.symm nd.1.1]

    exact ⟨z,(pivot z).mpr ⟨p,q,ker_eq _ agree k⟩,agree⟩
  intro w z k l h j hj
  simp only [List.mem_cons] at hj
  rcases hj with rfl|rfl|hj
  · rw [((pivot w).mp k).1,((pivot z).mp l).1]; unfold U; rw [dotArg h,dotArg h]
  · rw [((pivot w).mp k).2.1,((pivot z).mp l).2.1]; unfold V; rw [dotArg h]
  exact h j hj
private theorem daOff (A : Mat) (z : Vec) {i j : Nat} (h : i ≠ j) :
    diagAdd A z i j = A i j := by
  simp [diagAdd, show (i == j) = false by simp [beq_eq_false_iff_ne,h]]

private theorem daSym {X : List Nat} {A : Mat} (sym : Sym X A) (z : Vec) :
    Sym X (diagAdd A z) := by
  intro i hi j hj
  by_cases e : i = j
  · rw [e]
  rw [daOff _ _ e, daOff _ _ (Ne.symm e), sym i hi j hj]

private theorem Kcongr {X : List Nat} (A B : Mat) (h : ∀ i ∈ X, ∀ j ∈ X, A i j = B i j) :
    KSize X A 5 = KSize X B 5 := by
  have dotEq (w : Vec) (i : Nat) (hi : i ∈ X) : dot X (A i) w = dot X (B i) w :=
    par_eq (fun j hj => by rw [h i hi j hj])
  exact propext ⟨fun ⟨l,e,n,k⟩ => ⟨l,e,n,fun w hw i hi => (dotEq w i hi).symm.trans (k w hw i hi)⟩,
    fun ⟨l,e,n,k⟩ => ⟨l,e,n,fun w hw i hi => (dotEq w i hi).trans (k w hw i hi)⟩⟩

private def bad (X : List Nat) (A : Mat) (z : Vec) := KSize X (diagAdd A z) 5

private def G (d : Nat) (X : List Nat) (f : Vec → Prop) : Prop :=
  d%2 = 0 ∧ (d = 0 ↔ ∀ z, ¬f z) ∧
    (d = 2 → ∀ z w, f z → f w → ∀ i ∈ X, z i = w i)

private def Good (X : List Nat) (A : Mat) := G (jac X.length - N X A) X (bad X A)

private theorem combine {a b : Nat} (f : Vec → Prop) (u : Nat) (X : List Nat) (c : Bool)
    (A : G a X (fun z => f (upd z u (c ^^ true))))
    (B : G b X (fun z => f (upd z u (c ^^ false)))) :
    G (a+b) (u::X) f := by
  have branch (z : Vec) : z = upd z u (c ^^ true) ∨ z = upd z u (c ^^ false) := by
    have h : z u = (c ^^ true) ∨ z u = (c ^^ false) := by cases z u <;> cases c <;> decide
    have eq (d : Bool) (e : z u = d) : z = upd z u d := by
      funext i
      simp [upd]
      intro r; rwa [r]
    exact h.imp (eq _) (eq _)
  obtain ⟨ha,ea,ua⟩ := A
  obtain ⟨hb,eb,ub⟩ := B
  refine ⟨by omega,⟨?_,?_⟩,?_⟩
  · intro h z
    rcases branch z with e|e
    · rw [e]; exact ea.mp (by omega) z
    rw [e]; exact eb.mp (by omega) z
  · intro h
    exact Nat.add_eq_zero_iff.mpr ⟨ea.mpr (fun z => h _),eb.mpr (fun z => h _)⟩
  intro h z w hz hw i hi
  rcases branch z with ez|ez <;> rcases branch w with ew|ew <;>
    rw [ez] at hz <;> rw [ew] at hw
  · have ha' : a ≠ 0 := fun r => ea.mp r z hz
    rw [ez,ew]
    rcases List.mem_cons.mp hi with rfl|hi
    · simp [upd]
    simp [upd,ua (by omega) _ _ hz hw i hi]
  · have ha' : a ≠ 0 := fun r => ea.mp r z hz
    have hb' : b ≠ 0 := fun r => eb.mp r w hw
    omega
  · have ha' : a ≠ 0 := fun r => ea.mp r w hw
    have hb' : b ≠ 0 := fun r => eb.mp r z hz
    omega
  have hb' : b ≠ 0 := fun r => eb.mp r z hz
  rw [ez,ew]
  rcases List.mem_cons.mp hi with rfl|hi
  · simp [upd]
  simp [upd,ub (by omega) _ _ hz hw i hi]

private theorem first (u : Nat) (X : List Nat) (A : Mat) (hu : u ∉ X) (sym : Sym (u::X) A) (z : Vec) :
    bad (u::X) A (upd z u (A u u ^^ true)) = bad X (flipSet A (A u)) z := by
  unfold bad
  let w := upd z u (A u u ^^ true)
  have hh : diagAdd A w u u = true := by
    simp [w,diagAdd,upd]
  rw [propext (pivot1 X u _ hu (daSym sym w) hh)]
  apply Kcongr
  intro i hi j hj
  have a : u ≠ i := fun e => hu (e.symm ▸ hi)
  have b : u ≠ j := fun e => hu (e.symm ▸ hj)
  unfold flipSet
  rw [daOff _ w a,daOff _ w b]
  simp only [diagAdd,w,upd,ite_eq_right (Ne.symm a),Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private theorem second (u v : Nat) (X : List Nat) (A : Mat) (nd : (u::v::X).Nodup)
    (sym : Sym (u::v::X) A) (he : A u v = true) (z : Vec) (b : Bool) :
    KSize (u::v::X) (diagAdd A (upd (upd z v (A v v ^^ b)) u (A u u ^^ false))) 5 =
    KSize X (diagAdd (pairStep A u v b) z) 5 := by
  have n := nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at n
  let w := upd (upd z v (A v v ^^ b)) u (A u u ^^ false)
  have h0 : diagAdd A w u u = false := by simp [diagAdd,w,upd]
  have he' : diagAdd A w u v = true := (daOff _ _ n.1.1).trans he
  have hb : diagAdd A w v v = b := by
    simp [diagAdd,w,upd,Ne.symm n.1.1]
  rw [propext (pivot2 X u v _ nd (daSym sym w) h0 he'),hb]
  apply Kcongr
  intro i hi j hj
  have a : u ≠ i := fun e => n.1.2 (e.symm ▸ hi)
  have d : u ≠ j := fun e => n.1.2 (e.symm ▸ hj)
  have c : v ≠ i := fun e => n.2.1 (e.symm ▸ hi)
  have f : v ≠ j := fun e => n.2.1 (e.symm ▸ hj)
  unfold pairStep
  rw [daOff _ w a,daOff _ w d,daOff _ w c,daOff _ w f]
  simp only [diagAdd,w,upd,ite_eq_right (Ne.symm a),ite_eq_right (Ne.symm c),
    Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private theorem joined (u v : Nat) (X : List Nat) (A : Mat) (nd : (u::v::X).Nodup)
    (sym : Sym (u::v::X) A) (ev : Even (u::v::X) A) (he : A u v = true)
    (ha : Good (v::X) (flipSet A (A u))) (hc : ∀ b, Good X (pairStep A u v b)) :
    Good (u::v::X) A := by
  have na := (List.nodup_cons.mp nd).2
  have nx := (List.nodup_cons.mp na).2
  obtain ⟨s,t⟩ := step u (v::X) A nd sym ev
  have a := (upper _ _ na s t (by simp)).1
  have d (b : Bool) : N X (pairStep A u v b) ≤ jac X.length := by
    obtain ⟨s',t',p⟩ := step2 u v X A sym ev he b
    exact (upper _ _ nx s' t' p).1
  have e : jac (u::v::X).length - N (u::v::X) A =
      (jac (v::X).length - N (v::X) (flipSet A (A u))) +
      ((jac X.length - N X (pairStep A u v true)) + (jac X.length - N X (pairStep A u v false))) := by
    rw [recurrence u v X A nd sym he]
    simp only [List.length_cons] at a ⊢
    rw [jac_rec]
    have f := d false
    have g := d true
    omega
  unfold Good
  rw [e]
  apply combine _ u _ (A u u)
  · simp only [first _ _ _ (List.nodup_cons.mp nd).1 sym]
    exact ha
  apply combine _ v _ (A v v)
  · simp only [bad, second u v X A nd sym he]
    exact hc true
  simp only [bad, second u v X A nd sym he]
  exact hc false

private theorem four {X : List Nat} {A : Mat} (a b : Nat)
    (det : ∀ w z : Vec, ker X A w → ker X A z → w a = z a → w b = z b → ∀ i ∈ X, w i = z i) :
    ¬ KSize X A 5 := by
  rintro ⟨l,len,nd,all⟩
  let f := fun w : Vec => (w a,w b)
  have n : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp nd)
    intro w z hw hz neq h
    exact neq (List.map_congr_left (det _ _ (all _ hw) (all _ hz) (Prod.mk.inj h).1 (Prod.mk.inj h).2))
  have sub : l.map f ⊆ [(false,false),(false,true),(true,false),(true,true)] := by
    rintro ⟨i,j⟩ _
    cases i <;> cases j <;> decide
  have h := n.length_le_of_subset sub
  simp [len] at h

private theorem large (a b c : Nat) (X : List Nat) (A : Mat) (nd : (a::b::c::X).Nodup)
    (h : ∀ i ∈ (a::b::c::X), ∀ j ∈ (a::b::c::X), i ≠ j → A i j = false) :
    bad (a::b::c::X) A (fun i => A i i) := by
  let v := fun x y z : Bool => fun i : Nat => if i = a then x else if i = b then y else z
  refine ⟨[v false false false,v false false true,v false true false,v true false false,
      v true true true],rfl,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    simp [v,Ne.symm nd.1.1,Ne.symm nd.1.2.1,Ne.symm nd.2.1.1]
  intro w _ i hi
  have eq : ∀ j ∈ a::b::c::X, diagAdd A (fun l => A l l) i j = false := by
    intro j hj
    by_cases e : i = j
    · subst j; simp [diagAdd]
    rw [daOff _ _ e]; exact h _ hi _ hj e
  have zero (L : List Nat) (r : Vec) (p : ∀ j ∈ L, r j = false) : dot L r w = false := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      change (r j && w j ^^ dot L r w) = false
      simp [p _ (.head _),ih (fun k hk => p _ (.tail _ hk))]
  exact zero _ _ eq

private theorem three {X : List Nat} {A : Mat} (nd : X.Nodup) (len : X.length = 3)
    (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → A i j = false) (z : Vec) (hz : bad X A z) :
    ∀ i ∈ X, z i = A i i := by
  intro i hi
  by_cases he : z i = A i i
  · exact he
  have dll : ∀ j ∈ X, diagAdd A z i j = (i == j) := by
    intro j hj
    by_cases e : i = j
    · subst j
      simp [diagAdd]
      cases e1 : z i <;> cases e2 : A i i <;> simp_all
    rw [daOff _ _ e,h i hi j hj e]
    simp [e]
  have van (w : Vec) (hw : ker X (diagAdd A z) w) : w i = false := by
    have de : dot X (diagAdd A z i) w = dot X (fun j => i == j) w :=
      par_eq (fun j hj => by rw [dll j hj])
    rw [dot_swap X (fun j => i == j),dot_delta nd hi] at de
    exact de.symm.trans (hw _ hi)
  have p := List.perm_cons_erase hi
  have size := List.length_erase_of_mem hi
  rw [len] at size
  have ex : ∃ a b, X.erase i = [a,b] := by
    generalize X.erase i = L at *
    match L with
    | [] => contradiction
    | [_] => simp at size
    | [a,b] => exact ⟨a,b,rfl⟩
    | _::_::_::_::_ => simp at size
  obtain ⟨a,b,eq⟩ := ex
  apply False.elim
  apply four (X := X) (A := diagAdd A z) a b _ hz
  intro w v hw hv ha hb j hj
  have := p.mem_iff.mp hj
  rw [eq] at this
  simp only [List.mem_cons,List.not_mem_nil,or_false] at this
  rcases this with rfl|rfl|rfl
  · rw [van w hw,van v hv]
  · exact ha
  exact hb

private theorem edgeless (X : List Nat) (A : Mat) (nd : X.Nodup) (pos : 1 ≤ X.length)
    (h : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → A i j = false) : Good X A := by
  unfold Good G
  rw [N_edgeless X A nd h]
  match X with
  | [] => contradiction
  | [a] =>
    refine ⟨by simp [jac],⟨fun _ z => four a a ?_,fun _ => by simp [jac]⟩,fun h => by simp [jac] at h⟩
    intro w z _ _ ha _ j hj
    simp at hj
    exact hj.symm ▸ ha
  | [a,b] =>
    refine ⟨by simp [jac],⟨fun _ z => four a b ?_,fun _ => by simp [jac]⟩,fun h => by simp [jac] at h⟩
    intro w z _ _ ha hb j hj
    simp at hj
    rcases hj with rfl|rfl <;> assumption
  | a::b::c::L =>
    have odd : jac (a::b::c::L).length % 2 = 1 := by
      have k := jac_succ (L.length+2)
      rw [Nat.pow_succ] at k
      change jac (L.length+2+1) % 2 = 1
      omega
    have ge (n : Nat) : 3 ≤ jac (n+3) := by
      induction n with
      | zero => decide
      | succ n ih =>
        have k := jac_rec (n+2)
        change 3 ≤ jac (n+2+2)
        change 3 ≤ jac (n+2+1) at ih
        omega
    have g : 3 ≤ jac (a::b::c::L).length := ge L.length
    refine ⟨by omega,⟨by omega,fun none => False.elim (none _ (large a b c L A nd h))⟩,?_⟩
    intro h2 z w hz hw i hi
    have len : (a::b::c::L).length = 3 := by
      cases L with
      | nil => rfl
      | cons d L =>
        have j := jac_rec (L.length+2)
        have k := ge L.length
        have small : 1 ≤ jac (L.length+2) := by
          have hpos := Nat.two_pow_pos (L.length+1)
          have t := jac_succ (L.length+1)
          rw [Nat.pow_succ] at t
          change 1 ≤ jac (L.length+1+1)
          omega
        change jac (L.length+2+2) - 1 = 2 at h2
        change 3 ≤ jac (L.length+2+1) at k
        omega
    exact (three nd len h _ hz i hi).trans (three nd len h _ hw i hi).symm

private theorem par_perm {X Y : List Nat} (a : Vec) (h : X.Perm Y) :
    parity X a = parity Y a := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [parity,parity,ih]
  | swap i j X => simp only [parity]; exact Bool.xor_left_comm _ _ _
  | trans _ _ p q => exact p.trans q

private theorem allGood (X : List Nat) (A : Mat) (nd : X.Nodup) (sym : Sym X A) (ev : Even X A)
    (pos : 1 ≤ X.length) : Good X A := by
  suffices h : ∀ n : Nat, ∀ Y : List Nat, Y.length = n → ∀ B : Mat, Y.Nodup →
      Sym Y B → Even Y B → 1 ≤ n → Good Y B from h _ X rfl A nd sym ev pos
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y len B hn sy ee p
    by_cases edge : ∃ u ∈ Y, ∃ v ∈ Y, u ≠ v ∧ B u v = true
    · obtain ⟨u,hu,v,hv,ne,e⟩ := edge
      let Z := (Y.erase u).erase v
      have hv' : v ∈ Y.erase u := by
        have q := (List.perm_cons_erase hu).mem_iff.mp hv
        exact (List.mem_cons.mp q).resolve_left (Ne.symm ne)
      have per : Y.Perm (u::v::Z) := (List.perm_cons_erase hu).trans
        ((List.perm_cons_erase hv').cons u)
      have l : Y.length = Z.length + 2 := per.length_eq
      have nd' := per.nodup_iff.mp hn
      have s : Sym (u::v::Z) B := fun i hi j hj => sy i (per.mem_iff.mpr hi) j (per.mem_iff.mpr hj)
      have t : Even (u::v::Z) B :=
        fun i hi => (par_perm _ per.symm).trans (ee i (per.mem_iff.mpr hi))
      have na := (List.nodup_cons.mp nd').2
      have nx := (List.nodup_cons.mp na).2
      obtain ⟨sf,ef⟩ := step u (v::Z) B nd' s t
      have child := ih (v::Z).length (by simp; omega) (v::Z) rfl _ na sf ef (by simp)
      have parent : Good (u::v::Z) B := by
        apply joined u v Z B nd' s t e child
        intro b
        obtain ⟨sa,ea,pa⟩ := step2 u v Z B s t e b
        exact ih Z.length (by omega) Z rfl _ nx sa ea pa
      have Bsame : bad Y B = bad (u::v::Z) B := funext fun z => propext (size_perm per _ _)
      unfold Good G
      simp only [N_perm B hn per, per.length_eq,Bsame,per.mem_iff]
      exact parent
    apply edgeless Y B hn (by omega)
    exact fun i hi j hj ne => Bool.eq_false_iff.mpr fun h => edge ⟨i,hi,j,hj,ne,h⟩

theorem equality (X : List Nat) (A : Mat) (nd : X.Nodup) (sym : Sym X A) (ev : Even X A)
    (pos : 1 ≤ X.length) : N X A = jac X.length ↔ ∀ z, ¬KSize X (diagAdd A z) 5 := by
  have h := (allGood X A nd sym ev pos).2.1
  have le := (upper X A nd sym ev pos).1
  exact (show N X A = jac X.length ↔ jac X.length - N X A = 0 by omega).trans h

theorem unique (X : List Nat) (A : Mat) (nd : X.Nodup) (sym : Sym X A) (ev : Even X A)
    (pos : 1 ≤ X.length) (eq : N X A + 2 = jac X.length) :
    ∃ z, KSize X (diagAdd A z) 5 ∧ ∀ t, KSize X (diagAdd A t) 5 → ∀ i ∈ X, t i = z i := by
  have he : ∃ z, bad X A z := by
    apply Classical.byContradiction
    intro h
    have h' := (equality X A nd sym ev pos).mpr (fun z hz => h ⟨z,hz⟩)
    omega
  obtain ⟨z,hz⟩ := he
  exact ⟨z,hz,fun t ht => (allGood X A nd sym ev pos).2.2 (by omega) t z ht hz⟩

#print axioms equality
#print axioms unique
end ABS.Degree
