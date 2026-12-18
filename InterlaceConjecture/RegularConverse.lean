module
public import InterlaceConjecture.Regular
public import InterlaceConjecture.Even
@[expose] public section
namespace ABS.Structure

variable {X : List Nat} {A : Mat} {u v w : Nat}

private theorem includes (_hu : u ∈ X) (uv : u ≠ v) (adj : A u v = true)
    (hv : v ∈ X) : v ∈ X.filter (off A u) := by
  simp [hv,off,bne_iff_ne,uv,adj]

private theorem twins (deg : Two X A) (hu : u ∈ X)
    (hv : v ∈ X) (hw : w ∈ X) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (av : A u v = true) (aw : A u w = true)
    (i : Nat) (hi : i ∈ X) (e : A u i = true) : i = u ∨ i = v ∨ i = w := by
  by_cases iu : i = u
  · exact .inl iu
  by_cases iv : i = v
  · exact .inr (.inl iv)
  by_cases iw : i = w
  · exact .inr (.inr iw)
  have nd : [i,v,w].Nodup := by simp [iv,iw,vw]
  have sub : [i,v,w] ⊆ X.filter (off A u) := by
    simp only [List.cons_subset]
    exact ⟨includes hu (Ne.symm iu) e hi,includes hu uv av hv,includes hu uw aw hw,by simp⟩
  have b := nd.length_le_of_subset sub
  simp [deg u hu] at b

private theorem no_triangle (nd : X.Nodup) (sy : Sym X A)
    (cy : Cycle X A) (size : 4 ≤ X.length) (hu : u ∈ X) (hv : v ∈ X)
    (hw : w ∈ X) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (av : A u v = true) (aw : A u w = true) : A v w = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  let c : Vec := fun i => decide (i = u ∨ i = v ∨ i = w)
  have closed (i : Nat) (hi : i ∈ X) (j : Nat) (hj : j ∈ X) (ij : A i j = true)
      (ci : c i = true) : c j = true := by
    simp only [c,decide_eq_true_eq] at ci ⊢
    rcases ci with rfl|rfl|rfl
    · exact twins cy.1 hu hv hw uv uw vw av aw _ hj ij
    · have h := twins cy.1 hv hu hw (Ne.symm uv) vw uw ((sy _ hv _ hu).trans av) e _ hj ij
      grind
    · have h := twins cy.1 hw hu hv (Ne.symm uw) (Ne.symm vw) uv
        ((sy _ hw _ hu).trans aw) ((sy _ hw _ hv).trans e) _ hj ij
      grind
  have keep (i : Nat) (hi : i ∈ X) (j : Nat) (hj : j ∈ X)
      (ij : A i j = true) : c i = c j := by
    have h₁ := closed _ hi _ hj ij
    have h₂ := closed _ hj _ hi ((sy _ hj _ hi).trans ij)
    cases wx : c i <;> cases wy : c j <;> simp [wx,wy] at *
  have sub : X ⊆ [u,v,w] := by
    intro i hi
    have h := cy.2 c keep i hi u hu
    simpa [c] using h
  have := nd.length_le_of_subset sub
  simp at this
  omega

private theorem across (nd : (u::X).Nodup) (sy : Sym (u::X) A)
    (cy : Cycle (u::X) A) (size : 3 ≤ X.length)
    (hv : v ∈ X) (hw : w ∈ X) (vw : v ≠ w)
    (av : A u v = true) (aw : A u w = true) : A v w = false := by
  have hu := (List.nodup_cons.mp nd).1
  exact no_triangle nd sy cy (by simp; omega) (.head _) (.tail _ hv) (.tail _ hw)
    (fun e => hu (e.symm ▸ hv)) (fun e => hu (e.symm ▸ hw)) vw av aw

private theorem via (nd : (u::X).Nodup) (sy : Sym (u::X) A)
    (cy : Cycle (u::X) A) (size : 3 ≤ X.length) :
    Connected X (flipSet A (A u)) := by
  intro c keep i hi j hj
  have deg := cy.1 u (.head _)
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (by rw [deg]; decide :
    0 < ((u::X).filter (off A u)).length)
  have hv' : v ∈ X ∧ A u v = true := by
    simp [off,bne_iff_ne] at hv
    grind
  have agree (k : Nat) (hk : k ∈ X) (adj : A u k = true) : c v = c k := by
    by_cases e : v = k
    · rw [e]
    exact keep v hv'.1 k hk (by
      simp [flipSet,hv'.2,adj,across nd sy cy size hv'.1 hk e hv'.2 adj])
  let d : Vec := upd c u (c v)
  have du : d u = c v := by simp [d,upd]
  have eq (k : Nat) (hk : k ∈ X) : d k = c k := by
    have h : k ≠ u := fun e => (List.nodup_cons.mp nd).1 (e ▸ hk)
    simp [d,upd,h]
  rw [← eq _ hi, ← eq _ hj]
  apply cy.2 d _ i (.tail _ hi) j (.tail _ hj)
  intro a ma b mb edge
  rcases List.mem_cons.mp ma with rfl|ha
  · rcases List.mem_cons.mp mb with rfl|hb
    · rfl
    rw [du,eq _ hb,agree _ hb edge]
  rcases List.mem_cons.mp mb with rfl|hb
  · rw [eq _ ha,du,agree _ ha ((sy _ (.head _) _ (.tail _ ha)).trans edge)]
  rw [eq _ ha,eq _ hb]
  by_cases e : a = b
  · rw [e]
  apply keep a ha b hb
  cases aa : A u a <;> cases ab : A u b <;> simp [flipSet,edge,aa,ab]
  rw [across nd sy cy size ha hb e aa ab] at edge
  contradiction

private theorem filter_erase_len (X : List Nat) (u : Nat) (v : Vec) (hu : u ∈ X) :
    (X.filter v).length = ((X.erase u).filter v).length + (if v u then 1 else 0) := by
  rw [((List.perm_cons_erase hu).filter v).length_eq,List.filter_cons]
  split <;> simp

private theorem deg_step (nd : (u::X).Nodup) (sy : Sym (u::X) A) (cy : Cycle (u::X) A)
    (size : 3 ≤ X.length) : Two X (flipSet A (A u)) := by
  intro i hi
  have d := cy.1 i (.tail _ hi)
  have hu := (List.nodup_cons.mp nd).1
  have ui : u ≠ i := fun e => hu (e.symm ▸ hi)
  have eq : A i u = A u i := sy _ (.tail _ hi) _ (.head _)
  rw [List.filter_cons, show off A i u = A u i by simp [off,eq,bne_iff_ne,Ne.symm ui]] at d
  cases adj : A u i
  · have same : off (flipSet A (A u)) i = off A i := by
      funext j
      simp [off,flipSet,adj]
    simpa only [same, adj,Bool.false_eq_true,↓reduceIte] using
      (show ((if A u i then u::(X.filter (off A i)) else X.filter (off A i))).length = 2 from d)
  have deg : (X.filter (off A u)).length = 2 := by simpa [off] using cy.1 u (.head _)
  have ex : ∃ j ∈ X.filter (off A u), j ≠ i := by
    apply Classical.byContradiction
    intro no
    have sub : X.filter (off A u) ⊆ [i] := by
      intro j hj
      simp
      exact Classical.byContradiction (fun ne => no ⟨j,hj,ne⟩)
    have le := (List.filter_sublist.nodup (List.nodup_cons.mp nd).2).length_le_of_subset sub
    simp [deg] at le
  obtain ⟨j,hj,ji⟩ := ex
  have ⟨mj,uj,aj⟩ : j ∈ X ∧ u ≠ j ∧ A u j = true := by simpa [off] using hj
  have neg := across nd sy cy size hi mj (Ne.symm ji) adj aj
  have exj : off (flipSet A (A u)) i j = true := by
    simp [off,bne_iff_ne,Ne.symm ji,flipSet,adj,aj,neg]
  have nij : off A i j = false := by simp [off,neg]
  have other : (X.erase j).filter (off (flipSet A (A u)) i) = (X.erase j).filter (off A i) := by
    apply List.filter_congr
    intro x hx
    by_cases xi : x = i
    · subst x; simp [off]
    have mx := List.mem_of_mem_erase hx
    have nx : A u x = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      have h := twins cy.1 (.head _) (.tail _ hi) (.tail _ mj)
        ui uj (Ne.symm ji) adj aj x (.tail _ mx) e
      rcases h with rfl|rfl|rfl
      · exact hu mx
      · exact xi rfl
      · exact (List.nodup_cons.mp nd).2.not_mem_erase hx
    simp [off,flipSet,nx]
  rw [filter_erase_len X j _ mj,other,exj]
  simp only [adj,↓reduceIte,List.length_cons] at d
  rw [filter_erase_len X j _ mj,nij] at d
  simpa using d

theorem smooth_cycle (nd : (u::X).Nodup) (sy : Sym (u::X) A) (cy : Cycle (u::X) A)
    (size : 3 ≤ X.length) : Cycle X (flipSet A (A u)) :=
  ⟨deg_step nd sy cy size,via nd sy cy size⟩

private theorem split_degree (X : List Nat) (A : Mat) (z : Vec) (i : Nat)
    (all : ∀ j ∈ X, z j = true) (zi : z i = true) :
    (X.filter (off A i)).length + (X.filter (off (flipSet A z) i)).length + X.count i =
    X.length := by
  induction X with
  | nil => rfl
  | cons j X ih =>
    specialize ih (fun k hk => all k (by simp [hk]))
    have zj := all j (by simp)
    by_cases ij : i = j
    · subst j
      rw [List.count_cons_self,List.length_cons,List.filter_cons,List.filter_cons]
      simp only [show off A i i = false by simp [off],
        show off (flipSet A z) i i = false by simp [off],Bool.false_eq_true,↓reduceIte]
      omega
    have h : off (flipSet A z) i j = !off A i j := by
      simp [off,flipSet,show (i != j) = true by simp [ij],zi,zj]
    rw [List.count_cons_of_ne (Ne.symm ij),List.length_cons,List.filter_cons,List.filter_cons,h]
    cases d : off A i j <;> simp <;> omega

private theorem mono_count (nd : X.Nodup) (deg : Two X A)
    (c : Vec) (keep : ∀ i ∈ X, ∀ j ∈ X, A i j = true → c i = c j)
    (i : Nat) (hi : i ∈ X) : 3 ≤ (X.filter fun j => c i == c j).length := by
  have own : i ∉ X.filter (off A i) := by simp [off]
  have nodup := List.nodup_cons.mpr ⟨own,List.filter_sublist.nodup nd⟩
  have sub : i::X.filter (off A i) ⊆ X.filter (fun j => c i == c j) := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · simp [hi]
    obtain ⟨mem,o⟩ := List.mem_filter.mp hj
    have adj : A i j = true := (Bool.and_eq_true_iff.mp o).2
    exact List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (keep i hi j mem adj)⟩
  have := nodup.length_le_of_subset sub
  simpa [deg i hi] using this

private theorem partition (X : List Nat) (c : Vec) (a b : Bool) (ne : a ≠ b) :
    (X.filter (fun j => a == c j)).length + (X.filter (fun j => b == c j)).length = X.length := by
  induction X with
  | nil => rfl
  | cons j X ih =>
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    cases a <;> cases b <;> cases c j <;> simp at ih ne ⊢ <;> omega

theorem five_complement (nd : X.Nodup) (deg : Two X A)
    (size : X.length = 5) (z : Vec) (all : ∀ i ∈ X, z i = true) :
    Cycle X (flipSet A z) := by
  have two : Two X (flipSet A z) := by
    intro i hi
    have h := split_degree X A z i all (all i hi)
    rw [deg i hi,nd.count,ite_eq_left hi,size] at h
    omega
  refine ⟨two,?_⟩
  intro c keep i hi j hj
  apply Classical.byContradiction
  intro ne
  have a := mono_count nd two c keep i hi
  have b := mono_count nd two c keep j hj
  have h := partition X c _ _ ne
  omega

private theorem cycle_perm {Y : List Nat} (p : X.Perm Y) (cy : Cycle X A) : Cycle Y A := by
  refine ⟨fun i hi => ?_,?_⟩
  · rw [← (p.filter (off A i)).length_eq]
    exact cy.1 i (p.mem_iff.mpr hi)
  intro c keep i hi j hj
  exact cy.2 c (fun u hu v hv => keep u (p.mem_iff.mp hu) v (p.mem_iff.mp hv))
    i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj)

private theorem edge_neighbor {L : List Nat} (cy : Cycle L A)
    (hu : u ∈ L) (hv : v ∈ L) (uv : u ≠ v) (av : A u v = true)
    (i j : Nat) (hi : i ∈ L) (hj : j ∈ L)
    (ui : u ≠ i) (uj : u ≠ j) (vi : v ≠ i) (vj : v ≠ j) (ij : i ≠ j) :
    (A u i && A u j) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ⟨ai,aj⟩ := Bool.and_eq_true_iff.mp h
  have t := twins cy.1 hu hv hi uv ui vi av ai j hj aj
  rcases t with e|e|e
  · exact uj e.symm
  · exact vj e.symm
  · exact ij e.symm

private theorem second_smooth (nd : (u::v::X).Nodup)
    (sy : Sym (u::v::X) A) (cy : Cycle (u::v::X) A)
    (av : A u v = true) (b : Bool) :
    N X (Diag.pairStep A u v b) =
    N X (flipSet (flipSet A (A u)) (flipSet A (A u) v)) := by
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨⟨uv,nu⟩,nv,nd⟩ := nd
  apply Diag.N_congr _ _ _ nd
  intro i hi j hj ij
  have ui : u ≠ i := fun e => nu (e.symm ▸ hi)
  have uj : u ≠ j := fun e => nu (e.symm ▸ hj)
  have vi : v ≠ i := fun e => nv (e.symm ▸ hi)
  have vj : v ≠ j := fun e => nv (e.symm ▸ hj)
  have a := edge_neighbor cy (.head _) (.tail _ (.head _)) uv av i j (by simp [hi]) (by simp [hj])
    ui uj vi vj ij
  have d := edge_neighbor cy (.tail _ (.head _)) (.head _) (Ne.symm uv)
    ((sy _ (.tail _ (.head _)) _ (.head _)).trans av) i j (by simp [hi]) (by simp [hj])
    vi vj ui uj ij
  simp only [flipSet,Diag.pairStep,av,Bool.true_and,Bool.and_assoc,a,d,
    Bool.and_xor_distrib_left,Bool.and_xor_distrib_right,Bool.and_false,
    Bool.false_xor,Bool.xor_assoc,Bool.xor_comm]

private theorem parity_perm {Y : List Nat} (p : X.Perm Y) (z : Vec) :
    parity X z = parity Y z := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [parity,parity,ih]
  | swap i j l => simp only [parity,Bool.xor_left_comm]
  | trans _ _ a b => exact a.trans b

private theorem small_max (nd : X.Nodup) (ev : Even X A)
    (sz : 0 < X.length) (sm : X.length ≤ 2) : N X A = jac X.length := by
  obtain ⟨u,X,rfl⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp sz)
  cases X with
  | nil =>
    rw [Diag.N_edgeless _ _ nd (by simp)]
    change 1 = jac 1; decide
  | cons v X =>
    have e : X = [] := by simpa using sm
    subst X
    rw [Diag.N_edgeless _ _ nd]
    · change 1 = jac 2; decide
    have h := ev u (by simp)
    have k := ev v (by simp)
    simp only [parity,Bool.xor_false] at h k
    have a : A u v = false := by cases a : A u u <;> cases b : A u v <;> simp [a,b] at h ⊢
    have d : A v u = false := by cases a : A v u <;> cases b : A v v <;> simp [a,b] at k ⊢
    simp [a,d]

private theorem select_edge (sz : 3 ≤ X.length) (cy : Cycle X A) :
    ∃ u v L, X.Perm (u::v::L) ∧ A u v = true := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos (show 0 < X.length by omega)
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (show 0 < (X.filter (off A u)).length by
    rw [cy.1 _ hu]; decide)
  have ⟨mem,ne,av⟩ : v ∈ X ∧ u ≠ v ∧ A u v = true := by simpa [off] using hv
  have mem' := (List.mem_erase_of_ne (Ne.symm ne)).mpr mem
  exact ⟨u,v,_,(List.perm_cons_erase hu).trans ((List.perm_cons_erase mem').cons u),av⟩

private theorem maximal_aux (n : Nat) (X : List Nat) (A : Mat) (len : X.length = n)
    (nd : X.Nodup) (sy : Sym X A) (ev : Even X A) (pos : 0 < n)
    (cy : 3 ≤ n → Cycle X A) : N X A = jac n := by
  by_cases big : 3 ≤ n
  · obtain ⟨u,v,L,p,av⟩ := select_edge (by omega : 3 ≤ X.length) (cy big)
    have k : L.length + 2 = n := p.length_eq.symm.trans len
    have nd' := p.nodup_iff.mp nd
    have symm : Sym (u::v::L) A :=
      fun i hi j hj => sy _ (p.mem_iff.mpr hi) _ (p.mem_iff.mpr hj)
    have even : Even (u::v::L) A := by
      intro i hi
      rw [← parity_perm p]
      exact ev _ (p.mem_iff.mpr hi)
    have cyc := cycle_perm p (cy big)
    have ha := Diag.step u _ _ nd' symm even
    have n1 := (List.nodup_cons.mp nd').2
    have hb := Diag.step v _ _ n1 ha.1 ha.2
    have n2 := (List.nodup_cons.mp n1).2
    have c₁ (lg : 3 ≤ L.length+1) : Cycle (v::L) (flipSet A (A u)) :=
      smooth_cycle nd' symm cyc lg
    have c₂ (lg : 3 ≤ L.length) :
        Cycle L (flipSet (flipSet A (A u)) (flipSet A (A u) v)) :=
      smooth_cycle n1 ha.1 (c₁ (by omega)) lg
    have a := maximal_aux (L.length+1) (v::L) _ rfl n1 ha.1 ha.2 (by omega) c₁
    have b := maximal_aux L.length L _ rfl n2 hb.1 hb.2 (by omega) c₂
    rw [Diag.N_perm A nd p,Diag.recurrence _ _ _ _ nd' symm av,
      second_smooth nd' symm cyc av false,second_smooth nd' symm cyc av true,a,b,← k,Diag.jac_rec]
    omega
  rw [← len]
  exact small_max nd ev (by omega) (by omega)
termination_by n
decreasing_by all_goals omega

theorem cycle_maximal (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (size : 3 ≤ X.length) (cy : Cycle X A) : N X A = jac X.length :=
  maximal_aux X.length X A rfl nd sy ev (by omega) (fun _ => cy)

theorem cycle_iff (nd : X.Nodup) (sy : Sym X A) (ev : Even X A)
    (size : 3 ≤ X.length) : N X A = jac X.length ↔ Cycle X A :=
  ⟨maximizing_cycle Diag.eq_erase nd sy ev size,cycle_maximal nd sy ev size⟩

theorem cycle_flip_iff (nd : X.Nodup) (sy : Sym X A) (v : Vec)
    (odd : parity X v = true) (a : Cycle X A) :
    Cycle X (flipSet A v) ↔
      (X.filter v).length = 1 ∨ (X.length = 5 ∧ ∀ i ∈ X, v i = true) := by
  refine ⟨fun b => cycle_flip nd sy v odd a b.1,?_⟩
  rintro (sm|big)
  · have eq (i : Nat) (hi : i ∈ X) (j : Nat) (hj : j ∈ X) (ne : i ≠ j) :
        flipSet A v i j = A i j := by
      by_cases iv : v i = true
      · by_cases jv : v j = true
        · have d : [i,j].Nodup := by simp [ne]
          have sub : [i,j] ⊆ X.filter v := by simp [List.cons_subset,hi,hj,iv,jv]
          have := d.length_le_of_subset sub
          simp [sm] at this
        simp [flipSet,jv]
      simp [flipSet,iv]
    constructor
    · intro i hi
      have fd : X.filter (off (flipSet A v) i) = X.filter (off A i) := by
        apply List.filter_congr
        intro j hj
        by_cases ne : i = j
        · subst j; simp [off]
        simp [off,eq _ hi _ hj ne]
      rw [fd,a.1 i hi]
    intro c keep
    apply a.2 c
    intro i hi j hj adj
    by_cases ne : i = j
    · rw [ne]
    exact keep i hi j hj ((eq _ hi _ hj ne).trans adj)
  exact five_complement nd a.1 big.1 v big.2

#print axioms cycle_iff
#print axioms cycle_flip_iff
#print axioms five_complement
end ABS.Structure
