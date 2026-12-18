module
public import InterlaceConjecture.Pair
public import InterlaceConjecture.Even
public import InterlaceConjecture.Attain
@[expose] public section
namespace ABS
open Rank Average Pairs
variable {U X Y : List Nat} {D E : Mat} {V : Nat → Vec}
theorem terms (nd : U.Nodup) (pos : 1 ≤ U.length)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) (z : Vec) :
    N X (aux Y E V z) ≤ jac X.length ∧ N X (aux Y E V z) % 2 = 1 := by
  have h := valid Y f.symm f.even f.odd z
  exact Diag.upper X _ (List.nodup_append.mp (nd.perm p)).1 h.1 h.2 (positive pos p f)

theorem dichotomy (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) :
    q U D ≤ 2^Y.length * (jac X.length-1) ∨
    (q U D = 2^Y.length * jac X.length ∧
     (∀ j ∈ Y, Allowed X (V j)) ∧ ∀ z, N X (aux Y E V z) = jac X.length) := by
  rw [lemma6 nd sym p f]
  by_cases low : tally Y (fun z => N X (aux Y E V z)) ≤ 2^Y.length * (jac X.length-1)
  · exact .inl low
  obtain ⟨nx,ny,_⟩ := List.nodup_append.mp (nd.perm p)
  have h := terms nd pos p f
  have good := forced Diag.eq_erase nx ny f.symm f.even f.odd h (Nat.lt_of_not_ge low)
  have hi := uniform Diag.N_congr nx ny good h (Nat.lt_of_not_ge low)
  exact .inr ⟨by simp only [hi,Sum.const],good,hi⟩

theorem extrema (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) :
    q U D ≤ 2^Y.length * jac X.length := by
  have h := Sum.le Y (f:=fun z => N X (aux Y E V z)) (g:=fun _ => jac X.length)
    (fun z => (terms nd pos p f z).1)
  rwa [Sum.const, ← lemma6 nd sym p f] at h

theorem jac_eq (r : Nat) (pos : 1 ≤ r) :
    3*jac r + 1 = 2^r + 2*(r%2) := by
  cases r with
  | zero => contradiction
  | succ r => exact Diag.jac_succ r
theorem rank_spectrum (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (p : U.Perm (X++Y)) (f : Frame X Y D E V) (hi : 2^U.length < 3*q U D) :
    X.length % 2 = 1 ∧ 3*q U D = 2^U.length + 2^Y.length := by
  have hx := positive pos p f
  have j := jac_eq X.length hx
  have len := p.length_eq
  rw [List.length_append] at len
  have pow : 2^U.length = 2^Y.length * 2^X.length := by
    rw [len,Nat.add_comm,Nat.pow_add]
  rw [pow] at hi ⊢
  have big : ∀ a, q U D ≤ 2^Y.length * a → 2^X.length < 3*a := by
    intro a ha
    apply Nat.lt_of_not_ge
    intro small
    have b := Nat.mul_le_mul_left (2^Y.length) small
    rw [Nat.mul_left_comm _ 3] at b
    exact Nat.not_le_of_gt hi (Nat.le_trans (Nat.mul_le_mul_left _ ha) b)
  have high := big _ (extrema nd pos sym p f)
  have odd : X.length % 2 = 1 := by omega
  rcases dichotomy nd pos sym p f with h | ⟨eq,_⟩
  · have below (a b c : Nat) (h₁ : 3*a+1=b+2*(c%2)) : 3*(a-1) ≤ b := by omega
    exact False.elim (Nat.not_le_of_gt (big _ h) (below _ _ _ j))
  refine ⟨odd,?_⟩
  rw [eq,Nat.mul_left_comm 3, show 3*jac X.length=2^X.length+1 by omega,Nat.mul_add,Nat.mul_one]

theorem above (nd : U.Nodup) (pos : 1 ≤ U.length) (sym : Sym U D)
    (diag : UnitDiag U D) (hi : 2^U.length < 3*q U D) :
    ∃ r, 1 ≤ r ∧ r ≤ U.length ∧ r%2=1 ∧ 3*q U D = 2^U.length + 2^(U.length-r) := by
  obtain ⟨X,Y,E,V,p,f⟩ := frame_exists U nd D sym diag
  obtain ⟨odd,eq⟩ := rank_spectrum nd pos sym p f hi
  have h := p.length_eq
  rw [List.length_append] at h
  exact ⟨X.length,positive pos p f,by omega,odd,by rwa [show U.length-X.length=Y.length by omega]⟩

def Realized (n a : Nat) (circle : Bool) : Prop :=
  ∃ U : List Nat, ∃ D : Mat, U.Nodup ∧ U.length = n ∧ Sym U D ∧ UnitDiag U D ∧
     (circle = true → Realize.Circle U D) ∧ q U D = a

/-- Integer form of the two set equalities, unrestricted and circle graphs. -/
theorem theorem2 (n a : Nat) (circle : Bool) (hn : 1 ≤ n) :
    (Realized n a circle ∧ 2^n < 3*a) ↔
    ∃ r, 1 ≤ r ∧ r ≤ n ∧ r%2=1 ∧ 3*a = 2^n + 2^(n-r) := by
  constructor
  · rintro ⟨⟨U,D,nd,rfl,sy,di,_,rfl⟩,hi⟩
    exact above nd hn sy di hi
  rintro ⟨r,pos,le,odd,h⟩
  obtain ⟨U,D,nd,len,sy,di,cir,sz⟩ := Realize.attain r n pos le
  have hj := jac_eq r pos
  have eq : 3*q U D = 2^n + 2^(n-r) := by
    rw [sz,Nat.mul_left_comm 3,show 3*jac r = 2^r+1 by omega,
      Nat.mul_add,Nat.mul_one,← Nat.pow_add,Nat.sub_add_cancel le]
  have : 0 < 2^(n-r) := Nat.pow_pos (by decide)
  exact ⟨⟨U,D,nd,len,sy,di,fun _ => cir,by omega⟩,by omega⟩

#print axioms dichotomy
#print axioms extrema
#print axioms rank_spectrum
#print axioms above
#print axioms theorem2
end ABS
