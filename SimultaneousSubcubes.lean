import Std

/-!
# Simultaneous coordinate faces in one cube component

Theorem `Subcube.one_component` is Conjecture 1 (ordinary connectivity)
from the 2017 MathOverflow question 285963:
https://mathoverflow.net/questions/285963/two-possible-generalizations-of-a-theorem-of-kotlov-about-the-hamming-cube

The vectors, Clifford operators and modular encoding below are integral.
No spectral, determinant, or external graph-theory library is used.
The assertion concerns a single ordinary connected component. The
stronger facet-connectivity question is separate.
-/

namespace Subcube

def C : Nat → Type
  | 0 => Unit
  | n+1 => Bool × C n

def sum : {n : Nat} → (C n → Nat) → Nat
  | 0, f => f ()
  | _+1, f => sum (fun x => f (false,x)) + sum (fun x => f (true,x))

variable {n : Nat}

theorem sum_step (f : C (n+1) → Nat) :
    sum f = sum (fun x => f (false,x)) + sum (fun x => f (true,x)) := rfl

theorem sum_add (f g : C n → Nat) : sum (fun x => f x + g x) = sum f + sum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum_step f, sum_step g, ih, ih]
    omega

theorem sum_c (a : Nat) : sum (n:=n) (fun _ => a) = 2^n * a := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih, Nat.pow_succ, Nat.mul_two, Nat.add_mul]

theorem sum_unique {f : C n → Nat} (a : C n) (ha : ∀ z, z ≠ a → f z = 0) :
    sum f = f a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := a
    rw [sum]
    cases b
    · have h1 : (fun y => f (true,y)) = fun _ : C n => 0 :=
        funext fun y => ha (true,y) (fun h => Bool.noConfusion (congrArg Prod.fst h))
      rw [h1, sum_c, Nat.mul_zero, Nat.add_zero]
      exact ih x (fun y h => ha (false,y) (fun e => h (congrArg Prod.snd e)))
    · have h0 : (fun y => f (false,y)) = fun _ : C n => 0 :=
        funext fun y => ha (false,y) (fun h => Bool.noConfusion (congrArg Prod.fst h))
      rw [h0, sum_c, Nat.mul_zero, Nat.zero_add]
      exact ih x (fun y h => ha (true,y) (fun e => h (congrArg Prod.snd e)))

abbrev Fam (n : Nat) := C n → Prop
noncomputable section
open Classical
def ind (P : Prop) : Nat := if P then 1 else 0
theorem ino {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
theorem infalse {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]
def card (F : Fam n) := sum fun x => ind (F x)

def cut (X : Fam n) (x : C n) : Fam n := fun z => X z ∧ z ≠ x

theorem cut_size {X : Fam n} {x : C n} (hx : X x) :
    card (cut X x) + 1 = card X := by
  have e : sum (fun z => ind (z=x)) = 1 := by
    rw [sum_unique x (fun z hz => infalse hz), ino rfl]
  unfold card
  rw [← e, ← sum_add]
  apply congrArg sum
  funext z
  by_cases h : z=x
  · subst z; simp [cut,ind,hx]
  · simp [cut,ind,h]

abbrev Vec (n : Nat) := C n → Int


variable {k : Nat}
abbrev Grid (k n : Nat) := C k × C n

def gridSum (f : Grid k n → Nat) : Nat :=
  sum (fun t => sum (fun x => f (t,x)))

def gridCard (Y : Grid k n → Prop) : Nat := gridSum (fun z => ind (Y z))

def trim (Y : Grid k n → Prop) (y : Grid k n) :=
  fun z => Y z ∧ z ≠ y

theorem grid_add (f g : Grid k n → Nat) :
    gridSum (fun z => f z + g z) = gridSum f + gridSum g := by
  simp only [gridSum, sum_add]

theorem grid_single (y : Grid k n) : gridSum (fun z => ind (z=y)) = 1 := by
  obtain ⟨b,x⟩ := y
  unfold gridSum
  rw [sum_unique b]
  · rw [sum_unique x]
    · exact ino rfl
    · exact fun z ne => infalse (fun e => ne (congrArg Prod.snd e))
  · intro t ne
    have eq : (fun z : C n => ind ((t,z)=(b,x))) = fun _ => 0 :=
      funext (fun _ => infalse (fun e => ne (congrArg Prod.fst e)))
    rw [eq,sum_c,Nat.mul_zero]

theorem trim_size {Y : Grid k n → Prop} {y : Grid k n} (hy : Y y) :
    gridCard (trim Y y) + 1 = gridCard Y := by
  unfold gridCard
  rw [←grid_single y,←grid_add]
  apply congrArg gridSum
  funext z
  by_cases h : z=y
  · subst z; simp [trim,ind,hy]
  · simp [trim,ind,h]

abbrev Rect (k n : Nat) := Vec n → Grid k n → Int

def Lin (T : Rect k n) : Prop :=
  ∀ (a b : Int) (f g : Vec n) (x : Grid k n),
    T (fun z => a*f z - b*g z) x = a*T f x - b*T g x

def InjMask (T : Rect k n) (X : Fam n) (Y : Grid k n → Prop) : Prop :=
  ∀ f : Vec n, (∀ z, ¬ X z → f z = 0) →
    (∀ z, Y z → T f z = 0) → ∀ z, f z = 0

theorem dim_aux (m : Nat) (X : Fam n) (Y : Grid k n → Prop) (T : Rect k n)
    (hm : card X ≤ m) (lt : Lin T) (inj : InjMask T X Y) :
    card X ≤ gridCard Y := by
  induction m generalizing X Y T with
  | zero => omega
  | succ m ih =>
    by_cases h : ∃ x, X x
    · obtain ⟨x,hx⟩ := h
      let d : Vec n := fun z => if z=x then 1 else 0
      have dx : ∀ z, ¬X z → d z = 0 := by
        intro z hz
        have g : z ≠ x := by intro e; subst z; contradiction
        simp [d,g]
      have ex : ∃ y, Y y ∧ T d y ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        have hy : ∀ z, Y z → T d z = 0 :=
          fun z hz => Classical.byContradiction fun he => hno ⟨z,hz,he⟩
        have bad := inj d dx hy x
        simp [d] at bad
      obtain ⟨y,hy,piv⟩ := ex
      let U : Rect k n := fun f z => T d y * T f z - T f y * T d z
      unfold Lin at lt
      have lu : Lin U := by
        intro a b f g z
        simp only [U,lt]
        grind
      have iu : InjMask U (cut X x) (trim Y y) := by
        intro f hf hu
        have eq : ∀ z, T d y * f z - T f y * d z = 0 := by
          apply inj
          · intro z hz
            rw [dx z hz,hf z (fun hh => hz hh.1)]
            simp
          · intro z hz
            rw [lt]
            by_cases hzy : z=y
            · subst z; rw [Int.mul_comm]; omega
            · exact hu z ⟨hz,hzy⟩
        intro z
        by_cases hzx : z=x
        · exact hf z (fun h => h.2 hzx)
        · have ez := eq z
          simp only [d,hzx,↓reduceIte,Int.mul_zero,Int.sub_zero] at ez
          exact (Int.mul_eq_zero.mp ez).resolve_left piv
      have cx := cut_size hx
      have cy := trim_size hy
      have lower := ih (cut X x) (trim Y y) U (by omega) lu iu
      omega
    · have eq : card X = 0 := by
        have g : (fun z => ind (X z)) = fun _ => 0 :=
          funext fun z => infalse (fun hz => h ⟨z,hz⟩)
        unfold card
        rw [g,sum_c,Nat.mul_zero]
      omega

def toggle : {n : Nat} → C n → Fin n → C n
  | 0, _, i => Fin.elim0 i
  | _+1, (b,x), i => Fin.cases (!b,x) (fun j => (b,toggle x j)) i

@[simp] theorem tzero (b : Bool) (x : C n) : toggle (n:=n+1) (b,x) 0 = (!b,x) := rfl
@[simp] theorem tsucc (b : Bool) (x : C n) (i : Fin n) :
    toggle (n:=n+1) (b,x) i.succ = (b,toggle x i) := rfl

theorem undo (x : C n) (i : Fin n) : toggle (toggle x i) i = x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    cases i using Fin.cases with
    | zero => simp; rfl
    | succ j => simp [ih]; rfl


abbrev Weight (n : Nat) := Fin n → Int

def tail (w : Weight (n+1)) : Weight n := fun i => w i.succ

def mat : {n : Nat} → Weight n → Vec n → Vec n
  | 0, _, _, _ => 0
  | _+1, w, f, (false,x) => mat (tail w) (fun z => f (false,z)) x + w 0 * f (true,x)
  | _+1, w, f, (true,x) => w 0 * f (false,x) - mat (tail w) (fun z => f (true,z)) x

def norm : {n : Nat} → Weight n → Int
  | 0, _ => 0
  | _+1, w => w 0 * w 0 + norm (tail w)

def mixed : {n : Nat} → Weight n → Weight n → Int
  | 0, _, _ => 0
  | _+1, u, v => 2*u 0*v 0 + mixed (tail u) (tail v)

abbrev Directions (k n : Nat) := Fin k → Fin n
abbrev Weights (k n : Nat) := Fin k → Weight n

def Coded (w : Weights k n) (J : Directions k n) (m : Int) : Prop :=
  1 < m ∧ ∀ j i, m ∣ w j i - (if i = J j then 1 else 0)

def Encodes (w : Weights k n) : Prop := ∀ J : Directions k n, ∃ m : Int, Coded w J m

def Invariant (S : Fam n) (w : Weights k n) (W : Vec n → Prop) : Prop :=
  (∃ f x, W f ∧ f x ≠ 0) ∧ (∀ f, W f → ∀ x, S x → f x = 0) ∧
  (∀ f, W f → ∀ j, W (mat (w j) f))


theorem mat_lin (w : Weight n) (a b : Int) (f g : Vec n) (x : C n) :
    mat w (fun z => a*f z - b*g z) x = a*mat w f x - b*mat w g x := by
  induction n with
  | zero => simp [mat]
  | succ n ih =>
    obtain ⟨r,x⟩ := x
    have e (s : Bool) := ih (tail w) (fun z => f (s,z)) (fun z => g (s,z)) x
    cases r <;> simp only [mat, e] <;> grind

theorem mat_add (w : Weight n) (a b : Int) (f g : Vec n) (x : C n) :
    mat w (fun z => a*f z + b*g z) x = a*mat w f x + b*mat w g x := by
  simpa [Int.neg_mul] using mat_lin w a (-b) f g x

theorem twist_lo (u v : Weight (n+1)) (f : Vec (n+1)) (x : C n) :
    mat u (mat v f) (false,x) =
    mat (tail u) (mat (tail v) (fun z => f (false,z))) x +
    v 0 * mat (tail u) (fun z => f (true,z)) x +
    u 0 * (v 0 * f (false,x) - mat (tail v) (fun z => f (true,z)) x) := by
  have e := mat_add (tail u) 1 (v 0) (mat (tail v) (fun z => f (false,z))) (fun z => f (true,z)) x
  simp only [Int.one_mul] at e
  simp only [mat,e]

theorem twist_hi (u v : Weight (n+1)) (f : Vec (n+1)) (x : C n) :
    mat u (mat v f) (true,x) =
    u 0 * (mat (tail v) (fun z => f (false,z)) x + v 0 * f (true,x)) -
    (v 0 * mat (tail u) (fun z => f (false,z)) x -
    mat (tail u) (mat (tail v) (fun z => f (true,z))) x) := by
  have e := mat_lin (tail u) (v 0) 1 (fun z => f (false,z)) (mat (tail v) (fun z => f (true,z))) x
  simp only [Int.one_mul] at e
  simp only [mat,e]

theorem square (w : Weight n) (f : Vec n) (x : C n) :
    mat w (mat w f) x = norm w * f x := by
  induction n with
  | zero => simp [mat,norm]
  | succ n ih =>
    obtain ⟨r,x⟩ := x
    cases r <;> rw [norm]
    · rw [twist_lo,ih]; grind
    · rw [twist_hi,ih]; grind

theorem anticommute (u v : Weight n) (f : Vec n) (x : C n) :
    mat u (mat v f) x + mat v (mat u f) x = mixed u v * f x := by
  induction n with
  | zero => simp [mat,mixed]
  | succ n ih =>
    obtain ⟨r,x⟩ := x
    have e := ih (tail u) (tail v) (fun z => f (r,z)) x
    cases r <;> rw [mixed]
    · rw [twist_lo,twist_lo]; grind
    · rw [twist_hi,twist_hi]; grind

/-- A straight word uses each index at most once, in increasing order.
The coefficient bit says whether to apply the corresponding operator. -/
def more (w : Weights (k+1) n) : Weights k n := fun j => w j.succ

def act : {k : Nat} → Weights k n → Vec n → C k → Vec n
  | 0, _, f, _ => f
  | _+1, w, f, (false,t) => act (more w) f t
  | _+1, w, f, (true,t) => act (more w) (mat (w 0) f) t

theorem act_lin (w : Weights k n) (a b : Int) (f g : Vec n) (t : C k) (x : C n) :
    act w (fun z => a*f z-b*g z) t x = a*act w f t x - b*act w g t x := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    obtain ⟨r,t⟩ := t
    cases r
    · exact ih (more w) f g t
    · have e : mat (w 0) (fun z => a*f z - b*g z) =
          fun z => a*mat (w 0) f z - b*mat (w 0) g z :=
        funext (mat_lin (w 0) a b f g)
      simp only [act, e, ih]

def clean (S : Fam n) (w : Weights k n) (f : Vec n) : Prop :=
    ∀ t x, S x → act w f t x = 0

theorem clean_step (S : Fam n) (w : Weights (k+1) n) (f : Vec n) :
    clean S w f ↔ clean S (more w) f ∧ clean S (more w) (mat (w 0) f) := by
  constructor
  · intro h
    exact ⟨fun t => h (false,t), fun t => h (true,t)⟩
  · rintro ⟨h0,h1⟩ ⟨r,t⟩
    cases r
    · exact h0 t
    · exact h1 t

theorem clean_lin {S : Fam n} {w : Weights k n} {f g : Vec n}
    (hf : clean S w f) (hg : clean S w g) (a b : Int) :
    clean S w (fun z => a*f z-b*g z) := by
  intro t x hx
  rw [act_lin, hf t x hx, hg t x hx]
  simp

theorem clean_vanish {S : Fam n} {w : Weights k n} {f : Vec n}
    (hf : clean S w f) (x : C n) (hx : S x) : f x = 0 := by
  induction k with
  | zero => exact hf () x hx
  | succ k ih => exact ih ((clean_step _ _ _).mp hf).1

theorem clean_mat {S : Fam n} {w : Weights k n} {f : Vec n}
    (hf : clean S w f) (j : Fin k) : clean S w (mat (w j) f) := by
  induction k generalizing f with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    obtain ⟨h0,h1⟩ := (clean_step _ _ _).mp hf
    rw [clean_step]
    cases j using Fin.cases with
    | zero =>
      have e : mat (w 0) (mat (w 0) f) = fun z => norm (w 0) * f z :=
        funext (square _ _)
      rw [e]
      exact ⟨h1,by simpa using clean_lin h0 h0 (norm (w 0)) 0⟩
    | succ i =>
      have e : mat (w 0) (mat (w i.succ) f) =
          fun z => mixed (w 0) (w i.succ) * f z - mat (w i.succ) (mat (w 0) f) z := by
        funext z
        have h := anticommute (w 0) (w i.succ) f z
        omega
      rw [e]
      refine ⟨ih h0 i, ?_⟩
      simpa [more] using clean_lin h0 (ih h1 i) (mixed (w 0) (w i.succ)) 1

theorem exists_invariant (S : Fam n) (w : Weights k n) (small : 2^k * card S < 2^n) :
    ∃ W, Invariant S w W := by
  refine ⟨clean S w, ?_, fun _ h => clean_vanish h, fun _ h => clean_mat h⟩
  let T : Rect k n := fun f y => act w f y.1 y.2
  let X : Fam n := fun _ => True
  let Y : Grid k n → Prop := fun y => S y.2
  have lin : Lin T := fun a b f g y => act_lin w a b f g y.1 y.2
  have cx : card X = 2^n := by simp [card,X,ind,sum_c]
  have cy : gridCard Y = 2^k*card S := by
    exact sum_c (n:=k) (card S)
  apply Classical.byContradiction
  intro bad
  have inj : InjMask T X Y := by
    intro f _ hf x
    have hc : clean S w f := fun t z h => hf (t,z) h
    exact Classical.byContradiction fun h => bad ⟨f,x,hc,h⟩
  have bound := dim_aux (card X) X Y T (Nat.le_refl _) lin inj
  rw [cx,cy] at bound
  omega

/-- All functions, not just inclusions. The proof will therefore cover a
tuple of directions with repeated entries as well as the standard faces. -/
def pushDir (i : Fin n) (J : Directions k n) : Directions (k+1) n :=
  fun d => Fin.cases i J d

theorem enumerate (k n : Nat) : ∃ L : List (Directions k n), ∀ J, J ∈ L := by
  induction k with
  | zero =>
    refine ⟨[fun j => Fin.elim0 j],?_⟩
    intro J
    have p : J = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
    simp [p]
  | succ k ih =>
    obtain ⟨L,full⟩ := ih
    refine ⟨(List.finRange n).flatMap (fun i => L.map (pushDir i)),?_⟩
    intro J
    apply List.mem_flatMap.mpr
    refine ⟨J 0,List.mem_finRange _,List.mem_map.mpr ⟨fun j => J j.succ,full _,?_⟩⟩
    funext d
    cases d using Fin.cases <;> rfl

def patch (w : Weights k n) (J : Directions k n) (M : Int) : Weights k n :=
  fun j i => (1+M)*w j i - M*(if i = J j then 1 else 0)

theorem patch_new (w : Weights k n) (J : Directions k n) (M : Int) (p : 0 < M) :
    Coded (patch w J M) J (1+M) := by
  refine ⟨by omega,?_⟩
  intro j i
  unfold patch
  refine ⟨w j i - (if i = J j then 1 else 0), ?_⟩
  grind

theorem patch_old (w : Weights k n) (J K : Directions k n) (M m : Int)
    (e : m ∣ M) (old : Coded w K m) : Coded (patch w J M) K m := by
  refine ⟨old.1,?_⟩
  intro j i
  have add := Int.dvd_add (old.2 j i)
    (Int.dvd_mul_of_dvd_left (c:=w j i - (if i = J j then 1 else 0)) e)
  have eq : patch w J M j i - (if i = K j then 1 else 0) =
      (w j i - (if i = K j then 1 else 0)) + M*(w j i - (if i = J j then 1 else 0)) := by
    unfold patch
    grind
  exact eq ▸ add

theorem patch_list (L : List (Directions k n)) :
    ∃ (w : Weights k n) (M : Int), 0 < M ∧
      ∀ J, J ∈ L → ∃ m : Int, m ∣ M ∧ Coded w J m := by
  induction L with
  | nil => exact ⟨fun _ _ => 0, 1, by decide, fun _ e => False.elim (List.not_mem_nil e)⟩
  | cons J L ih =>
    obtain ⟨w,M,p,all⟩ := ih
    refine ⟨patch w J M,M*(1+M),Int.mul_pos p (by omega),?_⟩
    intro K h
    rcases List.mem_cons.mp h with eq | tail
    · subst K
      exact ⟨1+M,Int.dvd_mul_of_dvd_right (Int.dvd_refl _),patch_new w J M p⟩
    · obtain ⟨m,e,old⟩ := all K tail
      exact ⟨m,Int.dvd_mul_of_dvd_left e,patch_old w J K M m e old⟩

theorem exists_weights (k n : Nat) : ∃ w : Weights k n, Encodes w := by
  obtain ⟨L,full⟩ := enumerate k n
  obtain ⟨w,_,_,all⟩ := patch_list L
  refine ⟨w,?_⟩
  intro J
  obtain ⟨m,_,h⟩ := all J (full J)
  exact ⟨m,h⟩

def unitW (i : Fin n) : Weight n := fun j => if j=i then 1 else 0

theorem norm_congr {u v : Weight n} {m : Int} (h : ∀ i, m ∣ u i - v i) :
    m ∣ norm u - norm v := by
  induction n with
  | zero => simp [norm]
  | succ n ih =>
    have e : u 0 * u 0 - v 0 * v 0 = (u 0 - v 0)*(u 0 + v 0) := by grind
    have p : m ∣ u 0 * u 0 - v 0 * v 0 := by
      rw [e]
      exact Int.dvd_mul_of_dvd_left (h 0)
    have q := ih (u:=tail u) (v:=tail v) (fun i => h i.succ)
    have z := Int.dvd_add p q
    rw [norm,norm]
    have line : u 0 * u 0 + norm (tail u) - (v 0 * v 0 + norm (tail v)) =
        u 0 * u 0 - v 0 * v 0 + (norm (tail u) - norm (tail v)) := by omega
    exact line ▸ z

theorem norm_zero (n : Nat) : norm (n:=n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [norm, Int.zero_mul, Int.zero_add]
    exact ih

theorem norm_unit (i : Fin n) : norm (unitW i) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [norm]
    cases i using Fin.cases with
    | zero =>
      have e : tail (unitW (0 : Fin (n+1))) = fun _ => 0 := by
        funext j
        simp [tail,unitW, Fin.succ_ne_zero]
      rw [e,norm_zero]
      simp [unitW]
    | succ j =>
      have e : tail (unitW j.succ) = unitW j := by
        funext z
        simp [tail,unitW]
      rw [e,ih]
      simp [unitW, Ne.symm (Fin.succ_ne_zero j)]

theorem norm_mod {w : Weights k n} {J : Directions k n} {m : Int}
    (h : Coded w J m) (j : Fin k) : m ∣ norm (w j) - 1 := by
  have e := norm_congr (u:=w j) (v:=unitW (J j)) (h.2 j)
  rw [norm_unit] at e
  exact e

theorem mat_dvd {d : Int} (w : Weight n) (f : Vec n) (x : C n)
    (each : ∀ i, d ∣ w i * f (toggle x i)) : d ∣ mat w f x := by
  induction n with
  | zero => simp [mat]
  | succ n ih =>
    obtain ⟨r,x⟩ := x
    have edge := each 0
    have rest := ih (tail w) (fun z => f (r,z)) x (fun i => each i.succ)
    cases r
    · exact Int.dvd_add rest edge
    · exact Int.dvd_sub edge rest

theorem forced_neighbor {w : Weights k n} {J : Directions k n} {m : Int}
    (h : Coded w J m) (j : Fin k) (x : C n) (f : Vec n) (d : Int)
    (all_d : ∀ i, d ∣ f (toggle x i)) (bad : ¬ d*m ∣ mat (w j) f x) :
    ¬ d*m ∣ f (toggle x (J j)) := by
  intro div
  apply bad
  apply mat_dvd
  intro i
  by_cases e : i = J j
  · subst i; exact Int.dvd_mul_of_dvd_right div
  · have mi := h.2 j i
    simp only [e,↓reduceIte,Int.sub_zero] at mi
    rw [Int.mul_comm (w j i)]
    exact Int.mul_dvd_mul (all_d i) mi

/-- Read a coordinate of a vertex. -/
def bit : {n : Nat} → C n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | _+1, (b,x), i => Fin.cases b (fun j => bit x j) i

/-- Reachability inside the ordinary graph induced on the undeleted vertices.
    Both endpoints, and every vertex used in the path, must avoid S. -/
inductive Reach (S : Fam n) (root : C n) : C n → Prop
  | start (live : ¬ S root) : Reach S root root
  | step {x : C n} (path : Reach S root x) (i : Fin n)
      (live : ¬ S (toggle x i)) : Reach S root (toggle x i)

theorem Reach.live {S : Fam n} {root x : C n} (path : Reach S root x) :
    ¬ S x := by
  cases path with
  | start ok => exact ok
  | step _ _ ok => exact ok

/-- A set of vertices closed under the flips in D contains the entire face
    through any of its points, not merely all the individual neighbors. -/
theorem flip_span {P : Fam n} {D : Fin n → Prop}
    (closed : ∀ x, P x → ∀ i, D i → P (toggle x i))
    (x y : C n) (px : P x)
    (fixed : ∀ i, ¬ D i → bit y i = bit x i) : P y := by
  induction n with
  | zero =>
    cases x
    cases y
    exact px
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    have base : P (b,x) := by
      by_cases eq : a=b
      · rw [←eq]
        exact px
      · have dir : D 0 := by
          apply Classical.byContradiction
          intro h
          exact eq (fixed 0 h).symm
        have neg : b = !a := by cases a <;> cases b <;> first | rfl | contradiction
        rw [neg]
        exact closed (a,x) px 0 dir
    apply ih (P:=fun z => P (b,z)) (D:=fun i => D i.succ) _ x y base
    · intro i hi
      exact fixed i.succ hi
    · intro z hz i hi
      exact closed (b,z) hz i.succ hi

/-- A nonempty predicate on positive candidates bounded above has a maximum.
    Only the candidate 1 and the upper bound are needed for the induction. -/
theorem maximal_divisor_aux {P : Int → Prop} (one : P 1) (B : Nat)
    (ub : ∀ a, P a → a ≤ ↑B) :
    ∃ d : Int, 0 < d ∧ P d ∧ ∀ a, P a → a ≤ d := by
  induction B with
  | zero =>
    have := ub 1 one
    omega
  | succ B ih =>
    by_cases e : P (↑(B+1))
    · exact ⟨↑(B+1), by omega, e, ub⟩
    · apply ih
      intro a ha
      have bd := ub a ha
      have ne : a ≠ ↑(B+1) := by intro h; rw [h] at ha; exact e ha
      omega

/-- Take the largest common divisor using *only* the values on one component.
    No assumption that a vector cut down to that component lies in W is made. -/
theorem component_divisor {W : Vec n → Prop} {S : Fam n} {root : C n}
    (live : ¬ S root) {f : Vec n} (wf : W f) (nz : f root ≠ 0) :
    ∃ d : Int, 0 < d ∧
      (∀ g, W g → ∀ x, Reach S root x → d ∣ g x) ∧
      ∀ m : Int, 1 < m → ∃ g x, W g ∧ Reach S root x ∧ ¬ d*m ∣ g x := by
  let P := fun a : Int => ∀ g, W g → ∀ x, Reach S root x → a ∣ g x
  have one : P 1 := fun _ _ _ _ => Int.one_dvd _
  have ub : ∀ a, P a → a ≤ ↑(f root).natAbs := by
    intro a ha
    have dvd := Int.dvd_natAbs.mpr (ha f wf root (Reach.start live))
    have pos := Int.natAbs_pos.mpr nz
    exact Int.le_of_dvd (by omega) dvd
  obtain ⟨d,dp,pd,great⟩ := maximal_divisor_aux one (f root).natAbs ub
  refine ⟨d,dp,pd,?_⟩
  intro m hm
  apply Classical.byContradiction
  intro bad
  have big : P (d*m) := fun g wg x rx =>
    Classical.byContradiction fun h => bad ⟨g,x,wg,rx,h⟩
  have le := great (d*m) big
  have lt := Int.mul_lt_mul_of_pos_left hm dp
  omega

theorem scaled_nondivisibility {q d m a : Int} (hm : m ∣ q-1)
    (hd : d ∣ a) (ha : ¬ d*m ∣ a) : ¬ d*m ∣ q*a := by
  intro h
  have t := Int.dvd_sub h (Int.mul_dvd_mul hd hm)
  rw [show q*a-a*(q-1) = a by grind] at t
  exact ha t

/-- Simultaneous coordinate faces in one ordinary connected component.

    The vertex root is fixed before any directions are chosen. Every list J
    of k directions is allowed, in particular every injective list. The
    face consists of ALL vertices agreeing with x off the range of J. The
    position x may depend on J. The arithmetic hypothesis is the strict
    deletion bound, written without truncated subtraction or division. -/
theorem one_component (S : Fam n) (small : 2^k * card S < 2^n) :
    ∃ root : C n, ¬ S root ∧ ∀ J : Directions k n,
      ∃ x : C n, Reach S root x ∧ ∀ y : C n,
        (∀ i : Fin n, (∀ j : Fin k, J j ≠ i) → bit y i = bit x i) →
        Reach S root y := by
  obtain ⟨w,enc⟩ := exists_weights k n
  obtain ⟨W,⟨f,root,wf,nz⟩,vanish,inv⟩ := exists_invariant S w small
  have live : ¬ S root := fun h => nz (vanish f wf root h)
  obtain ⟨d,_,divides,witness⟩ := component_divisor live wf nz
  refine ⟨root,live,?_⟩
  intro J
  obtain ⟨m,code⟩ := enc J
  let P : Fam n := fun x => Reach S root x ∧ ∃ g, W g ∧ ¬ d*m ∣ g x
  let D : Fin n → Prop := fun i => ∃ j, J j = i
  have closed : ∀ x, P x → ∀ i, D i → P (toggle x i) := by
    rintro x ⟨rx,g,wg,bad⟩ i ⟨j,rfl⟩
    let h := mat (w j) g
    have wh : W h := inv g wg j
    have all_d : ∀ l, d ∣ h (toggle x l) := by
      intro l
      by_cases del : S (toggle x l)
      · rw [vanish h wh _ del]
        exact Int.dvd_zero d
      · exact divides h wh _ (Reach.step rx l del)
    have nz2 : ¬ d*m ∣ mat (w j) h x := by
      unfold h
      rw [square]
      exact scaled_nondivisibility (norm_mod code j) (divides g wg x rx) bad
    have next := forced_neighbor code j x h d all_d nz2
    have ok : ¬ S (toggle x (J j)) := by
      intro del
      apply next
      rw [vanish h wh _ del]
      exact Int.dvd_zero _
    exact ⟨Reach.step rx _ ok,h,wh,next⟩
  obtain ⟨g,x,wg,rx,bad⟩ := witness m code.1
  refine ⟨x,rx,?_⟩
  intro y eq
  have px : P x := ⟨rx,g,wg,bad⟩
  have py : P y := flip_span closed x y px (by
    intro i hi
    exact eq i (fun j e => hi ⟨j,e⟩))
  exact py.1

end
end Subcube

#print axioms Subcube.exists_weights
#print axioms Subcube.exists_invariant
#print axioms Subcube.forced_neighbor
#print axioms Subcube.norm_mod
#print axioms Subcube.square
#print axioms Subcube.one_component
