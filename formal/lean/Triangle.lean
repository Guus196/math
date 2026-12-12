import Std

namespace KTT.Triangle

/-- Two-letter alphabet. In reading order a sorted row reads its twos first.
Given preceding counts (ones,twos), the minimum ballot margin occurs just
after the new twos. Disjoint skew rows have no column constraints. -/
def ballotRows (ones twos : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (a,b) :: rs => twos + b ≤ ones ∧ ballotRows (ones+a) (twos+b) rs

/-- Each row pair records (number of ones, number of twos). -/
def rows (t x y z : Nat) : List (Nat × Nat) :=
  [(t,0),(t-x,x),(t-y,y),(t-z,z)]

theorem triangle_valid (t x y z : Nat) (hs : x+y+z=t) :
    ballotRows 0 0 (rows t x y z) ∧
    ((rows t x y z).map Prod.fst).sum = 3*t ∧
    ((rows t x y z).map Prod.snd).sum = t := by
  simp [rows, ballotRows]
  omega

/-- Any feasible four-row array is uniquely recovered from its last
three two-counts. Each of the four rows has length t. -/
theorem triangle_complete (t a b c d e f g h : Nat)
    (hlen : a+b=t ∧ c+d=t ∧ e+f=t ∧ g+h=t)
    (htwo : b+d+f+h=t)
    (hword : ballotRows 0 0 [(a,b),(c,d),(e,f),(g,h)]) :
    d+f+h=t ∧ [(a,b),(c,d),(e,f),(g,h)] = rows t d f h := by
  simp [ballotRows] at hword
  simp [rows]
  omega

/-- Enumerate x=0 through t by recursion, appending one new slice.
The array at x has y=0 through t-x and z=t-x-y. -/
def enumerateAux (t : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | k+1 => enumerateAux t k ++ (List.range (t-k+1)).map (fun y => (k,y,t-k-y))

def enumerate (t : Nat) := enumerateAux t (t+1)

theorem mem_aux (t k x y z : Nat) (hk : k ≤ t+1) :
    (x,y,z) ∈ enumerateAux t k ↔ x < k ∧ x+y+z=t := by
  induction k with
  | zero => simp [enumerateAux]
  | succ k ih =>
    have hk' : k ≤ t+1 := by omega
    simp only [enumerateAux, List.mem_append, ih hk', List.mem_map, List.mem_range]
    constructor
    · rintro (ha | ⟨j, hj, he⟩)
      · omega
      · cases he
        omega
    · rintro ⟨hx, hs⟩
      by_cases hlt : x < k
      · exact Or.inl ⟨hlt, hs⟩
      · have he : x = k := by omega
        subst x
        have hz : t - k - y = z := by omega
        exact Or.inr ⟨y, by omega, by rw [hz]⟩

theorem mem_enumerate (t x y z : Nat) :
    (x,y,z) ∈ enumerate t ↔ x+y+z=t := by
  rw [enumerate, mem_aux _ _ _ _ _ (by omega)]
  omega

theorem nodup_aux (t k : Nat) (hk : k ≤ t+1) : (enumerateAux t k).Nodup := by
  induction k with
  | zero => simp [enumerateAux]
  | succ k ih =>
    have hk' : k ≤ t+1 := by omega
    rw [enumerateAux, List.Nodup, List.pairwise_append]
    refine ⟨ih hk', ?_, ?_⟩
    · apply List.pairwise_map.2
      exact List.nodup_range.imp (fun hj he => hj (congrArg (fun p : Nat × Nat × Nat => p.2.1) he))
    · intro p hp q hq he
      subst q
      obtain ⟨x,y,z⟩ := p
      have h := (mem_aux _ _ _ _ _ hk').1 hp
      simp at hq
      omega

theorem nodup_enumerate (t : Nat) : (enumerate t).Nodup :=
  nodup_aux _ _ (by omega)

theorem length_aux (t k : Nat) (h : k ≤ t+1) :
    2*(enumerateAux t k).length + k*k = (2*t+3)*k := by
  induction k with
  | zero => simp [enumerateAux]
  | succ k ih =>
    have hh := ih (by omega)
    simp [enumerateAux, Nat.mul_add, Nat.add_mul, Nat.succ_eq_add_one] at *
    omega

theorem length_enumerate (t : Nat) :
    (enumerate t).length = (t+1)*(t+2)/2 := by
  have hh := length_aux t (t+1) (by omega)
  simp [enumerate, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *
  omega

#print axioms triangle_valid
#print axioms triangle_complete
#print axioms mem_enumerate
#print axioms nodup_enumerate
#print axioms length_enumerate
end KTT.Triangle
