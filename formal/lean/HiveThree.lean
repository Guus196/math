import HiveAlgorithm3

/-! Scale laws for an integral hive fiber with three points. -/
namespace HiveThree

open HiveLocal HiveRigidity HiveFlowTransport

/-- All two-coordinate minors of the two differences vanish. This is the
collinearity condition for three integral height functions. -/
def Collinear (a b c : Height) : Prop :=
  ∀ p q, (b p - a p) * (c q - a q) = (b q - a q) * (c p - a p)

theorem Collinear.swap {a b c : Height} (line : Collinear a b c) : Collinear a c b := by
  intro p q
  simpa only [Int.mul_comm] using line q p

/-- A unit segment difference supplies an integral coordinate on the full
line through the cycle, with no stride or midpoint assumed. -/
theorem integral_line_coordinate {n} (v : Cycle n) {a b c : Height}
    (edge : b = fun p => a p + v.increment p) (line : Collinear a b c) :
    ∃ k : Int, c = fun p => a p + k * v.increment p := by
  subst b
  obtain ⟨e, _, _, unit⟩ := v.increment_primitive
  have minors (p q : Pt) :
      v.increment p * (c q - a q) = v.increment q * (c p - a p) := by
    have linePart := line p q
    change (a p + v.increment p - a p) * (c q - a q) =
      (a q + v.increment q - a q) * (c p - a p) at linePart
    simpa [Int.add_comm (a _) (v.increment _)] using linePart
  have slope (p : Pt) :
      v.increment p * ((c e.dst - a e.dst) - (c e.src - a e.src)) =
        (v.increment e.dst - v.increment e.src) * (c p - a p) := by
    rw [Int.mul_sub, Int.sub_mul, minors p e.dst, minors p e.src]
  let k := (c e.dst - a e.dst) - (c e.src - a e.src)
  rcases unit with unit | unit
  · refine ⟨k, funext (fun p => ?_)⟩
    have eq := slope p
    change v.increment p * k = _ at eq
    rw [unit, Int.one_mul, Int.mul_comm] at eq
    omega
  · refine ⟨-k, funext (fun p => ?_)⟩
    have eq := slope p
    change v.increment p * k = _ at eq
    rw [unit, Int.neg_one_mul, Int.mul_comm] at eq
    rw [Int.neg_mul]
    omega

/-- Every integral displacement on the cycle line has a unique
integral coefficient. -/
theorem cycle_direction_saturated {n} (v : Cycle n) {z : Height}
    (line : Collinear (fun _ => 0) v.increment z) :
    ∃ k : Int, z = (fun p => k * v.increment p) ∧
      ∀ l : Int, z = (fun p => l * v.increment p) → l = k := by
  have edge : v.increment = fun p => 0 + v.increment p := by simp
  obtain ⟨k, coord⟩ := integral_line_coordinate v edge line
  have repr : z = fun p => k * v.increment p := by simpa only [Int.zero_add] using coord
  refine ⟨k, repr, fun l other => ?_⟩
  obtain ⟨e, _, _, unit⟩ := v.increment_primitive
  have eq := congrArg (fun h : Height => diff h e) (other.symm.trans repr)
  change l * v.increment e.dst - l * v.increment e.src =
    k * v.increment e.dst - k * v.increment e.src at eq
  rw [← Int.mul_sub, ← Int.mul_sub] at eq
  rcases unit with unit | unit <;> rw [unit] at eq <;> omega

private theorem unit_coefficient {n} (v w : Cycle n) {k : Int}
    (eq : w.increment = fun p => k * v.increment p) : k = 1 ∨ k = -1 := by
  obtain ⟨e, _, _, unit⟩ := w.increment_primitive
  have jump : k * (v.increment e.dst - v.increment e.src) = 1 ∨
      k * (v.increment e.dst - v.increment e.src) = -1 := by
    simpa only [eq, Int.mul_sub] using unit
  have absEq : k.natAbs * (v.increment e.dst - v.increment e.src).natAbs = 1 := by
    rcases jump with jump | jump <;>
      simpa only [Int.natAbs_mul] using congrArg Int.natAbs jump
  have absOne : k.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_, absEq.symm⟩
  exact Int.natAbs_eq_iff.mp absOne

private theorem first_step {V : Type} {R : V → V → Prop} {x y : V}
    (walk : Walk R x y) (distinct : x ≠ y) : ∃ z, R x z := by
  cases walk with
  | nil => exact False.elim (distinct rfl)
  | cons edge _ => exact ⟨_, edge⟩

private theorem step_ne {n h t} {x y : Fiber n h t} (step : SecureStep x y) : x ≠ y := by
  rintro rfl
  obtain ⟨v, eq⟩ := step
  apply v.increment_ne_double (fun _ => 0)
  funext p
  have atP := congrFun eq p
  change x.val p = x.val p + v.increment p at atP
  omega

/-- The order on the three heights is witnessed by their unit cycle
coordinate. When the known edge has coordinates 0 and 1, connectedness
forces the third height to have coordinate -1 or 2. -/
private theorem third_coordinate {n h} {a b c : Fiber n h 1} {v : Cycle n}
    (edge : b.val = fun p => a.val p + v.increment p)
    (third : ∀ y : Fiber n h 1, y = a ∨ y = b ∨ y = c)
    (ca : c ≠ a) (cb : c ≠ b) (connected : FullConnected n h 1)
    {k : Int} (coord : c.val = fun p => a.val p + k * v.increment p) :
    k = -1 ∨ k = 2 := by
  have notZero : k ≠ 0 := by
    intro hk
    exact ca (Subtype.ext (by simpa only [hk, Int.zero_mul, Int.add_zero] using coord))
  have notOne : k ≠ 1 := by
    intro hk
    have eq : c.val = fun p => a.val p + v.increment p := by
      simpa only [hk, Int.one_mul] using coord
    exact cb (Subtype.ext (eq.trans edge.symm))
  obtain ⟨walk⟩ := connected c a
  obtain ⟨y, step⟩ := first_step walk ca
  have cy := step_ne step
  obtain ⟨w, hw⟩ := step
  rcases third y with eq | eq | eq
  · subst y
    have eq : w.increment = fun p => (-k) * v.increment p := by
      funext p
      have atP := congrFun hw p
      have atC := congrFun coord p
      change a.val p = c.val p + w.increment p at atP
      change c.val p = a.val p + k * v.increment p at atC
      rw [Int.neg_mul]
      omega
    rcases unit_coefficient v w eq with one | negOne <;> omega
  · subst y
    have eq : w.increment = fun p => (1 - k) * v.increment p := by
      funext p
      rw [Int.sub_mul, Int.one_mul]
      have atP := congrFun hw p
      have atB := congrFun edge p
      have atC := congrFun coord p
      change b.val p = c.val p + w.increment p at atP
      change b.val p = a.val p + v.increment p at atB
      change c.val p = a.val p + k * v.increment p at atC
      omega
    rcases unit_coefficient v w eq with one | negOne <;> omega
  · exact False.elim (cy eq.symm)

/-- With a common fixed rim, every member of the fiber has the same
partition boundary as the reference height. -/
private theorem member_partition_boundary {n h} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) (m : Fiber n h 1) :
    HasPartitionBoundary m.val boundary := by
  apply hasPartitionBoundary_iff.mpr
  rw [← hasPartitionBoundary_iff.mp base]
  funext e he
  obtain ⟨src, dst⟩ := rim_endpoints he
  change diff m.val e = diff h e
  simp only [diff, m.property.2 _ src, m.property.2 _ dst, scaled, Int.ofNat_one, Int.one_mul]

private theorem fiber_pred_eq_of_member {n h} (m : Fiber n h 1) (t : Nat) :
    (fun y : Height => Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled t m.val p) =
      (fun y : Height => Feasible n y ∧ ∀ p, ¬ Interior n p → y p = scaled t h p) := by
  funext y
  apply propext
  have rim (p : Pt) (hp : ¬ Interior n p) : m.val p = h p := by
    simpa only [scaled, Int.ofNat_one, Int.one_mul] using m.property.2 p hp
  exact and_congr Iff.rfl
    ⟨fun hm p hp => by simpa only [scaled, rim p hp] using hm p hp,
     fun hh p hp => by simpa only [scaled, rim p hp] using hh p hp⟩

/-- The graph provides both successive unit moves after ordering the
three given collinear hives. The middle hive is one of the original
vertices and has precisely the two displayed secure neighbors. -/
private theorem ordered_from_edge {n h} {a b c : Fiber n h 1} {v : Cycle n}
    (edge : b.val = fun p => a.val p + v.increment p)
    (third : ∀ y : Fiber n h 1, y = a ∨ y = b ∨ y = c)
    (ca : c ≠ a) (cb : c ≠ b) (connected : FullConnected n h 1)
    (line : Collinear a.val b.val c.val) :
    ∃ (m : Fiber n h 1) (l r : Fiber n h 1),
      l.val = (fun p => m.val p - v.increment p) ∧
      r.val = (fun p => m.val p + v.increment p) ∧
      (∀ y : Fiber n h 1, y = l ∨ y = m ∨ y = r) := by
  obtain ⟨k, coord⟩ := integral_line_coordinate v edge line
  rcases third_coordinate edge third ca cb connected coord with hk | hk
  · refine ⟨a, c, b, ?_, edge, ?_⟩
    · simpa only [hk, Int.neg_one_mul, Int.sub_eq_add_neg] using coord
    · intro y
      rcases third y with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  · refine ⟨b, a, c, ?_, ?_, ?_⟩
    · rw [edge]
      exact funext (fun p => by simp)
    · rw [edge, coord, hk]
      exact funext (fun p => by dsimp only; omega)
    · exact third

/-- Any three distinct collinear integral hives exhausting the fiber can
be ordered as left, middle, right with consecutive differences a single
primitive proper cycle increment. -/
theorem ordered_collinear_three {n h} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (three : ∀ y : Fiber n h 1, y = a ∨ y = b ∨ y = c)
    (line : Collinear a.val b.val c.val) :
    ∃ (l m r : Fiber n h 1) (v : Cycle n),
      l.val = (fun p => m.val p - v.increment p) ∧
      r.val = (fun p => m.val p + v.increment p) ∧
      (∀ y : Fiber n h 1, y = l ∨ y = m ∨ y = r) ∧
      ∃ e : Segment, Inside n e.src ∧ Inside n e.dst ∧
        ((diff v.increment e = 1 ∧ diff l.val e < diff m.val e ∧ diff m.val e < diff r.val e) ∨
         (diff v.increment e = -1 ∧ diff r.val e < diff m.val e ∧ diff m.val e < diff l.val e)) := by
  have connected := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected base 1
  obtain ⟨walk⟩ := connected a b
  obtain ⟨y, step⟩ := first_step walk ab
  have ne := step_ne step
  obtain ⟨v, edge⟩ := step
  have order : ∃ (m l r : Fiber n h 1),
      l.val = (fun p => m.val p - v.increment p) ∧
      r.val = (fun p => m.val p + v.increment p) ∧
      (∀ y : Fiber n h 1, y = l ∨ y = m ∨ y = r) := by
    rcases three y with rfl | rfl | rfl
    · exact False.elim (ne rfl)
    · exact ordered_from_edge edge three ac.symm bc.symm connected line
    · exact ordered_from_edge edge
        (fun z => (three z).imp_right Or.symm) ab.symm bc connected line.swap
  obtain ⟨m, l, r, left, right, cover⟩ := order
  obtain ⟨e, insideSrc, insideDst, unit⟩ := v.increment_primitive
  refine ⟨l, m, r, v, left, right, cover, e, insideSrc, insideDst, ?_⟩
  have diffLeft : diff l.val e = diff m.val e - diff v.increment e := by
    rw [left]
    simp only [diff]
    omega
  have diffRight : diff r.val e = diff m.val e + diff v.increment e := by
    rw [right]
    simp only [diff]
    omega
  change diff v.increment e = 1 ∨ diff v.increment e = -1 at unit
  rcases unit with unit | unit
  · exact Or.inl ⟨unit, by omega, by omega⟩
  · exact Or.inr ⟨unit, by omega, by omega⟩

/-- A scale-independent middle and unit direction give the explicit
bijection at every positive natural scale. -/
theorem positive_scales_collinear_three {n h} {boundary : PartitionBoundary n}
    (base : HasPartitionBoundary h boundary) {a b c : Fiber n h 1}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (three : ∀ y : Fiber n h 1, y = a ∨ y = b ∨ y = c)
    (line : Collinear a.val b.val c.val) :
    ∃ (m : Fiber n h 1) (v : Cycle n), ∀ t : Nat, 0 < t →
      ∃ point : Fin (2 * t + 1) → Fiber n h t,
        (∀ i, (point i).val = affineHeight t m.val v.increment ((i.val : Int) - t)) ∧
        (∀ i j, point i = point j → i = j) ∧ ∀ y, ∃ i, point i = y := by
  obtain ⟨l, m, r, v, left, right, cover, _⟩ := ordered_collinear_three base ab ac bc three line
  have midpointBoundary := member_partition_boundary base m
  have plus : Feasible n (fun p => m.val p + v.increment p) := right ▸ r.property.1
  have minus : Feasible n (fun p => m.val p - v.increment p) := left ▸ l.property.1
  have nonzero : v.increment ≠ fun _ => 0 := by
    intro eq
    exact v.increment_ne_double (fun _ => 0) (by simp [eq])
  have centered : ThreeHivesAtOne n m.val v.increment := by
    intro y
    have commonRim (p : Pt) (hp : ¬ Interior n p) : y.val p = scaled 1 h p := by
      simpa only [scaled, Int.ofNat_one, Int.one_mul] using
        (y.property.2 p hp).trans (by simpa only [scaled, Int.ofNat_one, Int.one_mul] using m.property.2 p hp)
    let z : Fiber n h 1 := ⟨y.val, y.property.1, commonRim⟩
    rcases cover z with eq | eq | eq
    · exact Or.inr (Or.inr ((congrArg Subtype.val eq).trans left))
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr (Or.inl ((congrArg Subtype.val eq).trans right))
  refine ⟨m, v, fun t positive => ?_⟩
  have result := positive_scales_indexed_of_BI HiveAlgorithm3.biConnected midpointBoundary
    m.property.1 plus minus (fun _ hp => v.increment_boundary hp) nonzero centered t positive
  unfold Fiber at result ⊢
  rwa [fiber_pred_eq_of_member m t] at result

end HiveThree

#print axioms HiveThree.Collinear.swap
#print axioms HiveThree.integral_line_coordinate
#print axioms HiveThree.cycle_direction_saturated
#print axioms HiveThree.ordered_collinear_three
#print axioms HiveThree.positive_scales_collinear_three
