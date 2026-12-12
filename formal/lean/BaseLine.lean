import AllCLine

/-! For at least three base hives it suffices to check collinearity at scale one. -/
namespace AllCPositivity
open HiveLocal HiveRigidity HiveFlowTransport HiveTriangle HiveEhrhart HiveDichotomy
open HiveDichotomy.LR GeneralLR EhrhartCells PolynomialGrowth HiveLRArrays

private theorem walkProp {V : Type} {R : V → V → Prop} {x y : V} (walk : Walk R x y)
    {P : V → Prop} (closed : ∀ {a b}, R a b → P a → P b) (start : P x) : P y := by
  induction walk with
  | nil => exact start
  | cons edge _ ih => exact ih (closed edge start)

private theorem branch {n h c} (cnt : HasCount (Fiber n h 1) c) (many : 3 ≤ c)
    (conn : FullConnected n h 1) :
    ∃ x y z : Fiber n h 1, SecureStep x y ∧ SecureStep x z ∧ y ≠ z := by
  obtain ⟨xs,nd,_,len⟩ := cnt
  match xs, nd, len with
  | [], _, eq => simp at eq; omega
  | [_], _, eq => simp at eq; omega
  | [_,_], _, eq => simp at eq; omega
  | a :: b :: d :: rest, nd, _ =>
    have ab : a ≠ b := fun he => (List.nodup_cons.mp nd).1 (by simp [he])
    have ad : a ≠ d := fun he => (List.nodup_cons.mp nd).1 (by simp [he])
    have bd : b ≠ d := fun he =>
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [he])
    obtain ⟨w⟩ := conn a b
    have firstMove : ∃ y, SecureStep a y := by
      cases w with
      | nil => contradiction
      | cons edge _ => exact ⟨_,edge⟩
    obtain ⟨y,edge⟩ := firstMove
    have back : SecureStep y a := by
      obtain ⟨v,hv⟩ := edge
      refine ⟨v.rev, ?_⟩
      rw [hv, v.increment_rev]
      funext p
      dsimp only
      omega
    apply Classical.byContradiction
    intro no
    have cover (x : Fiber n h 1) : x = a ∨ x = y := by
      obtain ⟨walk⟩ := conn a x
      apply walkProp walk (P := fun u => u = a ∨ u = y) _ (Or.inl rfl)
      intro u v step hu
      rcases hu with rfl | rfl
      · exact Or.inr (Classical.byContradiction fun ne => no ⟨_,_,_,step,edge,ne⟩)
      · exact Or.inl (Classical.byContradiction fun ne => no ⟨_,_,_,step,back,ne⟩)
    exact bd (((cover b).resolve_left (Ne.symm ab)).trans
      ((cover d).resolve_left (Ne.symm ad)).symm)

private theorem scaledLine {n h t} (conn : FullConnected n h t)
    {x : Fiber n h 1} {v : Cycle n} (only : OnlySecurePair x.val v)
    (y : Fiber n h t) : OnScaledLine t x.val v.increment y.val := by
  let start := scaleHive t x t (by omega)
  obtain ⟨walk⟩ := conn start y
  apply walkProp walk (P := fun a => OnScaledLine t x.val v.increment a.val)
  · intro a b step onLine
    obtain ⟨c, eq⟩ := step
    have sec := (secure_iff_fiber_neighbor a c).mpr ⟨b, eq⟩
    obtain ⟨k, hk⟩ := onLine
    rcases secure_on_scaled_line_eq_or_rev x.property.1 only ⟨k, hk⟩ sec with rfl | rfl
    · refine ⟨k + 1, funext (fun p => ?_)⟩
      rw [eq, hk]
      simp [affineHeight, Int.add_mul, Int.add_assoc]
    · refine ⟨k - 1, funext (fun p => ?_)⟩
      rw [eq, hk, v.increment_rev]
      simp only [affineHeight, Int.sub_mul, Int.one_mul]
      omega
  · exact ⟨0, by funext p; simp [start, scaleHive, affineHeight]⟩

/-- In a connected graph on three or more integral hives there is a
    vertex with two distinct neighbors. Under collinearity this gives
    a reversible secure cycle and excludes transverse growth. -/
theorem flat_all_of_flat_one {n h c} {b : PartitionBoundary n}
    (rim : HasPartitionBoundary h b) (cnt : HasCount (Fiber n h 1) c) (many : 3 ≤ c)
    (flat : ¬ SpreadAt n h 1) (t : Nat) : ¬ SpreadAt n h t := by
  have conn := fullConnected_all_scales_of_BI HiveAlgorithm3.biConnected rim
  obtain ⟨x,y,z,⟨v,hv⟩,⟨w,hw⟩,ne⟩ := branch cnt many (conn 1)
  have sv := (secure_iff_fiber_neighbor x v).mpr ⟨y,hv⟩
  have sw := (secure_iff_fiber_neighbor x w).mpr ⟨z,hw⟩
  have rev : w = v.rev := (flat_secure_pair flat x w v sw sv).resolve_left (by
    rintro rfl
    exact ne (Subtype.ext (hv.trans hw.symm)))
  have only : OnlySecurePair x.val v :=
    ⟨sv, rev ▸ sw, fun a sa => flat_secure_pair flat x a v sa sv⟩
  have coord := scaledLine (conn t) only
  rintro ⟨a,d,f,p,q,bad⟩
  obtain ⟨i,hi⟩ := coord a
  obtain ⟨j,hj⟩ := coord d
  obtain ⟨k,hk⟩ := coord f
  have aj : difference d.val a.val = fun r => (j-i) * v.increment r := by
    funext r
    rw [hi,hj]
    simp only [difference,affineHeight,Int.sub_mul]
    omega
  have ak : difference f.val a.val = fun r => (k-i) * v.increment r := by
    funext r
    rw [hi,hk]
    simp only [difference,affineHeight,Int.sub_mul]
    omega
  apply bad
  rw [aj,ak]
  unfold determinant
  apply Int.sub_eq_zero.mpr
  dsimp only
  ac_rfl

/-- Single-scale certificate in arbitrary rank for all c ≥ 3. -/
theorem signed_line_of_flat_one {n : Nat} (b : PartitionBoundary n)
    (many : 3 ≤ signedMultiplicity b) (flat : ¬ SpreadAt n (boundaryHeight b) 1)
    (t : Nat) : signedStretch b t = (signedMultiplicity b - 1) * t + 1 := by
  let rim := boundaryHeight_rim b
  have cnt : HasCount (Fiber n (boundaryHeight b) 1) (signedStretch b 1) :=
    (littlewood_richardson_hives rim).hiveCount 1
  rw [stretch_at_one] at cnt
  exact signed_collinear_law b (by omega)
    (fun s _ => flat_all_of_flat_one rim cnt many flat s) t

end AllCPositivity
#print axioms AllCPositivity.flat_all_of_flat_one
#print axioms AllCPositivity.signed_line_of_flat_one
