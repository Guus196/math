import KostantCycles

namespace EhrhartCells.TypeA.Kostant

structure Fraction (n : Nat) where
  sign : Int
  shift : Lattice n
  roots : List (Root n)

def Fraction.value (t : Fraction n) (v : Lattice n) : Int :=
  t.sign * coefficient t.roots (sub v t.shift)

def fractionSum (terms : List (Fraction n)) (v : Lattice n) : Int :=
  (terms.map (fun t => t.value v)).sum

theorem fractionSum_append (xs ys : List (Fraction n)) (v : Lattice n) :
    fractionSum (xs ++ ys) v = fractionSum xs v + fractionSum ys v := by
  unfold fractionSum
  rw [List.map_append, sum_append]

end EhrhartCells.TypeA.Kostant
