import Mathlib.Data.List.Basic

namespace SST.Penrose

private abbrev WeightedPerm := List Nat × Int

private def wordProduct (p q : List WeightedPerm) : List WeightedPerm :=
  p.flatMap fun (u, a) => q.map fun (v, b) => (v.map (fun i => u[i]?.getD 0), a * b)

private def twoTerms (swap : List Nat) (sign : Int) : List WeightedPerm :=
  [([0, 1, 2, 3], 1), (swap, sign)]

private def youngWord : List WeightedPerm :=
  wordProduct (wordProduct (twoTerms [2, 1, 0, 3] 1) (twoTerms [0, 3, 2, 1] 1))
    (wordProduct (twoTerms [1, 0, 2, 3] (-1)) (twoTerms [0, 1, 3, 2] (-1)))

private def coefficient (p : List Nat) (xs : List WeightedPerm) : Int :=
  (xs.map fun (q, c) => if p = q then c else 0).sum

private def youngSquare : List WeightedPerm := wordProduct youngWord youngWord

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Coefficient-wise certificate on the union of the supports of Y and Y². -/
theorem young_word_square_exact :
    (youngWord.map Prod.fst).eraseDups.length = 16 ∧
      (((youngWord ++ youngSquare).map Prod.fst).eraseDups.all fun p =>
        coefficient p youngSquare == 12 * coefficient p youngWord) = true := by
  decide

end SST.Penrose
