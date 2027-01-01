import Mathlib.Data.List.Basic

/-! # Exact finite witnesses for the Penrose color-contraction controls -/

namespace SST.Penrose.CubicFixtures

private abbrev Rotation := List (Nat × Nat × Nat)

private def distinctAssigned (colors : List Nat) (v : Nat × Nat × Nat) : Bool :=
  let present := [colors[v.1]?, colors[v.2.1]?, colors[v.2.2]?].filterMap id
  present.eraseDups.length == present.length

private def assignments (rotation : Rotation) : Nat → List Nat → List (List Nat)
  | 0, colors => [colors]
  | n+1, colors => [0,1,2].flatMap fun c =>
    let next := colors ++ [c]
    if rotation.all (distinctAssigned next) then assignments rotation n next else []

private def localSign (colors : List Nat) (v : Nat × Nat × Nat) : Int :=
  match colors[v.1]?, colors[v.2.1]?, colors[v.2.2]? with
  | some a, some b, some c =>
    if a=b ∨ b=c ∨ c=a then 0 else if (b+3-a)%3=1 then 1 else -1
  | _, _, _ => 0

private def compareCounts (rotation : Rotation) (edges : Nat) : Nat × Int :=
  let cs := assignments rotation edges []
  let eps := (cs.map fun c => (rotation.map (localSign c)).prod).sum
  (cs.length, (-1 : Int)^(rotation.length/2) * eps)

private def theta : Rotation := [(0,1,2),(0,2,1)]
private def tetrahedron : Rotation := [(0,1,2),(3,4,0),(2,5,3),(1,4,5)]
private def prism : Rotation := [(0,1,2),(3,4,0),(2,5,3),(6,7,1),(8,6,4),(7,8,5)]
private def cube : Rotation := [(0,1,2),(3,4,0),(5,6,3),(2,7,5),(8,9,1),(10,8,4),(11,10,6),(9,11,7)]
private def bridge : Rotation := [(0,0,1),(1,2,2)]
private def k33 : Rotation := [(0,1,2),(3,4,0),(3,5,6),(1,5,7),(8,4,7),(2,6,8)]
private def petersen : Rotation :=
  [(0,1,2),(3,0,4),(5,3,6),(7,5,8),(1,7,9),(10,11,2),(12,13,4),(14,10,6),(11,12,8),(13,14,9)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem spherical_fixture_counts :
    compareCounts theta 3 = (6,6) ∧ compareCounts tetrahedron 6 = (6,6) ∧
    compareCounts prism 9 = (6,6) ∧ compareCounts cube 12 = (24,24) ∧
    compareCounts bridge 3 = (0,0) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem nonplanar_fixture_counts :
    compareCounts k33 9 = (12,0) ∧ compareCounts petersen 15 = (0,0) := by decide

end SST.Penrose.CubicFixtures
