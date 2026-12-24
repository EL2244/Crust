import ConcreteGap.Cut.Certificate.Tools

/-!
# The rule of depth 8, and its lattice

The field is that of row 1 in the paper's table. The rule has the shape of the paper's, with fewer messages in most rounds.
It was found by local search.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth8

def grid : Grid :=
  { b₁ := 1.383026, b₂ := 0.482948, σ := 0.035, h := 1 / 40, N := 41, keep := 1 - 6930 / 10 ^ 12
    rows := 48, columns := 39, reach := 66, filterReach := 16, typeReach := 8
    scale := 41, tapScale := 34, bits := 37, room := 42 }

/-! ## The rule -/

def stage0 : Stage where
  offsets := [0, 0, 1, 3, 3, 4, 4, 6, 6, 7, 7, 8, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12]
  messages := List.range 13
  half := 12; band := 12; sumBand := 0; drift := 12; gap := 1

def stage1 : Stage where
  offsets := [0, 0, 0, 2, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11,
    11, 12]
  messages := [0, 1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 15,
    15, 16]
  half := 36; band := 16; sumBand := 24; drift := 3; gap := 25

def stage2 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6,
    6, 6, 7]
  messages := [0, 1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 16, 16, 17, 17, 17,
    18, 18, 18, 18, 18, 18, 19]
  half := 39; band := 16; sumBand := 21; drift := 6; gap := 33

def stage3 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20,
    20, 21, 21, 21, 21, 21, 21, 22]
  half := 43; band := 16; sumBand := 21; drift := 2; gap := 39

def stage4 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 13, 14, 15, 16, 16, 17, 18, 18, 19, 20, 20, 21, 21,
    22, 22, 22, 23, 23, 23, 23, 23, 24]
  half := 49; band := 17; sumBand := 21; drift := 0; gap := 45

def stage5 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 22, 23, 23,
    24, 24, 25, 25, 26, 26, 26, 26, 27]
  half := 53; band := 18; sumBand := 22; drift := 0; gap := 49

def stage6 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 11, 12, 13, 14, 15, 16, 16, 17, 18, 19, 19, 20, 21, 22, 22, 23,
    24, 24, 25, 25, 26, 26, 27, 27, 27, 27, 28]
  half := 59; band := 18; sumBand := 22; drift := 1; gap := 55

def stage7 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 21, 22, 23, 24, 25, 26, 26,
    27, 28, 28, 29, 29, 30, 30, 31, 31, 31, 32]
  half := 61; band := 20; sumBand := 22; drift := 1; gap := 57

def stage8 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := List.range 71
  half := 32; band := 38; sumBand := 24; drift := 0; gap := 5005

/-! ## The weights -/

tabulated chances[1, 1] := fun _ => grid.chances
tabulated toFine[48, 16] := grid.toFine
tabulated toCoarse[112, 12] := grid.toCoarse
def weights : Weights := ⟨grid, chances, toFine, toCoarse⟩

tabulated everyone[96, 12] := weights.neighborWeights fun _ => 2 ^ 64
tabulated pinned[96, 12] := weights.neighborWeights weights.pinnedChance
def start : State := ⟨.silent, 0, everyone, [], 0, [], 66⟩

end ConcreteGap.Certificate.Depth8
