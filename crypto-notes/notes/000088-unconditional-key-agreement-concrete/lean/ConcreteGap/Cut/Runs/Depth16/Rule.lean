import ConcreteGap.Cut.Certificate.Tools

/-!
# The rule of depth 16, and its lattice

The field is that of row 5 in the paper's table. The rule has the shape of the paper's, with fewer messages. It was found by
local search.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth16

def grid : Grid :=
  { b₁ := 1.404468, b₂ := 0.494036, σ := 0.05, h := 1 / 61, N := 60, keep := 1 - 59 / 10 ^ 12
    rows := 78, columns := 58, reach := 103, filterReach := 15, typeReach := 20
    scale := 46, tapScale := 41, bits := 42, room := 47 }

/-! ## The rule -/

def stage0 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3]
  messages := List.range 4
  half := 3; band := 3; sumBand := 0; drift := 3; gap := 1

def stage1 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5,
    5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 7, 8]
  half := 15; band := 6; sumBand := 6; drift := 6; gap := 7

def stage2 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5,
    5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9]
  messages := [0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9]
  half := 25; band := 10; sumBand := 12; drift := 0; gap := 17

def stage3 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6]
  messages := [0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 10, 11, 11, 12]
  half := 24; band := 12; sumBand := 14; drift := 3; gap := 19

def stage4 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 10, 11, 12, 12, 13, 13, 14]
  half := 29; band := 14; sumBand := 16; drift := 1; gap := 25

def stage5 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4,
    4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6]
  messages := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14, 14, 15, 15, 16]
  half := 34; band := 15; sumBand := 17; drift := 1; gap := 29

def stage6 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 16, 16, 17, 17, 18]
  half := 37; band := 16; sumBand := 18; drift := 1; gap := 33

def stage7 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 15, 16, 17, 17, 18, 18, 19]
  half := 41; band := 15; sumBand := 18; drift := 0; gap := 37

def stage8 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 17, 18, 18, 19, 19, 20]
  half := 43; band := 15; sumBand := 18; drift := 0; gap := 39

def stage9 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 17, 18, 18, 19, 20, 20, 21, 21, 22]
  half := 45; band := 15; sumBand := 17; drift := 0; gap := 41

def stage10 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 16, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23]
  half := 49; band := 15; sumBand := 17; drift := 0; gap := 45

def stage11 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 22, 22, 23, 23,
    24]
  half := 50; band := 14; sumBand := 16; drift := 1; gap := 47

def stage12 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 16, 17, 18, 19, 20, 21, 21, 22, 23, 23, 24,
    24, 25]
  half := 52; band := 14; sumBand := 16; drift := 0; gap := 49

def stage13 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 16, 17, 18, 19, 20, 21, 22, 23, 23, 24, 25, 25,
    26, 26, 27]
  half := 54; band := 14; sumBand := 15; drift := 0; gap := 51

def stage14 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 21, 22, 23, 24, 24, 25,
    26, 26, 27, 27, 28]
  half := 58; band := 13; sumBand := 16; drift := 0; gap := 55

def stage15 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 27,
    28, 29, 29, 30, 30, 31]
  half := 60; band := 14; sumBand := 15; drift := 0; gap := 57

def stage16 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := List.range 68
  half := 31; band := 36; sumBand := 17; drift := 0; gap := 4599

/-! ## The weights -/

tabulated chances[1, 1] := fun _ => grid.chances
tabulated toFine[78, 16] := grid.toFine
tabulated toCoarse[168, 12] := grid.toCoarse
def weights : Weights := ⟨grid, chances, toFine, toCoarse⟩

tabulated everyone[156, 12] := weights.neighborWeights fun _ => 2 ^ 64
tabulated pinned[156, 12] := weights.neighborWeights weights.pinnedChance
def start : State := ⟨.silent, 0, everyone, [], 0, [], 103⟩

end ConcreteGap.Certificate.Depth16
