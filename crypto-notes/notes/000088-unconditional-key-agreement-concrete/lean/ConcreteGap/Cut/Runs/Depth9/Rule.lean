import ConcreteGap.Cut.Certificate.Tools

/-!
# The rule of depth 9, and its lattice

The field is that of row 2 in the paper's table. The rule has the shape of the paper's, with fewer messages. It was found by
local search.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth9

def grid : Grid :=
  { b₁ := 1.390667, b₂ := 0.486955, σ := 0.05, h := 1 / 39, N := 40, keep := 1 - 4054 / 10 ^ 12
    rows := 51, columns := 41, reach := 64, filterReach := 14, typeReach := 13
    scale := 43, tapScale := 36, bits := 39, room := 44 }

/-! ## The rule -/

def stage0 : Stage where
  offsets := [0, 0, 1, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 8]
  messages := List.range 9
  half := 8; band := 8; sumBand := 0; drift := 8; gap := 1

def stage1 : Stage where
  offsets := [0, 0, 1, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10,
    10, 11, 11, 11, 11, 11, 12]
  messages := [0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 10, 10, 10, 11]
  half := 28; band := 11; sumBand := 16; drift := 4; gap := 17

def stage2 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6,
    6, 6, 6, 7]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 14, 15]
  half := 29; band := 12; sumBand := 16; drift := 5; gap := 23

def stage3 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5,
    5, 5, 5, 5, 5, 6]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16,
    16, 17]
  half := 36; band := 14; sumBand := 17; drift := 2; gap := 31

def stage4 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 10, 10, 11, 12, 13, 13, 14, 14, 15, 15, 16, 16, 16, 17, 17, 17, 17,
    18]
  half := 38; band := 14; sumBand := 17; drift := 2; gap := 35

def stage5 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 11, 11, 12, 13, 14, 15, 15, 16, 17, 17, 18, 18, 18, 19, 19, 19, 19,
    20]
  half := 40; band := 14; sumBand := 17; drift := 0; gap := 37

def stage6 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20,
    20, 21]
  half := 44; band := 14; sumBand := 17; drift := 0; gap := 41

def stage7 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 14, 15, 16, 16, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22,
    22, 22, 23]
  half := 46; band := 14; sumBand := 17; drift := 0; gap := 43

def stage8 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24,
    25, 25, 25, 25, 26]
  half := 50; band := 16; sumBand := 17; drift := 0; gap := 47

def stage9 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := List.range 58
  half := 26; band := 31; sumBand := 19; drift := 1; gap := 3339

/-! ## The weights -/

tabulated chances[1, 1] := fun _ => grid.chances
tabulated toFine[51, 16] := grid.toFine
tabulated toCoarse[110, 12] := grid.toCoarse
def weights : Weights := ⟨grid, chances, toFine, toCoarse⟩

tabulated everyone[102, 12] := weights.neighborWeights fun _ => 2 ^ 64
tabulated pinned[102, 12] := weights.neighborWeights weights.pinnedChance
def start : State := ⟨.silent, 0, everyone, [], 0, [], 64⟩

end ConcreteGap.Certificate.Depth9
