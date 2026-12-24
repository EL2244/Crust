import ConcreteGap.Cut.Certificate.Tools

/-!
# The rule of depth 14, and its lattice

The field is that of row 4 in the paper's table. The rule has the shape of the paper's, with fewer messages. It was found by
local search.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth14

def grid : Grid :=
  { b₁ := 1.400464, b₂ := 0.491816, σ := 0.05, h := 1 / 51, N := 50, keep := 1 - 297 / 10 ^ 12
    rows := 64, columns := 48, reach := 86, filterReach := 15, typeReach := 17
    scale := 46, tapScale := 41, bits := 42, room := 47 }

/-! ## The rule -/

def stage0 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3]
  messages := List.range 4
  half := 3; band := 3; sumBand := 0; drift := 3; gap := 1

def stage1 : Stage where
  offsets := [0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6,
    6, 6, 6, 7, 7, 7, 7, 7, 7, 8]
  messages := [0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8]
  half := 14; band := 6; sumBand := 6; drift := 5; gap := 7

def stage2 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10, 10, 11]
  half := 20; band := 11; sumBand := 11; drift := 4; gap := 17

def stage3 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 12, 12, 12, 13]
  half := 26; band := 11; sumBand := 15; drift := 0; gap := 23

def stage4 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12, 13, 13, 14, 14, 14, 14, 15]
  half := 30; band := 12; sumBand := 15; drift := 0; gap := 27

def stage5 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 12, 12, 13, 14, 14, 15, 15, 15, 15, 16]
  half := 34; band := 13; sumBand := 16; drift := 0; gap := 31

def stage6 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 12, 13, 14, 14, 15, 16, 16, 17, 17, 17, 17, 18]
  half := 36; band := 13; sumBand := 15; drift := 0; gap := 33

def stage7 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 13, 14, 15, 15, 16, 17, 17, 18, 18, 18, 18, 19]
  half := 40; band := 12; sumBand := 15; drift := 0; gap := 37

def stage8 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 14, 14, 15, 16, 16, 17, 18, 18, 19, 19, 19, 19, 20]
  half := 42; band := 12; sumBand := 15; drift := 1; gap := 39

def stage9 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 12, 13, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 20, 21]
  half := 44; band := 12; sumBand := 14; drift := 0; gap := 41

def stage10 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 3, 4]
  messages := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 20, 21, 21, 22, 22, 22,
    23]
  half := 46; band := 12; sumBand := 14; drift := 0; gap := 43

def stage11 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]
  messages := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 13, 14, 15, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22, 23,
    23, 23, 24]
  half := 49; band := 12; sumBand := 15; drift := 1; gap := 47

def stage12 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]
  messages := [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 22, 22, 23, 23,
    24, 24, 24, 25]
  half := 51; band := 12; sumBand := 14; drift := 0; gap := 49

def stage13 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]
  messages := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 23, 24, 25, 25, 26,
    26, 27, 27, 27, 28]
  half := 53; band := 13; sumBand := 14; drift := 0; gap := 51

def stage14 : Stage where
  offsets := [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]
  messages := List.range 61
  half := 28; band := 32; sumBand := 16; drift := 0; gap := 3705

/-! ## The weights -/

tabulated chances[1, 1] := fun _ => grid.chances
tabulated toFine[64, 16] := grid.toFine
tabulated toCoarse[142, 12] := grid.toCoarse
def weights : Weights := ⟨grid, chances, toFine, toCoarse⟩

tabulated everyone[128, 12] := weights.neighborWeights fun _ => 2 ^ 64
tabulated pinned[128, 12] := weights.neighborWeights weights.pinnedChance
def start : State := ⟨.silent, 0, everyone, [], 0, [], 86⟩

end ConcreteGap.Certificate.Depth14
