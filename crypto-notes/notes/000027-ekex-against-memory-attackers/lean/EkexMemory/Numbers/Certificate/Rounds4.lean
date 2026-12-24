import EkexMemory.Numbers.Certificate.Inverters0
import EkexMemory.Numbers.Certificate.Inverters1
import EkexMemory.Numbers.Certificate.Inverters2
import EkexMemory.Numbers.Certificate.Inverters3
import EkexMemory.Numbers.Certificate.Inverters4
import EkexMemory.Numbers.Checks

/-! # The masks of rounds 52 to 64

Written by scripts/certificate.py. -/

noncomputable section
namespace EkexMemory.Numbers

def round52 : Round where
  number := 52
  bob := [
    ⟨171, none, [⟨use307, 171, 8.63e-5, 0.293, 1.19e-7⟩]⟩,
    ⟨173, none, [⟨use308, 173, 0.00656, 0.9, 3.68e-7⟩, ⟨use309, 173, 8.63e-5, 0.293, 6.59e-6⟩]⟩]
  alice := [
    ⟨7, none, [⟨use310, 158, 8.63e-5, 0.301, 8.73e-14⟩]⟩]
  walk := [⟨use310, 160, 0.00058, 0.123, 1.12e-9⟩]
  turn := (1.788e-7, 2.013e-6)
  origin := (4.755e-6, 1.121e-9)
  valid := by decide +kernel

def round53 : Round where
  number := 53
  bob := [
    ⟨166, none, [⟨use311, 166, 0.00464, 0.938, 1.63e-7⟩, ⟨use312, 166, 8.63e-5, 0.301, 2.38e-6⟩]⟩,
    ⟨167, none, [⟨use313, 167, 0.00464, 0.938, 1.25e-6⟩, ⟨use314, 167, 8.63e-5, 0.301, 1.96e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use315, 153, 8.63e-5, 0.309, 8.6e-12⟩]⟩]
  walk := [⟨use315, 155, 0.00058, 0.142, 9.76e-8⟩]
  turn := (1.788e-7, 3.256e-6)
  origin := (4.755e-6, 9.767e-8)
  valid := by decide +kernel

def round54 : Round where
  number := 54
  bob := [
    ⟨157, none, [⟨use316, 157, 8.63e-5, 0.309, 5.74e-8⟩]⟩]
  alice := [
    ⟨7, none, [⟨use317, 144, 8.63e-5, 0.316, 2.98e-14⟩]⟩]
  walk := [⟨use317, 146, 0.00058, 0.159, 3.09e-10⟩]
  turn := (1.788e-7, 6.889e-7)
  origin := (4.755e-6, 3.093e-10)
  valid := by decide +kernel

def round55 : Round where
  number := 55
  bob := [
    ⟨152, none, [⟨use318, 152, 0.00464, 0.939, 2.36e-7⟩, ⟨use319, 152, 8.63e-5, 0.316, 2.83e-6⟩]⟩,
    ⟨153, none, [⟨use320, 153, 0.00464, 0.939, 1.91e-6⟩, ⟨use321, 153, 8.63e-5, 0.319, 2.4e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use322, 140, 8.63e-5, 0.323, 1.55e-12⟩]⟩]
  walk := [⟨use322, 142, 0.00058, 0.173, 1.51e-8⟩]
  turn := (1.788e-7, 4.762e-6)
  origin := (4.755e-6, 1.512e-8)
  valid := by decide +kernel

def round56 : Round where
  number := 56
  bob := [
    ⟨146, none, [⟨use323, 146, 0.00464, 0.939, 1.7e-7⟩, ⟨use324, 146, 8.63e-5, 0.323, 2.14e-6⟩]⟩,
    ⟨147, none, [⟨use325, 147, 0.00552, 0.949, 1.6e-6⟩, ⟨use326, 147, 8.63e-5, 0.323, 2.07e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use327, 134, 4.31e-5, 0.238, 7.94e-14⟩]⟩]
  walk := [⟨use327, 136, 0.000345, 0.377, 2.62e-10⟩]
  turn := (1.788e-7, 3.694e-6)
  origin := (2.187e-6, 2.627e-10)
  valid := by decide +kernel

def round57 : Round where
  number := 57
  bob := [
    ⟨138, none, [⟨use328, 138, 8.63e-5, 0.33, 4.01e-8⟩]⟩,
    ⟨140, none, [⟨use329, 140, 0.00464, 0.939, 3.52e-7⟩, ⟨use330, 140, 8.63e-5, 0.33, 4.73e-6⟩]⟩,
    ⟨141, none, [⟨use331, 141, 0.00781, 0.918, 3.08e-6⟩, ⟨use332, 141, 0.000102, 0.496, 3.07e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use333, 127, 4.31e-5, 0.247, 1.6e-15⟩]⟩]
  walk := [⟨use333, 129, 0.000345, 0.382, 5.39e-12⟩]
  turn := (1.847e-7, 4.429e-6)
  origin := (2.187e-6, 5.403e-12)
  valid := by decide +kernel

def round58 : Round where
  number := 58
  bob := [
    ⟨132, none, [⟨use334, 132, 4.31e-5, 0.247, 9.53e-9⟩]⟩,
    ⟨134, none, [⟨use335, 134, 0.00276, 0.896, 3.31e-7⟩, ⟨use336, 134, 4.31e-5, 0.247, 1.69e-5⟩]⟩,
    ⟨135, none, [⟨use337, 135, 0.00552, 0.949, 3.39e-6⟩, ⟨use338, 135, 8.63e-5, 0.337, 4.4e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use339, 120, 4.31e-5, 0.255, 3.58e-15⟩]⟩]
  walk := [⟨use333, 1, 0.000345, 0.382, 5.39e-12⟩]
  turn := (5.577e-8, 4.474e-6)
  origin := (2.187e-6, 5.419e-12)
  valid := by decide +kernel

def round59 : Round where
  number := 59
  bob := [
    ⟨128, none, [⟨use340, 128, 6.1e-5, 0.439, 1.39e-7⟩]⟩,
    ⟨129, none, [⟨use341, 129, 0.00552, 0.979, 1.65e-6⟩, ⟨use342, 129, 5.13e-5, 0.463, 9.58e-6⟩]⟩]
  alice := [
    ⟨7, none, [⟨use343, 115, 4.31e-5, 0.263, 1.45e-13⟩]⟩]
  walk := [⟨use344, 1, 0.000345, 0.387, 4.72e-11⟩]
  turn := (8.713e-8, 3.232e-6)
  origin := (2.187e-6, 4.837e-11)
  valid := by decide +kernel

def round60 : Round where
  number := 60
  bob := [
    ⟨122, none, [⟨use345, 122, 4.31e-5, 0.263, 7.83e-9⟩]⟩,
    ⟨123, none, [⟨use346, 123, 6.1e-5, 0.442, 1.52e-7⟩]⟩]
  alice := [
    ⟨7, none, [⟨use347, 110, 4.31e-5, 0.263, 9.69e-13⟩]⟩]
  walk := [⟨use343, 1, 0.000345, 0.392, 5.05e-10⟩]
  turn := (4.831e-8, 2.382e-7)
  origin := (2.187e-6, 5.128e-10)
  valid := by decide +kernel

def round61 : Round where
  number := 61
  bob := [
    ⟨118, none, [⟨use348, 118, 5.13e-5, 0.471, 4.73e-8⟩]⟩,
    ⟨119, none, [⟨use349, 119, 7.25e-5, 0.57, 4.39e-7⟩]⟩]
  alice := [
    ⟨7, none, [⟨use350, 103, 4.31e-5, 0.271, 1.09e-12⟩]⟩]
  walk := [⟨use350, 105, 0.000345, 0.397, 3.86e-9⟩]
  turn := (6.841e-8, 9.594e-7)
  origin := (2.187e-6, 3.869e-9)
  valid := by decide +kernel

def round62 : Round where
  number := 62
  bob := [
    ⟨112, none, [⟨use351, 112, 6.1e-5, 0.448, 1.02e-7⟩]⟩,
    ⟨113, none, [⟨use352, 113, 7.25e-5, 0.572, 3.15e-7⟩]⟩,
    ⟨114, none, [⟨use353, 114, 8.63e-5, 0.659, 8.47e-7⟩]⟩,
    ⟨115, none, [⟨use354, 115, 0.00464, 0.97, 2.77e-6⟩, ⟨use355, 115, 5.13e-5, 0.471, 1.57e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use356, 98, 4.31e-5, 0.271, 1.02e-11⟩]⟩]
  walk := [⟨use356, 100, 0.000345, 0.397, 3.62e-8⟩]
  turn := (9.765e-8, 4.923e-6)
  origin := (2.187e-6, 3.629e-8)
  valid := by decide +kernel

def round63 : Round where
  number := 63
  bob := [
    ⟨106, none, [⟨use357, 106, 6.1e-5, 0.449, 2.28e-7⟩]⟩,
    ⟨108, none, [⟨use358, 108, 0.00328, 0.966, 9.53e-7⟩, ⟨use359, 108, 4.31e-5, 0.229, 1.08e-5⟩]⟩,
    ⟨109, none, [⟨use360, 109, 0.00656, 0.979, 3.68e-6⟩, ⟨use361, 109, 6.1e-5, 0.45, 1.1e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use362, 89, 4.31e-5, 0.279, 3.78e-13⟩]⟩]
  walk := [⟨use362, 91, 0.00029, 0.0485, 1.14e-8⟩]
  turn := (8.186e-8, 7.782e-6)
  origin := (1.789e-6, 1.141e-8)
  valid := by decide +kernel

def round64 : Round where
  number := 64
  bob := [
    ⟨99, none, [⟨use363, 99, 6.1e-5, 0.451, 1.1e-7⟩]⟩,
    ⟨100, none, [⟨use364, 100, 7.25e-5, 0.574, 3.66e-7⟩]⟩,
    ⟨101, none, [⟨use365, 101, 8.63e-5, 0.661, 1.07e-6⟩]⟩,
    ⟨102, none, [⟨use366, 102, 0.00464, 0.97, 2.1e-6⟩, ⟨use367, 102, 5.13e-5, 0.451, 1.17e-5⟩]⟩,
    ⟨103, none, [⟨use368, 103, 0.00781, 0.975, 8.05e-6⟩, ⟨use369, 103, 6.1e-5, 0.452, 2.63e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use370, 85, 4.31e-5, 0.279, 5.49e-13⟩]⟩]
  walk := [⟨use370, 87, 0.00029, 0.0485, 1.65e-8⟩]
  turn := (9.765e-8, 1.273e-5)
  origin := (1.789e-6, 1.651e-8)
  valid := by decide +kernel

def rounds4 : List Round :=
  [round52, round53, round54, round55, round56, round57, round58, round59, round60, round61, round62, round63, round64]

end EkexMemory.Numbers
