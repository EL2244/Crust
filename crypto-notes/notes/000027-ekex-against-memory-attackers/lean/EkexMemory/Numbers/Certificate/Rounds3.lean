import EkexMemory.Numbers.Certificate.Inverters0
import EkexMemory.Numbers.Certificate.Inverters1
import EkexMemory.Numbers.Certificate.Inverters2
import EkexMemory.Numbers.Certificate.Inverters3
import EkexMemory.Numbers.Checks

/-! # The masks of rounds 39 to 51

Written by scripts/certificate.py. -/

noncomputable section
namespace EkexMemory.Numbers

def round39 : Round where
  number := 39
  bob := [
    ⟨197, some ⟨use243, 1.01e-10, 2.364e-6, 0.1, 2.24e-10, 3754, 0.846, ⟨use244, 2, 0.00138, 0.99, 2.48e-11⟩⟩,
      [⟨use244, 2, 4.53e-6, 0.99, 5.86e-11⟩]⟩,
    ⟨198, some ⟨use245, 1.01e-10, 2.364e-6, 0.1, 2.02e-9, 3754, 0.846, ⟨use241, 2, 0.00138, 0.99, 1.9e-10⟩⟩,
      [⟨use241, 2, 4.53e-6, 0.99, 4.48e-10⟩]⟩,
    ⟨199, some ⟨use246, 1.01e-10, 2.364e-6, 0.1, 1.35e-8, 3754, 0.846, ⟨use247, 2, 0.00138, 0.99, 1.54e-9⟩⟩,
      [⟨use247, 2, 4.53e-6, 0.99, 3.64e-9⟩]⟩]
  alice := [
    ⟨7, none, [⟨use248, 7, 4.53e-6, 0.99, 2.76e-10⟩]⟩]
  walk := [⟨use249, 4, 4.53e-6, 0.99, 7.08e-11⟩]
  turn := (2.917e-9, 2.888e-6)
  origin := (8.006e-7, 2.279e-9)
  valid := by decide +kernel

def round40 : Round where
  number := 40
  bob := [
    ⟨199, some ⟨use250, 1.01e-10, 2.421e-6, 0.06, 2.57e-11, 3666, 0.836, ⟨use251, 2, 0.00138, 0.99, 3.8e-11⟩⟩,
      [⟨use251, 2, 4.53e-6, 0.99, 9.08e-11⟩]⟩,
    ⟨200, some ⟨use252, 1.01e-10, 2.421e-6, 0.06, 1.92e-10, 3666, 0.836, ⟨use248, 2, 0.00138, 0.99, 2.76e-10⟩⟩,
      [⟨use248, 2, 4.53e-6, 0.99, 6.6e-10⟩]⟩,
    ⟨201, some ⟨use253, 1.01e-10, 2.42e-6, 0.06, 1.4e-9, 3666, 0.836, ⟨use254, 2, 0.00138, 0.99, 2e-9⟩⟩,
      [⟨use254, 2, 4.53e-6, 0.99, 4.78e-9⟩]⟩]
  alice := [
    ⟨7, none, [⟨use255, 7, 4.53e-6, 0.99, 1.44e-11⟩]⟩]
  walk := [⟨use256, 6, 4.53e-6, 0.99, 2.14e-10⟩]
  turn := (2.917e-9, 3.856e-6)
  origin := (8.006e-7, 3.293e-10)
  valid := by decide +kernel

def round41 : Round where
  number := 41
  bob := [
    ⟨205, some ⟨use257, 1.01e-10, 3.088e-6, 0.1, 1.37e-9, 3578, 0.826, ⟨use258, 2, 0.00154, 0.99, 1.03e-10⟩⟩,
      [⟨use258, 2, 4.53e-6, 0.99, 2.48e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use259, 7, 4.53e-6, 0.99, 2.09e-11⟩]⟩]
  walk := [⟨use260, 6, 4.53e-6, 0.99, 2.89e-10⟩]
  turn := (2.917e-9, 1.624e-6)
  origin := (8.006e-7, 4.563e-10)
  valid := by decide +kernel

def round42 : Round where
  number := 42
  bob := [
    ⟨209, some ⟨use261, 1.01e-10, 3.167e-6, 0.06, 2.3e-9, 3489, 0.816, ⟨use262, 2, 0.00154, 0.99, 1.37e-10⟩⟩,
      [⟨use262, 2, 4.53e-6, 0.99, 3.35e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use263, 7, 4.53e-6, 0.99, 1.93e-11⟩]⟩]
  walk := [⟨use264, 6, 4.53e-6, 0.99, 3.45e-10⟩]
  turn := (2.917e-9, 2.166e-6)
  origin := (8.006e-7, 4.995e-10)
  valid := by decide +kernel

def round43 : Round where
  number := 43
  bob := [
    ⟨213, some ⟨use265, 1.01e-10, 3.167e-6, 0.06, 1.29e-9, 3399, 0.805, ⟨use266, 2, 0.00152, 0.99, 1.32e-10⟩⟩,
      [⟨use266, 2, 4.53e-6, 0.99, 3.27e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use267, 7, 4.53e-6, 0.99, 1.18e-11⟩]⟩]
  walk := [⟨use268, 6, 4.53e-6, 0.99, 1.77e-10⟩]
  turn := (2.917e-9, 2.103e-6)
  origin := (8.006e-7, 2.715e-10)
  valid := by decide +kernel

def round44 : Round where
  number := 44
  bob := [
    ⟨217, some ⟨use269, 1.01e-10, 3.169e-6, 0.1, 1.78e-9, 3308, 0.794, ⟨use270, 2, 0.0015, 0.99, 7.23e-11⟩⟩,
      [⟨use270, 2, 4.53e-6, 0.99, 1.83e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use271, 7, 4.53e-6, 0.99, 2.47e-11⟩]⟩]
  walk := [⟨use272, 6, 4.53e-6, 0.99, 4.68e-10⟩]
  turn := (2.917e-9, 1.18e-6)
  origin := (8.006e-7, 6.657e-10)
  valid := by decide +kernel

def round45 : Round where
  number := 45
  bob := [
    ⟨220, some ⟨use273, 1.01e-10, 3.217e-6, 0.06, 4.94e-10, 3216, 0.783, ⟨use271, 2, 0.00149, 0.99, 2.47e-11⟩⟩,
      [⟨use271, 2, 4.53e-6, 0.99, 6.31e-11⟩]⟩,
    ⟨221, some ⟨use274, 1.01e-10, 3.217e-6, 0.06, 3.27e-9, 3216, 0.783, ⟨use275, 2, 0.00149, 0.99, 1.94e-10⟩⟩,
      [⟨use275, 2, 4.53e-6, 0.99, 4.94e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use276, 7, 4.53e-6, 0.99, 2.28e-11⟩]⟩]
  walk := [⟨use277, 6, 4.53e-6, 0.99, 4.53e-10⟩]
  turn := (2.917e-9, 6.346e-7)
  origin := (8.006e-7, 6.355e-10)
  valid := by decide +kernel

def round46 : Round where
  number := 46
  bob := [
    ⟨220, some ⟨use278, 1.01e-10, 1.044e-6, 0.6, 2.02e-8, 3141, 0.782, ⟨use279, 3, 0.000848, 0.98, 1.05e-11⟩⟩,
      [⟨use280, 3, 9.07e-6, 0.374, 1.95e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use281, 8, 4.53e-6, 0.99, 2.29e-9⟩]⟩]
  walk := [⟨use282, 4, 4.53e-6, 0.99, 1.36e-10⟩]
  turn := (4.399e-9, 5.406e-7)
  origin := (8.006e-7, 1.846e-8)
  valid := by decide +kernel

def round47 : Round where
  number := 47
  bob := [
    ⟨217, some ⟨use283, 1.01e-10, 3.411e-7, 0.6, 4.86e-8, 3067, 0.781, ⟨use284, 2, 0.000484, 0.965, 8.71e-12⟩⟩,
      [⟨use285, 2, 9.07e-6, 0.384, 1.54e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use286, 9, 4.53e-6, 0.99, 9.69e-9⟩]⟩]
  walk := [⟨use287, 5, 4.53e-6, 0.99, 6.2e-10⟩]
  turn := (4.399e-9, 1.016e-6)
  origin := (8.006e-7, 7.815e-8)
  valid := by decide +kernel

def round48 : Round where
  number := 48
  bob := [
    ⟨217, some ⟨use288, 1.01e-10, 3.17e-10, 0.96, 2.9e-7, 2991, 0.778, ⟨use289, 2, 1.47e-5, 0.476, 4.15e-14⟩⟩,
      [⟨use290, 2, 9.07e-6, 0.211, 4.14e-13⟩]⟩,
    ⟨218, some ⟨use291, 1.01e-10, 3.17e-10, 0.96, 2.03e-6, 2991, 0.778, ⟨use292, 2, 1.47e-5, 0.532, 2.82e-13⟩⟩,
      [⟨use293, 2, 7.62e-6, 0.155, 7.68e-12⟩]⟩]
  alice := [
    ⟨7, none, [⟨use294, 187, 8.63e-5, 0.257, 5.25e-13⟩]⟩]
  walk := [⟨use295, 1, 4.53e-6, 0.99, 2.24e-9⟩]
  turn := (4.35e-9, 5.321e-6)
  origin := (9.194e-7, 2.245e-9)
  valid := by decide +kernel

def round49 : Round where
  number := 49
  bob := [
    ⟨195, none, [⟨use296, 195, 0.00464, 0.936, 1.29e-7⟩, ⟨use297, 195, 8.63e-5, 0.261, 2.46e-6⟩]⟩]
  alice := [
    ⟨7, none, [⟨use298, 180, 8.63e-5, 0.27, 4.13e-12⟩]⟩]
  walk := [⟨use294, 1, 0.00069, 0.387, 1.82e-9⟩]
  turn := (1.788e-7, 1.685e-6)
  origin := (6.347e-6, 1.854e-9)
  valid := by decide +kernel

def round50 : Round where
  number := 50
  bob := [
    ⟨187, none, [⟨use299, 187, 0.0039, 0.924, 2.13e-7⟩, ⟨use300, 187, 8.63e-5, 0.273, 3.74e-6⟩]⟩]
  alice := [
    ⟨7, none, [⟨use301, 172, 8.63e-5, 0.282, 3.14e-13⟩]⟩]
  walk := [⟨use301, 174, 0.00058, 0.0568, 8.12e-9⟩]
  turn := (1.788e-7, 2.732e-6)
  origin := (4.755e-6, 8.123e-9)
  valid := by decide +kernel

def round51 : Round where
  number := 51
  bob := [
    ⟨180, none, [⟨use302, 180, 0.00464, 0.937, 2.48e-7⟩, ⟨use303, 180, 8.63e-5, 0.285, 3.49e-6⟩]⟩,
    ⟨181, none, [⟨use304, 181, 0.0039, 0.925, 1.39e-6⟩, ⟨use305, 181, 8.63e-5, 0.285, 2.31e-5⟩]⟩]
  alice := [
    ⟨7, none, [⟨use306, 165, 8.63e-5, 0.29, 4.05e-13⟩]⟩]
  walk := [⟨use306, 167, 0.00058, 0.092, 6.66e-9⟩]
  turn := (1.788e-7, 4.387e-6)
  origin := (4.755e-6, 6.664e-9)
  valid := by decide +kernel

def rounds3 : List Round :=
  [round39, round40, round41, round42, round43, round44, round45, round46, round47, round48, round49, round50, round51]

end EkexMemory.Numbers
