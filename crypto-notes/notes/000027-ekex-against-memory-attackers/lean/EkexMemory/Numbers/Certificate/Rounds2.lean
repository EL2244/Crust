import EkexMemory.Numbers.Certificate.Inverters0
import EkexMemory.Numbers.Certificate.Inverters1
import EkexMemory.Numbers.Certificate.Inverters2
import EkexMemory.Numbers.Checks

/-! # The masks of rounds 26 to 38

Written by scripts/certificate.py. -/

noncomputable section
namespace EkexMemory.Numbers

def round26 : Round where
  number := 26
  bob := [
    ⟨152, some ⟨use183, 1.01e-10, 2.153e-6, 0.1, 6.45e-10, 4804, 0.957, ⟨use181, 2, 0.00149, 0.99, 4.29e-11⟩⟩,
      [⟨use181, 2, 4.53e-6, 0.99, 8.96e-11⟩]⟩,
    ⟨153, some ⟨use184, 1.01e-10, 2.153e-6, 0.1, 7.52e-9, 4804, 0.957, ⟨use185, 2, 0.00149, 0.99, 4.77e-10⟩⟩,
      [⟨use185, 2, 4.53e-6, 0.99, 9.97e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use186, 7, 4.53e-6, 0.99, 1.46e-10⟩]⟩]
  walk := [⟨use187, 4, 4.53e-6, 0.99, 1.42e-12⟩]
  turn := (2.917e-9, 1.29e-6)
  origin := (8.006e-7, 1.17e-9)
  valid := by decide +kernel

def round27 : Round where
  number := 27
  bob := [
    ⟨154, some ⟨use188, 1.01e-10, 2.217e-6, 0.03, 1.42e-10, 4729, 0.95, ⟨use186, 2, 0.0015, 0.99, 1.46e-10⟩⟩,
      [⟨use186, 2, 4.53e-6, 0.99, 3.06e-10⟩]⟩,
    ⟨155, some ⟨use189, 1.01e-10, 2.217e-6, 0.03, 1.5e-9, 4729, 0.95, ⟨use190, 2, 0.0015, 0.99, 1.73e-9⟩⟩,
      [⟨use190, 2, 4.53e-6, 0.99, 3.63e-9⟩]⟩]
  alice := [
    ⟨7, none, [⟨use191, 7, 4.53e-6, 0.99, 9.84e-12⟩]⟩]
  walk := [⟨use192, 6, 4.53e-6, 0.99, 2.58e-10⟩]
  turn := (2.917e-9, 4.456e-6)
  origin := (8.006e-7, 3.368e-10)
  valid := by decide +kernel

def round28 : Round where
  number := 28
  bob := [
    ⟨159, some ⟨use193, 1.01e-10, 2.163e-6, 0.1, 1.61e-9, 4654, 0.942, ⟨use194, 2, 0.00147, 0.99, 1.13e-10⟩⟩,
      [⟨use194, 2, 4.53e-6, 0.99, 2.39e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use195, 7, 4.53e-6, 0.99, 3.31e-11⟩]⟩]
  walk := [⟨use196, 5, 4.53e-6, 0.99, 1.58e-11⟩]
  turn := (2.917e-9, 1.867e-6)
  origin := (8.006e-7, 2.807e-10)
  valid := by decide +kernel

def round29 : Round where
  number := 29
  bob := [
    ⟨160, some ⟨use197, 1.01e-10, 2.908e-6, 0.06, 5.05e-11, 4576, 0.934, ⟨use195, 2, 0.00169, 0.99, 3.31e-11⟩⟩,
      [⟨use195, 2, 4.53e-6, 0.99, 7.09e-11⟩]⟩,
    ⟨161, some ⟨use198, 1.01e-10, 2.908e-6, 0.06, 5.09e-10, 4577, 0.934, ⟨use199, 2, 0.00169, 0.99, 3.37e-10⟩⟩,
      [⟨use199, 2, 4.53e-6, 0.99, 7.21e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use200, 7, 4.53e-6, 0.99, 5.1e-12⟩]⟩]
  walk := [⟨use201, 6, 4.53e-6, 0.99, 3.01e-11⟩]
  turn := (2.917e-9, 8.318e-7)
  origin := (8.006e-7, 7.091e-11)
  valid := by decide +kernel

def round30 : Round where
  number := 30
  bob := [
    ⟨165, some ⟨use202, 1.01e-10, 2.207e-6, 0.1, 6.5e-10, 4499, 0.926, ⟨use203, 2, 0.00146, 0.99, 4.55e-11⟩⟩,
      [⟨use203, 2, 4.53e-6, 0.99, 9.81e-11⟩]⟩]
  alice := [
    ⟨7, none, [⟨use204, 7, 4.53e-6, 0.99, 1.39e-11⟩]⟩]
  walk := [⟨use205, 5, 4.53e-6, 0.99, 8.65e-12⟩]
  turn := (2.917e-9, 7.566e-7)
  origin := (8.006e-7, 1.199e-10)
  valid := by decide +kernel

def round31 : Round where
  number := 31
  bob := [
    ⟨169, some ⟨use206, 1.01e-10, 2.216e-6, 0.1, 3.66e-9, 4421, 0.918, ⟨use207, 2, 0.00145, 0.99, 1.33e-10⟩⟩,
      [⟨use207, 2, 4.53e-6, 0.99, 2.88e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use208, 7, 4.53e-6, 0.99, 6.93e-11⟩]⟩]
  walk := [⟨use209, 5, 4.53e-6, 0.99, 5.71e-11⟩]
  turn := (2.917e-9, 2.248e-6)
  origin := (8.006e-7, 6.116e-10)
  valid := by decide +kernel

def round32 : Round where
  number := 32
  bob := [
    ⟨172, some ⟨use210, 1.01e-10, 2.257e-6, 0.06, 1.35e-9, 4341, 0.91, ⟨use208, 2, 0.00145, 0.99, 6.93e-11⟩⟩,
      [⟨use208, 2, 4.53e-6, 0.99, 1.53e-10⟩]⟩,
    ⟨173, some ⟨use211, 1.01e-10, 2.257e-6, 0.1, 7.2e-9, 4341, 0.91, ⟨use212, 2, 0.00145, 0.99, 6.23e-10⟩⟩,
      [⟨use212, 2, 4.53e-6, 0.99, 1.37e-9⟩]⟩]
  alice := [
    ⟨7, none, [⟨use213, 7, 4.53e-6, 0.99, 1.51e-10⟩]⟩]
  walk := [⟨use214, 4, 4.53e-6, 0.99, 1.37e-11⟩]
  turn := (2.917e-9, 1.935e-6)
  origin := (8.006e-7, 1.222e-9)
  valid := by decide +kernel

def round33 : Round where
  number := 33
  bob := [
    ⟨174, some ⟨use215, 1.01e-10, 2.3e-6, 0.03, 1.75e-10, 4260, 0.901, ⟨use213, 2, 0.00145, 0.99, 1.51e-10⟩⟩,
      [⟨use213, 2, 4.53e-6, 0.99, 3.35e-10⟩]⟩,
    ⟨175, some ⟨use216, 1.01e-10, 2.3e-6, 0.03, 1.57e-9, 4260, 0.901, ⟨use217, 2, 0.00145, 0.99, 1.33e-9⟩⟩,
      [⟨use217, 2, 4.53e-6, 0.99, 2.94e-9⟩]⟩]
  alice := [
    ⟨7, none, [⟨use218, 7, 4.53e-6, 0.99, 9.63e-12⟩]⟩]
  walk := [⟨use219, 6, 4.53e-6, 0.99, 8.33e-11⟩]
  turn := (2.917e-9, 4.134e-6)
  origin := (8.006e-7, 1.604e-10)
  valid := by decide +kernel

def round34 : Round where
  number := 34
  bob := [
    ⟨179, some ⟨use220, 1.01e-10, 2.962e-6, 0.1, 1e-9, 4179, 0.893, ⟨use221, 2, 0.00163, 0.99, 7.58e-11⟩⟩,
      [⟨use221, 2, 4.53e-6, 0.99, 1.7e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use222, 7, 4.53e-6, 0.99, 1.54e-11⟩]⟩]
  walk := [⟨use223, 6, 4.53e-6, 0.99, 1.42e-10⟩]
  turn := (2.917e-9, 1.13e-6)
  origin := (8.006e-7, 2.653e-10)
  valid := by decide +kernel

def round35 : Round where
  number := 35
  bob := [
    ⟨183, some ⟨use224, 1.01e-10, 2.326e-6, 0.06, 2.28e-9, 4096, 0.884, ⟨use225, 2, 0.00143, 0.99, 1.29e-10⟩⟩,
      [⟨use225, 2, 4.53e-6, 0.99, 2.91e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use226, 7, 4.53e-6, 0.99, 2.75e-11⟩]⟩]
  walk := [⟨use227, 5, 4.53e-6, 0.99, 3.58e-11⟩]
  turn := (2.917e-9, 2.195e-6)
  origin := (8.006e-7, 2.559e-10)
  valid := by decide +kernel

def round36 : Round where
  number := 36
  bob := [
    ⟨186, some ⟨use228, 1.01e-10, 2.309e-6, 0.1, 6.7e-10, 4012, 0.875, ⟨use226, 2, 0.00141, 0.99, 2.75e-11⟩⟩,
      [⟨use226, 2, 4.53e-6, 0.99, 6.29e-11⟩]⟩,
    ⟨187, some ⟨use229, 1.01e-10, 2.309e-6, 0.1, 5.13e-9, 4012, 0.875, ⟨use230, 2, 0.00141, 0.99, 2.23e-10⟩⟩,
      [⟨use230, 2, 4.53e-6, 0.99, 5.08e-10⟩]⟩]
  alice := [
    ⟨7, none, [⟨use231, 7, 4.53e-6, 0.99, 9.68e-11⟩]⟩]
  walk := [⟨use232, 5, 4.53e-6, 0.99, 1.58e-10⟩]
  turn := (2.917e-9, 7.587e-7)
  origin := (8.006e-7, 9.325e-10)
  valid := by decide +kernel

def round37 : Round where
  number := 37
  bob := [
    ⟨190, some ⟨use233, 1.01e-10, 3e-6, 0.1, 1.53e-9, 3927, 0.865, ⟨use231, 2, 0.00159, 0.99, 9.68e-11⟩⟩,
      [⟨use231, 2, 4.53e-6, 0.99, 2.24e-10⟩]⟩,
    ⟨191, some ⟨use234, 1.01e-10, 2.359e-6, 0.06, 1.51e-8, 3927, 0.865, ⟨use235, 2, 0.00141, 0.99, 8.29e-10⟩⟩,
      [⟨use235, 2, 4.53e-6, 0.99, 1.92e-9⟩]⟩]
  alice := [
    ⟨7, none, [⟨use236, 7, 4.53e-6, 0.99, 1.64e-10⟩]⟩]
  walk := [⟨use237, 5, 4.53e-6, 0.99, 2.94e-10⟩]
  turn := (2.917e-9, 2.55e-6)
  origin := (8.006e-7, 1.607e-9)
  valid := by decide +kernel

def round38 : Round where
  number := 38
  bob := [
    ⟨194, some ⟨use238, 1.01e-10, 2.344e-6, 0.06, 2.22e-9, 3841, 0.856, ⟨use236, 2, 0.00139, 0.99, 1.64e-10⟩⟩,
      [⟨use236, 2, 4.53e-6, 0.99, 3.81e-10⟩]⟩,
    ⟨195, some ⟨use239, 1.01e-10, 2.343e-6, 0.1, 1.02e-8, 3842, 0.856, ⟨use240, 2, 0.00139, 0.99, 1.24e-9⟩⟩,
      [⟨use240, 2, 4.53e-6, 0.99, 2.9e-9⟩]⟩]
  alice := [
    ⟨7, none, [⟨use241, 7, 4.53e-6, 0.99, 1.9e-10⟩]⟩]
  walk := [⟨use242, 4, 4.53e-6, 0.99, 4.14e-11⟩]
  turn := (2.917e-9, 4.42e-6)
  origin := (8.006e-7, 1.562e-9)
  valid := by decide +kernel

def rounds2 : List Round :=
  [round26, round27, round28, round29, round30, round31, round32, round33, round34, round35, round36, round37, round38]

end EkexMemory.Numbers
