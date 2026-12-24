import EKEX.Numbers.Certificate.Inverters

/-! # The masks of rounds 30 to 59

Written by scripts/certificate.py. -/

noncomputable section
namespace EKEX.Numbers

def round30 : Round where
  number := 30
  bob := [
    ⟨50, some ⟨⟨size122, method181⟩, 1.01e-10, 9.309e-6, 0.4, 4.05e-10, 2759, 0.958,
      ⟨⟨size121, method179⟩, 2, 0.0031, 0.99, 2.09e-12⟩⟩,
     [⟨⟨size121, method179⟩, 2, 7.62e-6, 0.99, 4.37e-12⟩]⟩,
    ⟨51, some ⟨⟨size122, method181⟩, 1.01e-10, 9.304e-6, 0.4, 2.93e-8, 2760, 0.958,
      ⟨⟨size121, method179⟩, 2, 0.0031, 0.99, 1.52e-10⟩⟩,
     [⟨⟨size121, method179⟩, 2, 7.62e-6, 0.99, 3.16e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size122, method182⟩, 3, 7.62e-6, 0.99, 1.36e-12⟩]⟩]
  walk := [⟨⟨size122, method183⟩, 2, 7.62e-6, 0.99, 4.59e-12⟩]
  negation := (3.818e-9, 2.727e-7)
  origin := (8.012e-7, 1.004e-11)
  valid := by decide +kernel

def round31 : Round where
  number := 31
  bob := [
    ⟨52, some ⟨⟨size123, method184⟩, 1.01e-10, 7.446e-6, 0.5, 8.19e-10, 2735, 0.953,
      ⟨⟨size122, method182⟩, 2, 0.00276, 0.99, 1.36e-12⟩⟩,
     [⟨⟨size122, method182⟩, 2, 7.62e-6, 0.99, 2.86e-12⟩]⟩,
    ⟨53, some ⟨⟨size123, method184⟩, 1.01e-10, 7.445e-6, 0.5, 5.93e-8, 2735, 0.953,
      ⟨⟨size122, method182⟩, 2, 0.00276, 0.99, 9.83e-11⟩⟩,
     [⟨⟨size122, method182⟩, 2, 7.62e-6, 0.99, 2.07e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size123, method185⟩, 3, 7.62e-6, 0.99, 3.54e-12⟩]⟩]
  walk := [⟨⟨size123, method186⟩, 2, 7.62e-6, 0.99, 4.56e-12⟩]
  negation := (3.818e-9, 2.794e-7)
  origin := (8.012e-7, 1.873e-11)
  valid := by decide +kernel

def round32 : Round where
  number := 32
  bob := [
    ⟨54, some ⟨⟨size124, method187⟩, 1.01e-10, 9.302e-8, 0.9, 9.99e-8, 2710, 0.949,
      ⟨⟨size123, method185⟩, 2, 0.000307, 0.99, 3.54e-12⟩⟩,
     [⟨⟨size123, method185⟩, 2, 7.62e-6, 0.99, 7.45e-12⟩]⟩,
    ⟨55, some ⟨⟨size124, method187⟩, 1.01e-10, 9.3e-8, 0.9, 7.23e-6, 2710, 0.949,
      ⟨⟨size123, method185⟩, 2, 0.000307, 0.99, 2.56e-10⟩⟩,
     [⟨⟨size123, method185⟩, 2, 7.62e-6, 0.99, 5.39e-10⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size124, method185⟩, 2, 7.62e-6, 0.99, 8.53e-8⟩]⟩,
    ⟨3, none, [⟨⟨size124, method185⟩, 3, 7.62e-6, 0.99, 6.18e-6⟩]⟩]
  walk := [⟨⟨size124, method185⟩, 2, 7.62e-6, 0.99, 7.31e-8⟩]
  negation := (3.818e-9, 1.903e-5)
  origin := (8.012e-7, 6.51e-6)
  valid := by decide +kernel

def round33 : Round where
  number := 33
  bob := [
    ⟨54, some ⟨⟨size125, method188⟩, 1.01e-10, 2.993e-7, 0.8, 7.02e-9, 2683, 0.944,
      ⟨⟨size100, method189⟩, 2, 0.000548, 0.356, 3.61e-14⟩⟩,
     [⟨⟨size100, method190⟩, 2, 0.000244, 0.215, 7.37e-11⟩,
      ⟨⟨size124, method185⟩, 2, 7.62e-6, 0.99, 1.31e-5⟩]⟩,
    ⟨55, some ⟨⟨size125, method191⟩, 1.01e-10, 1.886e-7, 0.9, 4.88e-7, 2683, 0.944,
      ⟨⟨size100, method186⟩, 2, 0.000435, 0.329, 1.78e-12⟩⟩,
     [⟨⟨size100, method192⟩, 2, 0.000274, 0.336, 1.08e-10⟩,
      ⟨⟨size100, method193⟩, 2, 0.000122, 0.299, 1.53e-6⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size125, method194⟩, 2, 7.62e-6, 0.99, 5.33e-9⟩]⟩,
    ⟨3, none, [⟨⟨size125, method194⟩, 3, 7.62e-6, 0.99, 3.86e-7⟩]⟩]
  walk := [⟨⟨size125, method194⟩, 2, 7.62e-6, 0.99, 4.54e-9⟩]
  negation := (6.313e-8, 1.098e-6)
  origin := (8.012e-7, 4.066e-7)
  valid := by decide +kernel

def round34 : Round where
  number := 34
  bob := [
    ⟨54, some ⟨⟨size126, method195⟩, 1.01e-10, 6.046e-7, 0.8, 9.44e-10, 2657, 0.94,
      ⟨⟨size101, method196⟩, 2, 0.000775, 0.345, 7.75e-15⟩⟩,
     [⟨⟨size101, method197⟩, 2, 0.000244, 0.205, 6.05e-11⟩,
      ⟨⟨size125, method194⟩, 2, 7.62e-6, 0.99, 8.21e-7⟩]⟩,
    ⟨55, some ⟨⟨size126, method198⟩, 1.01e-10, 3.022e-7, 0.8, 6.33e-8, 2657, 0.94,
      ⟨⟨size101, method199⟩, 2, 0.000548, 0.403, 6.71e-13⟩⟩,
     [⟨⟨size101, method200⟩, 2, 0.000274, 0.33, 9.39e-11⟩,
      ⟨⟨size101, method201⟩, 2, 0.000122, 0.292, 1.05e-6⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size126, method202⟩, 3, 7.62e-6, 0.99, 9.22e-12⟩]⟩]
  walk := [⟨⟨size126, method203⟩, 2, 7.62e-6, 0.99, 4.47e-12⟩]
  negation := (6.313e-8, 1.44e-7)
  origin := (8.012e-7, 4.136e-11)
  valid := by decide +kernel

def round35 : Round where
  number := 35
  bob := [
    ⟨54, some ⟨⟨size127, method204⟩, 1.01e-10, 2.461e-5, 0.5, 1.76e-9, 2631, 0.935,
      ⟨⟨size126, method202⟩, 2, 0.00492, 0.99, 9.22e-12⟩⟩,
     [⟨⟨size126, method202⟩, 2, 7.62e-6, 0.99, 1.98e-11⟩]⟩,
    ⟨55, some ⟨⟨size127, method204⟩, 1.01e-10, 2.461e-5, 0.5, 1.27e-7, 2631, 0.935,
      ⟨⟨size126, method202⟩, 2, 0.00492, 0.99, 6.67e-10⟩⟩,
     [⟨⟨size126, method202⟩, 2, 7.62e-6, 0.99, 1.43e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size127, method205⟩, 3, 7.62e-6, 0.99, 5.84e-13⟩]⟩]
  walk := [⟨⟨size127, method206⟩, 2, 7.62e-6, 0.99, 4.44e-12⟩]
  negation := (3.818e-9, 8.528e-7)
  origin := (8.012e-7, 6.777e-12)
  valid := by decide +kernel

def round36 : Round where
  number := 36
  bob := [
    ⟨56, some ⟨⟨size129, method207⟩, 1.01e-10, 9.684e-8, 0.9, 1.65e-8, 2605, 0.93,
      ⟨⟨size127, method205⟩, 2, 0.000307, 0.99, 5.84e-13⟩⟩,
     [⟨⟨size127, method205⟩, 2, 7.62e-6, 0.99, 1.26e-12⟩]⟩,
    ⟨57, some ⟨⟨size129, method207⟩, 1.01e-10, 9.679e-8, 0.9, 1.19e-6, 2606, 0.93,
      ⟨⟨size127, method205⟩, 2, 0.000307, 0.99, 4.21e-11⟩⟩,
     [⟨⟨size127, method205⟩, 2, 7.62e-6, 0.99, 9.05e-11⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size129, method208⟩, 2, 7.62e-6, 0.99, 1.42e-8⟩]⟩,
    ⟨3, none, [⟨⟨size129, method208⟩, 3, 7.62e-6, 0.99, 1.03e-6⟩]⟩]
  walk := [⟨⟨size129, method208⟩, 2, 7.62e-6, 0.99, 1.18e-8⟩]
  negation := (3.818e-9, 3.132e-6)
  origin := (8.012e-7, 1.085e-6)
  valid := by decide +kernel

def round37 : Round where
  number := 37
  bob := [
    ⟨56, some ⟨⟨size130, method207⟩, 1.01e-10, 3.118e-7, 0.8, 1.16e-9, 2578, 0.925,
      ⟨⟨size103, method209⟩, 2, 0.000548, 0.355, 2.74e-14⟩⟩,
     [⟨⟨size103, method210⟩, 2, 0.000244, 0.162, 4.66e-11⟩,
      ⟨⟨size129, method208⟩, 2, 7.62e-6, 0.99, 2.21e-6⟩]⟩,
    ⟨57, some ⟨⟨size130, method207⟩, 1.01e-10, 3.116e-7, 0.8, 8.36e-8, 2579, 0.925,
      ⟨⟨size103, method211⟩, 2, 0.000548, 0.403, 5.86e-13⟩⟩,
     [⟨⟨size103, method212⟩, 2, 0.000274, 0.307, 7.35e-11⟩,
      ⟨⟨size103, method213⟩, 2, 0.000122, 0.265, 5.17e-7⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size130, method208⟩, 2, 7.62e-6, 0.99, 8.83e-10⟩]⟩,
    ⟨3, none, [⟨⟨size130, method208⟩, 3, 7.62e-6, 0.99, 6.39e-8⟩]⟩]
  walk := [⟨⟨size130, method208⟩, 2, 7.62e-6, 0.99, 7.31e-10⟩]
  negation := (6.313e-8, 1.9e-7)
  origin := (8.012e-7, 6.729e-8)
  valid := by decide +kernel

def round38 : Round where
  number := 38
  bob := [
    ⟨56, some ⟨⟨size131, method214⟩, 1.01e-10, 6.35e-6, 0.5, 2.92e-10, 2551, 0.92,
      ⟨⟨size111, method207⟩, 2, 0.00246, 0.894, 5.33e-13⟩⟩,
     [⟨⟨size111, method215⟩, 2, 0.000193, 0.417, 2.96e-11⟩,
      ⟨⟨size130, method208⟩, 2, 7.62e-6, 0.99, 1.39e-7⟩]⟩,
    ⟨57, some ⟨⟨size131, method214⟩, 1.01e-10, 6.346e-6, 0.5, 2.11e-8, 2552, 0.92,
      ⟨⟨size111, method207⟩, 2, 0.00246, 0.922, 3.72e-11⟩⟩,
     [⟨⟨size111, method216⟩, 2, 0.000193, 0.274, 3.83e-10⟩,
      ⟨⟨size111, method217⟩, 2, 3.84e-5, 0.288, 1.26e-6⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size131, method218⟩, 3, 7.62e-6, 0.99, 7.98e-9⟩]⟩]
  walk := [⟨⟨size131, method218⟩, 2, 7.62e-6, 0.99, 9.07e-11⟩]
  negation := (9.484e-9, 1.112e-7)
  origin := (8.012e-7, 3.202e-8)
  valid := by decide +kernel

def round39 : Round where
  number := 39
  bob := [
    ⟨58, some ⟨⟨size132, method219⟩, 1.01e-10, 2.006e-7, 0.9, 4.53e-8, 2525, 0.916,
      ⟨⟨size104, method220⟩, 2, 0.000435, 0.278, 7.22e-14⟩⟩,
     [⟨⟨size104, method221⟩, 2, 0.000345, 0.283, 1.36e-12⟩,
      ⟨⟨size131, method218⟩, 2, 7.62e-6, 0.99, 1.75e-8⟩]⟩,
    ⟨59, some ⟨⟨size132, method222⟩, 1.01e-10, 9.989e-8, 0.9, 3.07e-6, 2525, 0.916,
      ⟨⟨size104, method223⟩, 2, 0.000307, 0.26, 6.84e-12⟩⟩,
     [⟨⟨size104, method221⟩, 2, 0.000244, 0.198, 1.41e-10⟩,
      ⟨⟨size131, method218⟩, 2, 7.62e-6, 0.99, 1.26e-6⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size132, method224⟩, 2, 7.62e-6, 0.99, 3.65e-8⟩]⟩,
    ⟨3, none, [⟨⟨size132, method224⟩, 3, 7.62e-6, 0.99, 2.64e-6⟩]⟩]
  walk := [⟨⟨size132, method224⟩, 2, 7.62e-6, 0.99, 2.98e-8⟩]
  negation := (3.818e-9, 6.687e-6)
  origin := (8.012e-7, 2.78e-6)
  valid := by decide +kernel

def round40 : Round where
  number := 40
  bob := [
    ⟨58, some ⟨⟨size133, method225⟩, 1.01e-10, 2.028e-7, 0.9, 5.64e-9, 2497, 0.91,
      ⟨⟨size105, method226⟩, 2, 0.000435, 0.278, 6.44e-14⟩⟩,
     [⟨⟨size105, method227⟩, 2, 0.000244, 0.297, 2.95e-11⟩,
      ⟨⟨size132, method224⟩, 2, 7.62e-6, 0.99, 5.81e-6⟩]⟩,
    ⟨59, some ⟨⟨size133, method225⟩, 1.01e-10, 2.028e-7, 0.9, 4.08e-7, 2497, 0.911,
      ⟨⟨size105, method228⟩, 2, 0.000435, 0.328, 1.1e-12⟩⟩,
     [⟨⟨size105, method229⟩, 2, 0.000193, 0.277, 9.82e-10⟩,
      ⟨⟨size105, method230⟩, 2, 9.68e-5, 0.267, 6.32e-6⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size133, method231⟩, 2, 7.62e-6, 0.99, 4.56e-9⟩]⟩,
    ⟨3, none, [⟨⟨size133, method231⟩, 3, 7.62e-6, 0.99, 3.3e-7⟩]⟩]
  walk := [⟨⟨size133, method231⟩, 2, 7.62e-6, 0.99, 3.7e-9⟩]
  negation := (4.107e-8, 9.029e-7)
  origin := (8.012e-7, 3.474e-7)
  valid := by decide +kernel

def round41 : Round where
  number := 41
  bob := [
    ⟨58, some ⟨⟨size134, method232⟩, 1.01e-10, 6.509e-7, 0.8, 3.96e-10, 2470, 0.905,
      ⟨⟨size106, method233⟩, 2, 0.000775, 0.345, 5.59e-15⟩⟩,
     [⟨⟨size106, method234⟩, 2, 0.000244, 0.288, 2.48e-11⟩,
      ⟨⟨size133, method231⟩, 2, 7.62e-6, 0.99, 7.3e-7⟩]⟩,
    ⟨59, some ⟨⟨size134, method235⟩, 1.01e-10, 3.253e-7, 0.8, 2.69e-8, 2470, 0.906,
      ⟨⟨size106, method236⟩, 2, 0.000548, 0.403, 4.62e-13⟩⟩,
     [⟨⟨size106, method237⟩, 2, 0.000244, 0.169, 1.23e-10⟩,
      ⟨⟨size106, method238⟩, 2, 9.68e-5, 0.257, 4.56e-6⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size134, method239⟩, 2, 7.62e-6, 0.99, 2.85e-10⟩]⟩,
    ⟨3, none, [⟨⟨size134, method239⟩, 3, 7.62e-6, 0.99, 2.07e-8⟩]⟩]
  walk := [⟨⟨size134, method239⟩, 2, 7.62e-6, 0.99, 2.29e-10⟩]
  negation := (4.107e-8, 6.546e-8)
  origin := (8.012e-7, 2.179e-8)
  valid := by decide +kernel

def round42 : Round where
  number := 42
  bob := [
    ⟨60, some ⟨⟨size135, method232⟩, 1.01e-10, 1.641e-7, 0.9, 1.17e-7, 2442, 0.9,
      ⟨⟨size107, method240⟩, 2, 0.000387, 0.306, 1.18e-13⟩⟩,
     [⟨⟨size107, method241⟩, 2, 0.000307, 0.186, 3.05e-12⟩,
      ⟨⟨size134, method239⟩, 2, 7.62e-6, 0.99, 4.59e-8⟩]⟩,
    ⟨61, some ⟨⟨size135, method235⟩, 1.01e-10, 8.224e-8, 0.9, 7.91e-6, 2443, 0.901,
      ⟨⟨size107, method240⟩, 2, 0.000274, 0.234, 1.12e-11⟩⟩,
     [⟨⟨size107, method241⟩, 2, 0.000244, 0.322, 1.27e-10⟩,
      ⟨⟨size134, method239⟩, 2, 7.62e-6, 0.99, 3.3e-6⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size135, method239⟩, 2, 7.62e-6, 0.99, 9.43e-8⟩]⟩,
    ⟨3, none, [⟨⟨size135, method239⟩, 3, 7.62e-6, 0.99, 6.83e-6⟩]⟩]
  walk := [⟨⟨size135, method239⟩, 2, 7.62e-6, 0.99, 7.52e-8⟩]
  negation := (3.818e-9, 1.717e-5)
  origin := (8.012e-7, 7.189e-6)
  valid := by decide +kernel

def round43 : Round where
  number := 43
  bob := [
    ⟨60, some ⟨⟨size136, method242⟩, 1.01e-10, 1.66e-7, 0.9, 1.45e-8, 2414, 0.895,
      ⟨⟨size108, method243⟩, 2, 0.000387, 0.306, 1.04e-13⟩⟩,
     [⟨⟨size108, method244⟩, 2, 0.000193, 0.421, 7.77e-10⟩,
      ⟨⟨size135, method239⟩, 2, 7.62e-6, 0.99, 1.53e-5⟩]⟩,
    ⟨61, some ⟨⟨size136, method242⟩, 1.01e-10, 1.66e-7, 0.9, 1.05e-6, 2414, 0.895,
      ⟨⟨size108, method245⟩, 2, 0.000387, 0.294, 1.57e-12⟩⟩,
     [⟨⟨size108, method246⟩, 2, 0.000244, 0.312, 1.11e-10⟩,
      ⟨⟨size108, method247⟩, 2, 9.68e-5, 0.234, 3.25e-6⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size136, method248⟩, 2, 7.62e-6, 0.99, 1.18e-8⟩]⟩,
    ⟨3, none, [⟨⟨size136, method248⟩, 3, 7.62e-6, 0.99, 8.53e-7⟩]⟩]
  walk := [⟨⟨size136, method248⟩, 2, 7.62e-6, 0.99, 9.33e-9⟩]
  negation := (4.107e-8, 2.301e-6)
  origin := (8.012e-7, 8.978e-7)
  valid := by decide +kernel

def round44 : Round where
  number := 44
  bob := [
    ⟨60, some ⟨⟨size137, method249⟩, 1.01e-10, 3.369e-7, 0.8, 9.57e-10, 2386, 0.89,
      ⟨⟨size109, method250⟩, 2, 0.000548, 0.355, 1.66e-14⟩⟩,
     [⟨⟨size109, method251⟩, 2, 0.000244, 0.26, 1.75e-11⟩,
      ⟨⟨size136, method248⟩, 2, 7.62e-6, 0.99, 1.92e-6⟩]⟩,
    ⟨61, some ⟨⟨size137, method249⟩, 1.01e-10, 3.366e-7, 0.8, 6.93e-8, 2387, 0.89,
      ⟨⟨size109, method252⟩, 2, 0.000548, 0.403, 4.12e-13⟩⟩,
     [⟨⟨size109, method253⟩, 2, 0.000244, 0.304, 9.66e-11⟩,
      ⟨⟨size109, method254⟩, 2, 9.68e-5, 0.222, 2.26e-6⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size137, method255⟩, 3, 7.62e-6, 0.99, 1.02e-11⟩]⟩]
  walk := [⟨⟨size137, method256⟩, 2, 7.62e-6, 0.99, 4.16e-12⟩]
  negation := (4.107e-8, 1.578e-7)
  origin := (8.012e-7, 4.497e-11)
  valid := by decide +kernel

def round45 : Round where
  number := 45
  bob := [
    ⟨60, some ⟨⟨size138, method257⟩, 1.01e-10, 2.747e-5, 0.4, 1.39e-9, 2359, 0.885,
      ⟨⟨size137, method255⟩, 2, 0.00492, 0.99, 1.02e-11⟩⟩,
     [⟨⟨size137, method255⟩, 2, 7.62e-6, 0.99, 2.31e-11⟩]⟩,
    ⟨61, some ⟨⟨size138, method257⟩, 1.01e-10, 2.747e-5, 0.4, 1.01e-7, 2359, 0.885,
      ⟨⟨size137, method255⟩, 2, 0.00492, 0.99, 7.37e-10⟩⟩,
     [⟨⟨size137, method255⟩, 2, 7.62e-6, 0.99, 1.67e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size138, method258⟩, 3, 7.62e-6, 0.99, 6.44e-13⟩]⟩]
  walk := [⟨⟨size138, method259⟩, 2, 7.62e-6, 0.99, 4.13e-12⟩]
  negation := (3.818e-9, 8.582e-7)
  origin := (8.012e-7, 6.707e-12)
  valid := by decide +kernel

def round46 : Round where
  number := 46
  bob := [
    ⟨60, some ⟨⟨size139, method260⟩, 1.01e-10, 2.203e-5, 0.4, 6.9e-11, 2332, 0.879,
      ⟨⟨size138, method258⟩, 2, 0.00438, 0.99, 6.44e-13⟩⟩,
     [⟨⟨size138, method258⟩, 2, 7.62e-6, 0.99, 1.47e-12⟩]⟩,
    ⟨61, some ⟨⟨size139, method260⟩, 1.01e-10, 2.203e-5, 0.4, 5e-9, 2332, 0.88,
      ⟨⟨size138, method258⟩, 2, 0.00438, 0.99, 4.66e-11⟩⟩,
     [⟨⟨size138, method258⟩, 2, 7.62e-6, 0.99, 1.06e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size139, method258⟩, 3, 7.62e-6, 0.99, 2.14e-10⟩]⟩]
  walk := [⟨⟨size139, method261⟩, 2, 7.62e-6, 0.99, 4.09e-12⟩]
  negation := (3.818e-9, 5.63e-8)
  origin := (8.012e-7, 8.601e-10)
  valid := by decide +kernel

def round47 : Round where
  number := 47
  bob := [
    ⟨60, some ⟨⟨size140, method262⟩, 1.01e-10, 0.0002828, 0.3, 1.6e-9, 2305, 0.874,
      ⟨⟨size139, method258⟩, 2, 0.0156, 0.99, 2.14e-10⟩⟩,
     [⟨⟨size139, method258⟩, 2, 7.62e-6, 0.99, 4.88e-10⟩]⟩,
    ⟨61, some ⟨⟨size140, method262⟩, 1.01e-10, 0.0002827, 0.3, 1.16e-7, 2305, 0.874,
      ⟨⟨size139, method258⟩, 2, 0.0156, 0.99, 1.55e-8⟩⟩,
     [⟨⟨size139, method258⟩, 2, 7.62e-6, 0.99, 3.53e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size140, method263⟩, 3, 7.62e-6, 0.99, 2.67e-11⟩]⟩]
  walk := [⟨⟨size140, method264⟩, 2, 7.62e-6, 0.99, 4.05e-12⟩]
  negation := (3.818e-9, 4.526e-6)
  origin := (8.012e-7, 1.109e-10)
  valid := by decide +kernel

def round48 : Round where
  number := 48
  bob := [
    ⟨60, some ⟨⟨size141, method265⟩, 1.01e-10, 0.0004519, 0.2, 5.69e-10, 2277, 0.869,
      ⟨⟨size140, method263⟩, 2, 0.0196, 0.99, 2.67e-11⟩⟩,
     [⟨⟨size140, method263⟩, 2, 7.62e-6, 0.99, 6.14e-11⟩]⟩,
    ⟨61, some ⟨⟨size141, method265⟩, 1.01e-10, 0.0004516, 0.2, 4.12e-8, 2278, 0.869,
      ⟨⟨size140, method263⟩, 2, 0.0196, 0.99, 1.93e-9⟩⟩,
     [⟨⟨size140, method263⟩, 2, 7.62e-6, 0.99, 4.44e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size141, method266⟩, 3, 7.62e-6, 0.99, 1.67e-12⟩]⟩]
  walk := [⟨⟨size141, method267⟩, 2, 7.62e-6, 0.99, 4.02e-12⟩]
  negation := (3.818e-9, 5.128e-7)
  origin := (8.012e-7, 1.071e-11)
  valid := by decide +kernel

def round49 : Round where
  number := 49
  bob := [
    ⟨62, some ⟨⟨size142, method268⟩, 1.01e-10, 3.627e-5, 0.4, 2.99e-10, 2250, 0.864,
      ⟨⟨size141, method266⟩, 2, 0.00552, 0.99, 1.67e-12⟩⟩,
     [⟨⟨size141, method266⟩, 2, 7.62e-6, 0.99, 3.86e-12⟩]⟩,
    ⟨63, some ⟨⟨size142, method268⟩, 1.01e-10, 3.627e-5, 0.4, 2.17e-8, 2250, 0.864,
      ⟨⟨size141, method266⟩, 2, 0.00552, 0.99, 1.21e-10⟩⟩,
     [⟨⟨size141, method266⟩, 2, 7.62e-6, 0.99, 2.79e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size142, method269⟩, 3, 7.62e-6, 0.99, 5.52e-10⟩]⟩]
  walk := [⟨⟨size142, method269⟩, 2, 7.62e-6, 0.99, 5.74e-12⟩]
  negation := (3.818e-9, 1.404e-7)
  origin := (8.012e-7, 2.214e-9)
  valid := by decide +kernel

def round50 : Round where
  number := 50
  bob := [
    ⟨62, some ⟨⟨size143, method270⟩, 1.01e-10, 0.0003692, 0.2, 9.06e-9, 2222, 0.858,
      ⟨⟨size142, method269⟩, 2, 0.0175, 0.99, 5.52e-10⟩⟩,
     [⟨⟨size142, method269⟩, 2, 7.62e-6, 0.99, 1.29e-9⟩]⟩,
    ⟨63, some ⟨⟨size143, method270⟩, 1.01e-10, 0.0003689, 0.2, 6.56e-7, 2223, 0.859,
      ⟨⟨size142, method269⟩, 2, 0.0175, 0.99, 4e-8⟩⟩,
     [⟨⟨size142, method269⟩, 2, 7.62e-6, 0.99, 9.3e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size143, method269⟩, 3, 7.62e-6, 0.99, 6.9e-11⟩]⟩]
  walk := [⟨⟨size143, method271⟩, 2, 7.62e-6, 0.99, 3.96e-12⟩]
  negation := (3.818e-9, 1.126e-5)
  origin := (8.012e-7, 2.8e-10)
  valid := by decide +kernel

def round51 : Round where
  number := 51
  bob := [
    ⟨62, some ⟨⟨size144, method272⟩, 1.01e-10, 0.0003737, 0.2, 9.55e-10, 2195, 0.853,
      ⟨⟨size143, method269⟩, 2, 0.0175, 0.99, 6.9e-11⟩⟩,
     [⟨⟨size143, method269⟩, 2, 7.62e-6, 0.99, 1.62e-10⟩]⟩,
    ⟨63, some ⟨⟨size144, method272⟩, 1.01e-10, 0.0003736, 0.2, 6.91e-8, 2195, 0.853,
      ⟨⟨size143, method269⟩, 2, 0.0175, 0.99, 4.99e-9⟩⟩,
     [⟨⟨size143, method269⟩, 2, 7.62e-6, 0.99, 1.17e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size144, method273⟩, 3, 7.62e-6, 0.99, 8.62e-12⟩]⟩]
  walk := [⟨⟨size144, method274⟩, 2, 7.62e-6, 0.99, 3.92e-12⟩]
  negation := (3.818e-9, 1.377e-6)
  origin := (8.012e-7, 3.841e-11)
  valid := by decide +kernel

def round52 : Round where
  number := 52
  bob := [
    ⟨64, some ⟨⟨size145, method275⟩, 1.01e-10, 3.766e-5, 0.4, 1.41e-9, 2167, 0.848,
      ⟨⟨size144, method273⟩, 2, 0.00552, 0.99, 8.62e-12⟩⟩,
     [⟨⟨size144, method273⟩, 2, 7.62e-6, 0.99, 2.04e-11⟩]⟩,
    ⟨65, some ⟨⟨size145, method275⟩, 1.01e-10, 3.766e-5, 0.4, 1.02e-7, 2167, 0.848,
      ⟨⟨size144, method273⟩, 2, 0.00552, 0.99, 6.24e-10⟩⟩,
     [⟨⟨size144, method273⟩, 2, 7.62e-6, 0.99, 1.48e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size145, method276⟩, 3, 7.62e-6, 0.99, 2.86e-9⟩]⟩]
  walk := [⟨⟨size145, method276⟩, 2, 7.62e-6, 0.99, 2.9e-11⟩]
  negation := (3.818e-9, 7.029e-7)
  origin := (8.012e-7, 1.147e-8)
  valid := by decide +kernel

def round53 : Round where
  number := 53
  bob := [
    ⟨64, some ⟨⟨size146, method277⟩, 1.01e-10, 3.031e-5, 0.5, 6.74e-11, 2139, 0.842,
      ⟨⟨size113, method278⟩, 2, 0.00492, 0.948, 4.98e-13⟩⟩,
     [⟨⟨size145, method276⟩, 2, 7.62e-6, 0.99, 6.79e-9⟩]⟩,
    ⟨65, some ⟨⟨size146, method277⟩, 1.01e-10, 3.03e-5, 0.5, 4.88e-9, 2139, 0.842,
      ⟨⟨size113, method279⟩, 2, 0.00492, 0.947, 3.53e-11⟩⟩,
     [⟨⟨size113, method280⟩, 2, 0.000244, 0.558, 2.08e-10⟩,
      ⟨⟨size145, method276⟩, 2, 7.62e-6, 0.99, 4.91e-7⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size146, method281⟩, 3, 7.62e-6, 0.99, 1.79e-10⟩]⟩]
  walk := [⟨⟨size146, method282⟩, 2, 7.62e-6, 0.99, 3.84e-12⟩]
  negation := (3.818e-9, 6.56e-8)
  origin := (8.012e-7, 7.199e-10)
  valid := by decide +kernel

def round54 : Round where
  number := 54
  bob := [
    ⟨64, some ⟨⟨size147, method283⟩, 1.01e-10, 0.0004877, 0.3, 2.29e-9, 2110, 0.837,
      ⟨⟨size146, method281⟩, 2, 0.0196, 0.99, 1.79e-10⟩⟩,
     [⟨⟨size146, method281⟩, 2, 7.62e-6, 0.99, 4.27e-10⟩]⟩,
    ⟨65, some ⟨⟨size147, method283⟩, 1.01e-10, 0.0004874, 0.3, 1.66e-7, 2111, 0.837,
      ⟨⟨size146, method281⟩, 2, 0.0196, 0.99, 1.3e-8⟩⟩,
     [⟨⟨size146, method281⟩, 2, 7.62e-6, 0.99, 3.09e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size147, method281⟩, 3, 7.62e-6, 0.99, 1.12e-11⟩]⟩]
  walk := [⟨⟨size147, method284⟩, 2, 7.62e-6, 0.99, 3.81e-12⟩]
  negation := (3.818e-9, 3.216e-6)
  origin := (8.012e-7, 4.862e-11)
  valid := by decide +kernel

def round55 : Round where
  number := 55
  bob := [
    ⟨64, some ⟨⟨size148, method285⟩, 1.01e-10, 0.000394, 0.2, 9.76e-11, 2082, 0.831,
      ⟨⟨size147, method281⟩, 2, 0.0175, 0.99, 1.12e-11⟩⟩,
     [⟨⟨size147, method281⟩, 2, 7.62e-6, 0.99, 2.69e-11⟩]⟩,
    ⟨65, some ⟨⟨size148, method285⟩, 1.01e-10, 0.0003939, 0.2, 7.07e-9, 2082, 0.831,
      ⟨⟨size147, method281⟩, 2, 0.0175, 0.99, 8.08e-10⟩⟩,
     [⟨⟨size147, method281⟩, 2, 7.62e-6, 0.99, 1.95e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size148, method286⟩, 3, 7.62e-6, 0.99, 1.4e-12⟩]⟩]
  walk := [⟨⟨size148, method287⟩, 2, 7.62e-6, 0.99, 3.78e-12⟩]
  negation := (3.818e-9, 2.142e-7)
  origin := (8.012e-7, 9.381e-12)
  valid := by decide +kernel

def round56 : Round where
  number := 56
  bob := [
    ⟨66, some ⟨⟨size149, method288⟩, 1.01e-10, 3.157e-5, 0.3, 1.88e-10, 2054, 0.825,
      ⟨⟨size148, method286⟩, 2, 0.00492, 0.99, 1.4e-12⟩⟩,
     [⟨⟨size148, method286⟩, 2, 7.62e-6, 0.99, 3.39e-12⟩]⟩,
    ⟨67, some ⟨⟨size149, method288⟩, 1.01e-10, 3.154e-5, 0.3, 1.37e-8, 2055, 0.826,
      ⟨⟨size148, method286⟩, 2, 0.00492, 0.99, 1.01e-10⟩⟩,
     [⟨⟨size148, method286⟩, 2, 7.62e-6, 0.99, 2.45e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size149, method289⟩, 3, 7.62e-6, 0.99, 4.63e-10⟩]⟩]
  walk := [⟨⟨size149, method289⟩, 2, 7.62e-6, 0.99, 4.51e-12⟩]
  negation := (3.818e-9, 1.174e-7)
  origin := (8.012e-7, 1.857e-9)
  valid := by decide +kernel

def round57 : Round where
  number := 57
  bob := [
    ⟨66, some ⟨⟨size150, method290⟩, 1.01e-10, 0.0005079, 0.3, 3.45e-9, 2026, 0.82,
      ⟨⟨size149, method289⟩, 2, 0.0196, 0.99, 4.63e-10⟩⟩,
     [⟨⟨size149, method289⟩, 2, 7.62e-6, 0.99, 1.13e-9⟩]⟩,
    ⟨67, some ⟨⟨size150, method290⟩, 1.01e-10, 0.0005078, 0.3, 2.5e-7, 2026, 0.82,
      ⟨⟨size149, method289⟩, 2, 0.0196, 0.99, 3.35e-8⟩⟩,
     [⟨⟨size149, method289⟩, 2, 7.62e-6, 0.99, 8.17e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size150, method291⟩, 3, 7.62e-6, 0.99, 2.89e-11⟩]⟩]
  walk := [⟨⟨size150, method292⟩, 2, 7.62e-6, 0.99, 3.7e-12⟩]
  negation := (3.818e-9, 7.91e-6)
  origin := (8.012e-7, 1.194e-10)
  valid := by decide +kernel

def round58 : Round where
  number := 58
  bob := [
    ⟨66, some ⟨⟨size151, method293⟩, 1.01e-10, 0.0004108, 0.3, 2.4e-10, 1997, 0.814,
      ⟨⟨size150, method291⟩, 2, 0.0175, 0.99, 2.89e-11⟩⟩,
     [⟨⟨size150, method291⟩, 2, 7.62e-6, 0.99, 7.1e-11⟩]⟩,
    ⟨67, some ⟨⟨size151, method293⟩, 1.01e-10, 0.0004107, 0.3, 1.74e-8, 1997, 0.814,
      ⟨⟨size150, method291⟩, 2, 0.0175, 0.99, 2.1e-9⟩⟩,
     [⟨⟨size150, method291⟩, 2, 7.62e-6, 0.99, 5.14e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size151, method291⟩, 3, 7.62e-6, 0.99, 3.62e-12⟩]⟩]
  walk := [⟨⟨size151, method294⟩, 2, 7.62e-6, 0.99, 3.67e-12⟩]
  negation := (3.818e-9, 5.544e-7)
  origin := (8.012e-7, 1.816e-11)
  valid := by decide +kernel

def round59 : Round where
  number := 59
  bob := [
    ⟨66, some ⟨⟨size152, method295⟩, 1.01e-10, 0.0005226, 0.2, 6.67e-11, 1969, 0.808,
      ⟨⟨size151, method291⟩, 2, 0.0196, 0.99, 3.62e-12⟩⟩,
     [⟨⟨size151, method291⟩, 2, 7.62e-6, 0.99, 8.95e-12⟩]⟩,
    ⟨67, some ⟨⟨size152, method295⟩, 1.01e-10, 0.0005225, 0.2, 4.83e-9, 1969, 0.808,
      ⟨⟨size151, method291⟩, 2, 0.0196, 0.99, 2.62e-10⟩⟩,
     [⟨⟨size151, method291⟩, 2, 7.62e-6, 0.99, 6.48e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size152, method296⟩, 3, 7.62e-6, 0.99, 4.52e-13⟩]⟩]
  walk := [⟨⟨size152, method297⟩, 2, 7.62e-6, 0.99, 3.63e-12⟩]
  negation := (3.818e-9, 6.801e-8)
  origin := (8.012e-7, 5.439e-12)
  valid := by decide +kernel

def rounds1 : List Round := [
  round30, round31, round32, round33, round34, round35, round36, round37, round38, round39,
  round40, round41, round42, round43, round44, round45, round46, round47, round48, round49,
  round50, round51, round52, round53, round54, round55, round56, round57, round58, round59]

end EKEX.Numbers
