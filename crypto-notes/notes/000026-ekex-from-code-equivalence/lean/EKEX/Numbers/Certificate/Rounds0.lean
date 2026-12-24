import EKEX.Numbers.Certificate.Inverters

/-! # The masks of rounds 0 to 29

Written by scripts/certificate.py. -/

noncomputable section
namespace EKEX.Numbers

def round0 : Round where
  number := 0
  bob := [
    ⟨14, some ⟨⟨size70, method0⟩, 6.65e-6, 5.077e-5, 0.2, 6.62e-7, 3184, 1.03,
      ⟨⟨size66, method1⟩, 2, 0.00781, 0.421, 3.6e-9⟩⟩,
     [⟨⟨size66, method2⟩, 2, 0.011, 0.252, 7.64e-10⟩,
      ⟨⟨size66, method3⟩, 2, 0.00348, 0.205, 2.53e-7⟩,
      ⟨⟨size66, method4⟩, 2, 0.00246, 0.204, 4.55e-6⟩,
      ⟨⟨size66, method5⟩, 2, 0.00195, 0.252, 7.53e-5⟩]⟩,
    ⟨15, some ⟨⟨size70, method6⟩, 1.12e-5, 6.386e-5, 0.3, 2.96e-6, 3184, 1.03,
      ⟨⟨size66, method2⟩, 2, 0.00876, 0.325, 2.2e-8⟩⟩,
     [⟨⟨size66, method7⟩, 2, 0.0312, 0.763, 1.31e-8⟩,
      ⟨⟨size66, method2⟩, 2, 0.00876, 0.363, 3.82e-8⟩,
      ⟨⟨size66, method1⟩, 2, 0.00552, 0.407, 5.2e-7⟩,
      ⟨⟨size66, method8⟩, 2, 0.00348, 0.253, 3.08e-6⟩,
      ⟨⟨size66, method9⟩, 2, 0.00246, 0.271, 2.36e-5⟩,
      ⟨⟨size66, method6⟩, 2, 0.00195, 0.148, 0.000188⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size70, method1⟩, 2, 0.00781, 0.421, 2.25e-10⟩,
      ⟨⟨size73, method2⟩, 2, 0.00195, 0.324, 9.95e-8⟩,
      ⟨⟨size73, method1⟩, 2, 0.00123, 0.375, 1.32e-6⟩,
      ⟨⟨size73, method10⟩, 2, 0.000775, 0.351, 8.25e-6⟩,
      ⟨⟨size73, method9⟩, 2, 0.000548, 0.214, 6.99e-5⟩]⟩,
    ⟨3, none, [⟨⟨size70, method2⟩, 3, 0.00876, 0.325, 1.38e-9⟩,
      ⟨⟨size70, method3⟩, 3, 0.00276, 0.285, 4.22e-7⟩,
      ⟨⟨size73, method2⟩, 3, 0.00138, 0.257, 9.03e-6⟩,
      ⟨⟨size73, method11⟩, 3, 0.000775, 0.392, 0.00017⟩]⟩]
  walk := [⟨⟨size70, method8⟩, 2, 0.0312, 0.338, 9.94e-10⟩,
      ⟨⟨size73, method2⟩, 2, 0.0124, 0.379, 8.19e-8⟩,
      ⟨⟨size73, method12⟩, 2, 0.00696, 0.381, 1.6e-6⟩,
      ⟨⟨size73, method10⟩, 2, 0.00438, 0.237, 1.18e-5⟩,
      ⟨⟨size73, method13⟩, 2, 0.0031, 0.255, 0.000115⟩,
      ⟨⟨size73, method14⟩, 2, 0.00246, 0.215, 0.000997⟩]
  negation := (0.0002691, 3.5e-5)
  origin := (7.28e-5, 4.169e-6)
  valid := by decide +kernel

def round1 : Round where
  number := 1
  bob := [
    ⟨16, some ⟨⟨size74, method15⟩, 1.46e-6, 2.019e-5, 0.3, 6.91e-7, 3177, 1.03,
      ⟨⟨size67, method8⟩, 2, 0.00492, 0.277, 1.26e-9⟩⟩,
     [⟨⟨size67, method8⟩, 2, 0.00492, 0.322, 2.1e-9⟩,
      ⟨⟨size67, method0⟩, 2, 0.00219, 0.244, 1.06e-6⟩,
      ⟨⟨size73, method2⟩, 2, 0.00138, 0.306, 1.48e-5⟩,
      ⟨⟨size73, method1⟩, 2, 0.00087, 0.359, 0.000196⟩]⟩,
    ⟨17, some ⟨⟨size74, method16⟩, 5.36e-6, 2.018e-5, 0.4, 1.87e-5, 3177, 1.03,
      ⟨⟨size67, method12⟩, 2, 0.00492, 0.327, 2.68e-8⟩⟩,
     [⟨⟨size67, method2⟩, 2, 0.00984, 0.476, 1.82e-9⟩,
      ⟨⟨size67, method17⟩, 2, 0.0039, 0.327, 1.12e-7⟩,
      ⟨⟨size67, method9⟩, 2, 0.00246, 0.271, 1.47e-6⟩,
      ⟨⟨size67, method6⟩, 2, 0.00195, 0.148, 1.17e-5⟩,
      ⟨⟨size67, method0⟩, 2, 0.00155, 0.136, 0.000137⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size74, method18⟩, 2, 0.00781, 0.785, 3.69e-9⟩,
      ⟨⟨size74, method19⟩, 2, 0.00123, 0.375, 1.54e-7⟩,
      ⟨⟨size74, method20⟩, 2, 0.000615, 0.286, 3.32e-6⟩,
      ⟨⟨size74, method21⟩, 2, 0.000435, 0.286, 5.53e-5⟩]⟩,
    ⟨3, none, [⟨⟨size74, method22⟩, 3, 0.0496, 0.955, 2.02e-7⟩,
      ⟨⟨size74, method18⟩, 3, 0.0062, 0.802, 2.6e-7⟩,
      ⟨⟨size74, method23⟩, 3, 0.00155, 0.41, 6.92e-7⟩,
      ⟨⟨size74, method19⟩, 3, 0.00087, 0.321, 1.3e-5⟩,
      ⟨⟨size74, method24⟩, 3, 0.000548, 0.29, 8.23e-5⟩]⟩]
  walk := [⟨⟨size74, method25⟩, 2, 0.022, 0.652, 4.92e-9⟩,
      ⟨⟨size74, method19⟩, 2, 0.00781, 0.421, 1.32e-7⟩,
      ⟨⟨size74, method24⟩, 2, 0.00438, 0.237, 1.33e-6⟩,
      ⟨⟨size74, method26⟩, 2, 0.0031, 0.255, 1.22e-5⟩,
      ⟨⟨size74, method27⟩, 2, 0.00246, 0.215, 9.99e-5⟩,
      ⟨⟨size74, method28⟩, 2, 0.00195, 0.188, 0.00151⟩]
  negation := (7.539e-5, 7.493e-5)
  origin := (4.589e-5, 4.536e-6)
  valid := by decide +kernel

def round2 : Round where
  number := 2
  bob := [
    ⟨16, some ⟨⟨size75, method20⟩, 5.57e-7, 2.024e-5, 0.3, 1.98e-7, 3169, 1.03,
      ⟨⟨size68, method15⟩, 2, 0.00492, 0.277, 1.44e-10⟩⟩,
     [⟨⟨size68, method20⟩, 2, 0.00348, 0.205, 1.73e-9⟩,
      ⟨⟨size74, method23⟩, 2, 0.00138, 0.306, 1.8e-6⟩,
      ⟨⟨size74, method29⟩, 2, 0.000976, 0.387, 1.6e-5⟩,
      ⟨⟨size74, method15⟩, 2, 0.000615, 0.359, 8.14e-5⟩]⟩,
    ⟨17, some ⟨⟨size75, method30⟩, 1.76e-6, 2.023e-5, 0.4, 1.75e-6, 3169, 1.03,
      ⟨⟨size68, method31⟩, 2, 0.00492, 0.327, 3.13e-9⟩⟩,
     [⟨⟨size68, method23⟩, 2, 0.00781, 0.161, 6.57e-10⟩,
      ⟨⟨size68, method26⟩, 2, 0.00219, 0.227, 3.82e-7⟩,
      ⟨⟨size68, method32⟩, 2, 0.00155, 0.136, 1.31e-5⟩,
      ⟨⟨size74, method23⟩, 2, 0.00123, 0.237, 0.000168⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size75, method23⟩, 2, 0.00219, 0.451, 5.46e-10⟩,
      ⟨⟨size75, method33⟩, 2, 0.000548, 0.214, 4.66e-7⟩,
      ⟨⟨size75, method32⟩, 2, 0.000387, 0.313, 1.33e-5⟩]⟩,
    ⟨3, none, [⟨⟨size75, method34⟩, 3, 0.0175, 0.908, 1.36e-8⟩,
      ⟨⟨size75, method23⟩, 3, 0.00138, 0.257, 6.9e-8⟩,
      ⟨⟨size75, method24⟩, 3, 0.000548, 0.29, 5.07e-6⟩,
      ⟨⟨size75, method26⟩, 3, 0.000387, 0.301, 4.88e-5⟩]⟩]
  walk := [⟨⟨size75, method23⟩, 2, 0.0139, 0.486, 4.87e-10⟩,
      ⟨⟨size75, method24⟩, 2, 0.00438, 0.237, 8.27e-8⟩,
      ⟨⟨size75, method35⟩, 2, 0.00276, 0.19, 2.1e-6⟩,
      ⟨⟨size75, method32⟩, 2, 0.00219, 0.176, 2.27e-5⟩,
      ⟨⟨size75, method36⟩, 2, 0.00174, 0.268, 0.000572⟩]
  negation := (3.18e-5, 1.029e-5)
  origin := (3.652e-5, 1.402e-6)
  valid := by decide +kernel

def round3 : Round where
  number := 3
  bob := [
    ⟨18, some ⟨⟨size76, method37⟩, 5.25e-7, 6.388e-6, 0.2, 3.95e-7, 3160, 1.02,
      ⟨⟨size69, method35⟩, 2, 0.00276, 0.19, 8.37e-10⟩⟩,
     [⟨⟨size69, method33⟩, 2, 0.00348, 0.323, 2.33e-10⟩,
      ⟨⟨size75, method23⟩, 2, 0.00138, 0.291, 1.2e-7⟩,
      ⟨⟨size75, method15⟩, 2, 0.000615, 0.347, 5.27e-6⟩,
      ⟨⟨size75, method20⟩, 2, 0.000435, 0.245, 3.43e-5⟩]⟩,
    ⟨19, some ⟨⟨size76, method37⟩, 7.03e-7, 6.385e-6, 0.3, 1.9e-5, 3161, 1.03,
      ⟨⟨size69, method20⟩, 2, 0.00276, 0.285, 5.76e-9⟩⟩,
     [⟨⟨size69, method16⟩, 2, 0.00438, 0.341, 1.02e-9⟩,
      ⟨⟨size69, method27⟩, 2, 0.00174, 0.183, 4.1e-7⟩,
      ⟨⟨size75, method23⟩, 2, 0.00123, 0.237, 1.05e-5⟩,
      ⟨⟨size75, method16⟩, 2, 0.00069, 0.379, 0.000175⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size76, method38⟩, 2, 0.0139, 0.964, 5.63e-8⟩,
      ⟨⟨size76, method37⟩, 2, 0.000345, 0.41, 1.93e-7⟩,
      ⟨⟨size76, method39⟩, 2, 0.000122, 0.29, 2.15e-5⟩]⟩,
    ⟨3, none, [⟨⟨size76, method40⟩, 3, 0.0196, 0.973, 3.97e-6⟩,
      ⟨⟨size76, method41⟩, 3, 0.00195, 0.861, 4.66e-6⟩,
      ⟨⟨size76, method42⟩, 3, 0.000488, 0.694, 7e-6⟩,
      ⟨⟨size76, method37⟩, 3, 0.000244, 0.363, 1.57e-5⟩]⟩]
  walk := [⟨⟨size76, method41⟩, 2, 0.0312, 0.931, 5.73e-8⟩,
      ⟨⟨size76, method37⟩, 2, 0.00219, 0.45, 1.69e-7⟩,
      ⟨⟨size76, method43⟩, 2, 0.00109, 0.32, 4.33e-6⟩,
      ⟨⟨size76, method44⟩, 2, 0.00069, 0.321, 3.04e-5⟩,
      ⟨⟨size76, method45⟩, 2, 0.000488, 0.322, 0.000357⟩]
  negation := (1.901e-5, 5.714e-5)
  origin := (3.724e-6, 4.634e-6)
  valid := by decide +kernel

def round4 : Round where
  number := 4
  bob := [
    ⟨18, some ⟨⟨size77, method37⟩, 1.88e-7, 4.033e-6, 0.2, 4.94e-8, 3151, 1.02,
      ⟨⟨size71, method37⟩, 2, 0.00219, 0.451, 6.73e-11⟩⟩,
     [⟨⟨size71, method37⟩, 2, 0.00174, 0.131, 4.54e-10⟩,
      ⟨⟨size71, method46⟩, 2, 0.000435, 0.316, 6.62e-7⟩,
      ⟨⟨size76, method37⟩, 2, 0.000244, 0.385, 2.9e-5⟩]⟩,
    ⟨19, some ⟨⟨size77, method37⟩, 4.65e-7, 5.087e-6, 0.4, 1.78e-6, 3152, 1.02,
      ⟨⟨size71, method47⟩, 2, 0.00246, 0.654, 3.04e-9⟩⟩,
     [⟨⟨size71, method47⟩, 2, 0.00219, 0.609, 6.39e-9⟩,
      ⟨⟨size71, method39⟩, 2, 0.000548, 0.319, 1.06e-6⟩,
      ⟨⟨size71, method45⟩, 2, 0.000345, 0.286, 2.28e-5⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size77, method38⟩, 2, 0.00984, 0.949, 7.15e-9⟩,
      ⟨⟨size77, method37⟩, 2, 0.000307, 0.256, 3.86e-8⟩,
      ⟨⟨size77, method48⟩, 2, 9.68e-5, 0.202, 1.1e-5⟩]⟩,
    ⟨3, none, [⟨⟨size77, method40⟩, 3, 0.0196, 0.973, 4.96e-7⟩,
      ⟨⟨size77, method49⟩, 3, 0.00123, 0.839, 6.3e-7⟩,
      ⟨⟨size77, method37⟩, 3, 0.000244, 0.363, 1.96e-6⟩,
      ⟨⟨size77, method50⟩, 3, 0.000153, 0.402, 2.54e-5⟩]⟩]
  walk := [⟨⟨size77, method41⟩, 2, 0.0278, 0.922, 7.21e-9⟩,
      ⟨⟨size77, method37⟩, 2, 0.00219, 0.45, 2.1e-8⟩,
      ⟨⟨size77, method51⟩, 2, 0.000976, 0.301, 7.94e-7⟩,
      ⟨⟨size77, method48⟩, 2, 0.000615, 0.286, 7.35e-6⟩,
      ⟨⟨size77, method46⟩, 2, 0.000435, 0.286, 0.000117⟩]
  negation := (7.287e-6, 9.788e-6)
  origin := (3.061e-6, 6.384e-7)
  valid := by decide +kernel

def round5 : Round where
  number := 5
  bob := [
    ⟨18, some ⟨⟨size78, method52⟩, 3.47e-7, 3.207e-6, 0.3, 1.04e-7, 3142, 1.02,
      ⟨⟨size72, method37⟩, 2, 0.00195, 0.324, 5.85e-12⟩⟩,
     [⟨⟨size72, method44⟩, 2, 0.00069, 0.348, 1.38e-9⟩,
      ⟨⟨size77, method37⟩, 2, 0.000244, 0.385, 3.62e-6⟩,
      ⟨⟨size77, method50⟩, 2, 0.000153, 0.422, 4.73e-5⟩]⟩,
    ⟨19, some ⟨⟨size78, method37⟩, 2.06e-6, 2.026e-6, 0.2, 2.22e-7, 3142, 1.02,
      ⟨⟨size72, method37⟩, 2, 0.00155, 0.411, 3.32e-10⟩⟩,
     [⟨⟨size72, method37⟩, 2, 0.00155, 0.43, 6.22e-10⟩,
      ⟨⟨size72, method53⟩, 2, 0.000387, 0.329, 6.04e-7⟩,
      ⟨⟨size72, method54⟩, 2, 0.000274, 0.279, 1.39e-5⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size78, method51⟩, 3, 0.000775, 0.392, 5.54e-10⟩,
      ⟨⟨size78, method55⟩, 3, 0.000244, 0.252, 2.11e-6⟩]⟩]
  walk := [⟨⟨size78, method56⟩, 2, 0.00348, 0.293, 1.45e-10⟩,
      ⟨⟨size78, method57⟩, 2, 0.00174, 0.268, 2.21e-7⟩,
      ⟨⟨size78, method58⟩, 2, 0.00138, 0.189, 7.5e-6⟩,
      ⟨⟨size78, method59⟩, 2, 0.00123, 0.0612, 0.000106⟩]
  negation := (1.595e-5, 2.56e-6)
  origin := (1.853e-5, 1.691e-7)
  valid := by decide +kernel

def round6 : Round where
  number := 6
  bob := [
    ⟨19, some ⟨⟨size80, method60⟩, 4.35e-7, 1.28e-6, 0.4, 1.23e-7, 3133, 1.02,
      ⟨⟨size78, method50⟩, 2, 0.00123, 0.375, 4.53e-12⟩⟩,
     [⟨⟨size78, method53⟩, 2, 0.000488, 0.206, 8.42e-10⟩,
      ⟨⟨size78, method61⟩, 2, 0.000244, 0.174, 3.12e-6⟩]⟩,
    ⟨20, some ⟨⟨size80, method62⟩, 1.77e-6, 1.611e-6, 0.3, 3.84e-7, 3134, 1.02,
      ⟨⟨size78, method37⟩, 2, 0.00138, 0.257, 3.34e-11⟩⟩,
     [⟨⟨size78, method63⟩, 2, 0.00069, 0.402, 1.59e-9⟩,
      ⟨⟨size78, method55⟩, 2, 0.000244, 0.286, 3.65e-6⟩]⟩,
    ⟨21, some ⟨⟨size80, method64⟩, 6.42e-6, 1.61e-6, 0.6, 1.19e-5, 3134, 1.02,
      ⟨⟨size78, method37⟩, 2, 0.00138, 0.365, 1.69e-9⟩⟩,
     [⟨⟨size78, method37⟩, 2, 0.00138, 0.388, 3.12e-9⟩,
      ⟨⟨size78, method56⟩, 2, 0.000387, 0.303, 1.49e-6⟩,
      ⟨⟨size78, method65⟩, 2, 0.000274, 0.232, 2.59e-5⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size80, method66⟩, 3, 0.000488, 0.251, 1.25e-10⟩,
      ⟨⟨size80, method67⟩, 3, 0.000193, 0.276, 1.57e-6⟩]⟩]
  walk := [⟨⟨size80, method68⟩, 2, 0.00219, 0.174, 2.35e-10⟩,
      ⟨⟨size80, method69⟩, 2, 0.00123, 0.058, 2.18e-6⟩,
      ⟨⟨size80, method70⟩, 2, 0.000976, 0.344, 0.00068⟩]
  negation := (4.122e-5, 3.066e-5)
  origin := (1.196e-5, 8.45e-7)
  valid := by decide +kernel

def round7 : Round where
  number := 7
  bob := [
    ⟨19, some ⟨⟨size81, method60⟩, 1.2e-8, 1.617e-6, 0.3, 5.16e-9, 3124, 1.02,
      ⟨⟨size80, method71⟩, 2, 0.00138, 0.401, 9.71e-14⟩⟩,
     [⟨⟨size80, method72⟩, 2, 0.000387, 0.149, 2e-10⟩,
      ⟨⟨size80, method73⟩, 2, 0.000193, 0.241, 5.39e-6⟩]⟩,
    ⟨20, some ⟨⟨size81, method62⟩, 4.95e-8, 1.617e-6, 0.3, 1.22e-8, 3124, 1.02,
      ⟨⟨size80, method62⟩, 2, 0.00138, 0.375, 8.25e-13⟩⟩,
     [⟨⟨size80, method74⟩, 2, 0.000435, 0.244, 4.29e-10⟩,
      ⟨⟨size80, method67⟩, 2, 0.000193, 0.307, 2.77e-6⟩]⟩,
    ⟨21, some ⟨⟨size81, method64⟩, 1.76e-7, 1.616e-6, 0.6, 3.75e-7, 3125, 1.02,
      ⟨⟨size80, method62⟩, 2, 0.00138, 0.45, 4.95e-11⟩⟩,
     [⟨⟨size80, method75⟩, 2, 0.000775, 0.389, 1.68e-9⟩,
      ⟨⟨size80, method68⟩, 2, 0.000244, 0.196, 2.23e-6⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size81, method62⟩, 3, 0.000244, 0.448, 1.13e-10⟩,
      ⟨⟨size81, method72⟩, 3, 4.84e-5, 0.177, 1.01e-6⟩]⟩]
  walk := [⟨⟨size81, method76⟩, 2, 0.000548, 0.212, 8.93e-10⟩,
      ⟨⟨size81, method67⟩, 2, 0.000244, 0.101, 9.23e-6⟩]
  negation := (2.078e-6, 9.874e-7)
  origin := (1.498e-6, 7.389e-9)
  valid := by decide +kernel

def round8 : Round where
  number := 8
  bob := [
    ⟨19, some ⟨⟨size82, method77⟩, 6.08e-9, 4.088e-6, 0.3, 1.62e-9, 3114, 1.02,
      ⟨⟨size81, method78⟩, 2, 0.00219, 0.88, 5.17e-13⟩⟩,
     [⟨⟨size81, method60⟩, 2, 0.000153, 0.397, 1.07e-10⟩,
      ⟨⟨size81, method79⟩, 2, 4.84e-5, 0.189, 7.11e-7⟩]⟩,
    ⟨20, some ⟨⟨size82, method80⟩, 1.98e-8, 1.031e-5, 0.3, 1.48e-8, 3115, 1.02,
      ⟨⟨size81, method81⟩, 2, 0.00348, 0.924, 3.37e-11⟩⟩,
     [⟨⟨size81, method62⟩, 2, 0.000244, 0.465, 2.13e-10⟩,
      ⟨⟨size81, method72⟩, 2, 4.84e-5, 0.224, 1.57e-6⟩]⟩,
    ⟨21, some ⟨⟨size82, method82⟩, 1.33e-7, 1.634e-5, 0.4, 5.81e-7, 3115, 1.02,
      ⟨⟨size81, method81⟩, 2, 0.00438, 0.945, 2.38e-9⟩⟩,
     [⟨⟨size81, method83⟩, 2, 0.000488, 0.727, 7.27e-9⟩,
      ⟨⟨size81, method66⟩, 2, 7.68e-5, 0.331, 2.19e-6⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size82, method84⟩, 3, 0.000244, 0.447, 6.85e-12⟩,
      ⟨⟨size82, method85⟩, 3, 3.84e-5, 0.145, 7e-7⟩]⟩]
  walk := [⟨⟨size82, method86⟩, 2, 0.000548, 0.212, 4.91e-11⟩,
      ⟨⟨size82, method87⟩, 2, 0.000244, 0.1, 4.06e-7⟩,
      ⟨⟨size82, method88⟩, 2, 0.000193, 0.197, 2.02e-5⟩]
  negation := (7.79e-7, 3.432e-6)
  origin := (1.237e-6, 5.911e-9)
  valid := by decide +kernel

def round9 : Round where
  number := 9
  bob := [
    ⟨21, some ⟨⟨size83, method84⟩, 1.58e-9, 5.137e-7, 0.4, 6.26e-10, 3105, 1.01,
      ⟨⟨size82, method89⟩, 2, 0.000775, 0.747, 4.33e-14⟩⟩,
     [⟨⟨size82, method90⟩, 2, 6.1e-5, 0.26, 2.69e-9⟩]⟩,
    ⟨22, some ⟨⟨size83, method89⟩, 6.31e-9, 1.016e-6, 0.6, 2.29e-8, 3105, 1.01,
      ⟨⟨size82, method91⟩, 2, 0.00109, 0.816, 2.51e-12⟩⟩,
     [⟨⟨size82, method92⟩, 2, 0.000153, 0.411, 1.7e-10⟩,
      ⟨⟨size82, method85⟩, 2, 3.84e-5, 0.175, 1.15e-6⟩]⟩,
    ⟨23, some ⟨⟨size83, method89⟩, 7.65e-8, 6.471e-7, 0.8, 1.24e-6, 3105, 1.01,
      ⟨⟨size82, method91⟩, 2, 0.00087, 0.782, 1.89e-10⟩⟩,
     [⟨⟨size82, method84⟩, 2, 0.000244, 0.515, 8.48e-10⟩,
      ⟨⟨size82, method93⟩, 2, 4.84e-5, 0.28, 3.38e-6⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size83, method84⟩, 3, 3.84e-5, 0.405, 6.18e-10⟩]⟩]
  walk := [⟨⟨size83, method82⟩, 2, 0.000193, 0.407, 1.18e-10⟩,
      ⟨⟨size83, method94⟩, 2, 4.84e-5, 0.126, 1.99e-6⟩]
  negation := (4.314e-7, 3.421e-6)
  origin := (8.386e-7, 2.975e-9)
  valid := by decide +kernel

def round10 : Round where
  number := 10
  bob := [
    ⟨21, some ⟨⟨size84, method95⟩, 7.48e-10, 1.306e-5, 0.3, 5.03e-10, 3094, 1.01,
      ⟨⟨size83, method96⟩, 2, 0.0039, 0.97, 2.2e-12⟩⟩,
     [⟨⟨size83, method97⟩, 2, 2.42e-5, 0.34, 5.94e-10⟩]⟩,
    ⟨22, some ⟨⟨size84, method95⟩, 4.55e-9, 2.078e-5, 0.4, 2.72e-8, 3094, 1.01,
      ⟨⟨size83, method96⟩, 2, 0.00492, 0.982, 1.57e-10⟩⟩,
     [⟨⟨size83, method84⟩, 2, 3.84e-5, 0.415, 1.2e-9⟩]⟩,
    ⟨23, some ⟨⟨size84, method98⟩, 7.22e-9, 2.077e-5, 0.3, 1.91e-6, 3095, 1.01,
      ⟨⟨size83, method96⟩, 2, 0.00492, 0.984, 1.13e-8⟩⟩,
     [⟨⟨size83, method99⟩, 2, 0.00155, 0.964, 2.31e-8⟩,
      ⟨⟨size83, method84⟩, 2, 3.05e-5, 0.183, 1.95e-7⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size84, method100⟩, 3, 2.42e-5, 0.356, 2.46e-10⟩]⟩]
  walk := [⟨⟨size84, method101⟩, 2, 0.000122, 0.287, 1.99e-11⟩,
      ⟨⟨size84, method102⟩, 2, 3.84e-5, 0.249, 1.6e-6⟩]
  negation := (7.804e-8, 1.323e-5)
  origin := (8.215e-7, 1.2e-9)
  valid := by decide +kernel

def round11 : Round where
  number := 11
  bob := [
    ⟨23, some ⟨⟨size85, method103⟩, 2.36e-10, 6.525e-7, 0.7, 7.36e-10, 3083, 1.01,
      ⟨⟨size84, method104⟩, 2, 0.00087, 0.933, 7.43e-14⟩⟩,
     [⟨⟨size84, method105⟩, 2, 1.52e-5, 0.279, 1.85e-10⟩]⟩,
    ⟨24, some ⟨⟨size85, method106⟩, 2.25e-9, 6.521e-7, 0.8, 4.39e-8, 3084, 1.01,
      ⟨⟨size84, method107⟩, 2, 0.00087, 0.93, 5.25e-12⟩⟩,
     [⟨⟨size84, method100⟩, 2, 2.42e-5, 0.368, 4.71e-10⟩]⟩,
    ⟨25, some ⟨⟨size85, method106⟩, 2.18e-9, 6.52e-7, 0.8, 3.17e-6, 3084, 1.01,
      ⟨⟨size84, method107⟩, 2, 0.00087, 0.935, 3.77e-10⟩⟩,
     [⟨⟨size84, method108⟩, 2, 3.84e-5, 0.482, 2.29e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size85, method106⟩, 3, 1.52e-5, 0.741, 6.58e-10⟩]⟩]
  walk := [⟨⟨size85, method109⟩, 2, 2.42e-5, 0.326, 7.24e-10⟩]
  negation := (3.344e-8, 8.196e-6)
  origin := (8.086e-7, 3.357e-9)
  valid := by decide +kernel

def round12 : Round where
  number := 12
  bob := [
    ⟨23, some ⟨⟨size86, method110⟩, 1.6e-10, 2.095e-5, 0.4, 9.1e-10, 3071, 1.01,
      ⟨⟨size85, method111⟩, 2, 0.00492, 0.99, 5.5e-12⟩⟩,
     [⟨⟨size85, method108⟩, 2, 7.62e-6, 0.267, 6.49e-11⟩]⟩,
    ⟨24, some ⟨⟨size86, method112⟩, 2.42e-10, 2.094e-5, 0.3, 6.42e-8, 3072, 1.01,
      ⟨⟨size85, method111⟩, 2, 0.00492, 0.99, 3.96e-10⟩⟩,
     [⟨⟨size85, method106⟩, 2, 1.52e-5, 0.744, 1.3e-9⟩]⟩,
    ⟨25, some ⟨⟨size86, method112⟩, 2.34e-10, 2.094e-5, 0.3, 4.63e-6, 3072, 1.01,
      ⟨⟨size85, method111⟩, 2, 0.00492, 0.99, 2.86e-8⟩⟩,
     [⟨⟨size85, method113⟩, 2, 0.00155, 0.988, 5.68e-8⟩,
      ⟨⟨size85, method103⟩, 2, 9.61e-6, 0.634, 1.16e-7⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size86, method114⟩, 3, 7.62e-6, 0.497, 3.47e-11⟩]⟩]
  walk := [⟨⟨size86, method115⟩, 2, 1.52e-5, 0.261, 2.15e-10⟩]
  negation := (6.687e-9, 3.305e-5)
  origin := (8.031e-7, 3.539e-10)
  valid := by decide +kernel

def round13 : Round where
  number := 13
  bob := [
    ⟨25, some ⟨⟨size87, method116⟩, 1.01e-10, 1.315e-6, 0.7, 8.94e-10, 3060, 1.01,
      ⟨⟨size86, method117⟩, 2, 0.00123, 0.984, 1.75e-13⟩⟩,
     [⟨⟨size86, method118⟩, 2, 7.62e-6, 0.267, 1.99e-12⟩]⟩,
    ⟨26, some ⟨⟨size87, method116⟩, 1.01e-10, 1.314e-6, 0.7, 6.42e-8, 3060, 1.01,
      ⟨⟨size86, method119⟩, 2, 0.00123, 0.984, 1.26e-11⟩⟩,
     [⟨⟨size86, method114⟩, 2, 7.62e-6, 0.504, 6.77e-11⟩]⟩,
    ⟨27, some ⟨⟨size87, method116⟩, 1.01e-10, 1.314e-6, 0.7, 4.64e-6, 3060, 1.01,
      ⟨⟨size86, method119⟩, 2, 0.00123, 0.985, 9.03e-10⟩⟩,
     [⟨⟨size86, method116⟩, 2, 1.52e-5, 0.766, 2.84e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size87, method120⟩, 3, 7.62e-6, 0.887, 6.24e-10⟩]⟩]
  walk := [⟨⟨size87, method118⟩, 2, 7.62e-6, 0.248, 4.16e-11⟩]
  negation := (4.51e-9, 1.24e-5)
  origin := (8.012e-7, 2.538e-9)
  valid := by decide +kernel

def round14 : Round where
  number := 14
  bob := [
    ⟨25, some ⟨⟨size89, method121⟩, 1.01e-10, 2.66e-5, 0.4, 7.99e-10, 3047, 1,
      ⟨⟨size87, method122⟩, 2, 0.00552, 0.99, 7.1e-12⟩⟩,
     [⟨⟨size87, method120⟩, 2, 7.62e-6, 0.844, 1.82e-11⟩]⟩,
    ⟨26, some ⟨⟨size89, method121⟩, 1.01e-10, 2.66e-5, 0.4, 5.77e-8, 3047, 1,
      ⟨⟨size87, method122⟩, 2, 0.00552, 0.99, 5.12e-10⟩⟩,
     [⟨⟨size87, method120⟩, 2, 7.62e-6, 0.887, 1.25e-9⟩]⟩,
    ⟨27, some ⟨⟨size89, method121⟩, 1.01e-10, 2.659e-5, 0.4, 4.17e-6, 3047, 1,
      ⟨⟨size87, method122⟩, 2, 0.00552, 0.99, 3.68e-8⟩⟩,
     [⟨⟨size87, method123⟩, 2, 3.05e-5, 0.95, 7.81e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size89, method124⟩, 3, 7.62e-6, 0.887, 9.78e-12⟩]⟩]
  walk := [⟨⟨size89, method121⟩, 2, 7.62e-6, 0.73, 6.66e-12⟩]
  negation := (7.307e-9, 3.559e-5)
  origin := (8.012e-7, 4.579e-11)
  valid := by decide +kernel

def round15 : Round where
  number := 15
  bob := [
    ⟨27, some ⟨⟨size91, method125⟩, 1.01e-10, 1.327e-6, 0.7, 5.73e-10, 3034, 1,
      ⟨⟨size89, method126⟩, 2, 0.00123, 0.99, 1.12e-13⟩⟩,
     [⟨⟨size89, method124⟩, 2, 7.62e-6, 0.844, 2.85e-13⟩]⟩,
    ⟨28, some ⟨⟨size91, method125⟩, 1.01e-10, 1.327e-6, 0.7, 4.14e-8, 3034, 1,
      ⟨⟨size89, method126⟩, 2, 0.00123, 0.99, 8.04e-12⟩⟩,
     [⟨⟨size89, method124⟩, 2, 7.62e-6, 0.887, 1.96e-11⟩]⟩,
    ⟨29, some ⟨⟨size91, method125⟩, 1.01e-10, 1.326e-6, 0.7, 2.99e-6, 3035, 1,
      ⟨⟨size89, method126⟩, 2, 0.00123, 0.99, 5.8e-10⟩⟩,
     [⟨⟨size89, method124⟩, 2, 7.62e-6, 0.896, 1.4e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size91, method127⟩, 3, 7.62e-6, 0.965, 3.46e-10⟩]⟩]
  walk := [⟨⟨size91, method124⟩, 2, 7.62e-6, 0.844, 5.74e-12⟩]
  negation := (3.818e-9, 7.984e-6)
  origin := (8.012e-7, 1.39e-9)
  valid := by decide +kernel

def round16 : Round where
  number := 16
  bob := [
    ⟨27, some ⟨⟨size92, method128⟩, 1.01e-10, 2.686e-5, 0.4, 4.84e-10, 3020, 1,
      ⟨⟨size91, method126⟩, 2, 0.00552, 0.99, 4.58e-12⟩⟩,
     [⟨⟨size91, method127⟩, 2, 7.62e-6, 0.952, 9.7e-12⟩]⟩,
    ⟨28, some ⟨⟨size92, method128⟩, 1.01e-10, 2.686e-5, 0.4, 3.5e-8, 3020, 1,
      ⟨⟨size91, method126⟩, 2, 0.00552, 0.99, 3.31e-10⟩⟩,
     [⟨⟨size91, method127⟩, 2, 7.62e-6, 0.965, 6.91e-10⟩]⟩,
    ⟨29, some ⟨⟨size92, method128⟩, 1.01e-10, 2.684e-5, 0.4, 2.53e-6, 3021, 1,
      ⟨⟨size91, method126⟩, 2, 0.00552, 0.99, 2.39e-8⟩⟩,
     [⟨⟨size91, method129⟩, 2, 1.52e-5, 0.976, 4.87e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size92, method130⟩, 3, 7.62e-6, 0.965, 5.42e-12⟩]⟩]
  walk := [⟨⟨size92, method131⟩, 2, 7.62e-6, 0.966, 5e-12⟩]
  negation := (4.51e-9, 2.275e-5)
  origin := (8.012e-7, 2.669e-11)
  valid := by decide +kernel

def round17 : Round where
  number := 17
  bob := [
    ⟨29, some ⟨⟨size97, method132⟩, 1.01e-10, 1.687e-6, 0.7, 1.93e-10, 3006, 1,
      ⟨⟨size92, method133⟩, 2, 0.00138, 0.99, 7.19e-14⟩⟩,
     [⟨⟨size92, method130⟩, 2, 7.62e-6, 0.952, 1.53e-13⟩]⟩,
    ⟨30, some ⟨⟨size97, method132⟩, 1.01e-10, 1.686e-6, 0.7, 1.4e-8, 3007, 1,
      ⟨⟨size92, method133⟩, 2, 0.00138, 0.99, 5.19e-12⟩⟩,
     [⟨⟨size92, method130⟩, 2, 7.62e-6, 0.965, 1.09e-11⟩]⟩,
    ⟨31, some ⟨⟨size97, method132⟩, 1.01e-10, 1.686e-6, 0.7, 1.01e-6, 3007, 1,
      ⟨⟨size92, method133⟩, 2, 0.00138, 0.99, 3.75e-10⟩⟩,
     [⟨⟨size92, method130⟩, 2, 7.62e-6, 0.967, 7.8e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size97, method134⟩, 3, 7.62e-6, 0.988, 1.08e-10⟩]⟩]
  walk := [⟨⟨size97, method135⟩, 2, 7.62e-6, 0.987, 4.88e-12⟩]
  negation := (3.818e-9, 3.154e-6)
  origin := (8.012e-7, 4.369e-10)
  valid := by decide +kernel

def round18 : Round where
  number := 18
  bob := [
    ⟨29, some ⟨⟨size98, method136⟩, 1.01e-10, 3.423e-5, 0.3, 1.23e-10, 2992, 0.999,
      ⟨⟨size97, method133⟩, 2, 0.0062, 0.99, 1.48e-12⟩⟩,
     [⟨⟨size97, method134⟩, 2, 7.62e-6, 0.984, 2.99e-12⟩]⟩,
    ⟨30, some ⟨⟨size98, method136⟩, 1.01e-10, 3.423e-5, 0.3, 8.88e-9, 2992, 0.999,
      ⟨⟨size97, method133⟩, 2, 0.0062, 0.99, 1.07e-10⟩⟩,
     [⟨⟨size97, method134⟩, 2, 7.62e-6, 0.988, 2.15e-10⟩]⟩,
    ⟨31, some ⟨⟨size98, method136⟩, 1.01e-10, 3.422e-5, 0.3, 6.41e-7, 2992, 0.999,
      ⟨⟨size97, method133⟩, 2, 0.0062, 0.99, 7.7e-9⟩⟩,
     [⟨⟨size97, method134⟩, 2, 7.62e-6, 0.989, 1.55e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size98, method137⟩, 3, 7.62e-6, 0.988, 8.42e-13⟩]⟩]
  walk := [⟨⟨size98, method138⟩, 2, 7.62e-6, 0.99, 4.85e-12⟩]
  negation := (3.818e-9, 6.355e-6)
  origin := (8.012e-7, 8.219e-12)
  valid := by decide +kernel

def round19 : Round where
  number := 19
  bob := [
    ⟨32, some ⟨⟨size99, method139⟩, 1.01e-10, 1.705e-6, 0.7, 2.24e-9, 2977, 0.996,
      ⟨⟨size98, method140⟩, 2, 0.00138, 0.99, 8.38e-13⟩⟩,
     [⟨⟨size98, method137⟩, 2, 7.62e-6, 0.988, 1.69e-12⟩]⟩,
    ⟨33, some ⟨⟨size99, method139⟩, 1.01e-10, 1.704e-6, 0.7, 1.62e-7, 2977, 0.996,
      ⟨⟨size98, method140⟩, 2, 0.00138, 0.99, 6.05e-11⟩⟩,
     [⟨⟨size98, method137⟩, 2, 7.62e-6, 0.989, 1.22e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size99, method140⟩, 3, 7.62e-6, 0.99, 1.73e-11⟩]⟩]
  walk := [⟨⟨size99, method141⟩, 2, 7.62e-6, 0.99, 4.83e-12⟩]
  negation := (3.818e-9, 5.341e-7)
  origin := (8.012e-7, 7.404e-11)
  valid := by decide +kernel

def round20 : Round where
  number := 20
  bob := [
    ⟨33, some ⟨⟨size102, method142⟩, 1.01e-10, 2.727e-6, 0.6, 3.7e-10, 2961, 0.993,
      ⟨⟨size99, method140⟩, 2, 0.00174, 0.99, 2.39e-13⟩⟩,
     [⟨⟨size99, method140⟩, 2, 7.62e-6, 0.99, 4.82e-13⟩]⟩,
    ⟨34, some ⟨⟨size102, method142⟩, 1.01e-10, 2.726e-6, 0.6, 2.68e-8, 2961, 0.993,
      ⟨⟨size99, method140⟩, 2, 0.00174, 0.99, 1.73e-11⟩⟩,
     [⟨⟨size99, method140⟩, 2, 7.62e-6, 0.99, 3.48e-11⟩]⟩,
    ⟨35, some ⟨⟨size102, method142⟩, 1.01e-10, 2.725e-6, 0.6, 1.93e-6, 2962, 0.994,
      ⟨⟨size99, method140⟩, 2, 0.00174, 0.99, 1.25e-9⟩⟩,
     [⟨⟨size99, method140⟩, 2, 7.62e-6, 0.99, 2.51e-9⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size102, method143⟩, 3, 7.62e-6, 0.99, 1.78e-10⟩]⟩]
  walk := [⟨⟨size102, method144⟩, 2, 7.62e-6, 0.99, 4.81e-12⟩]
  negation := (3.818e-9, 6.836e-6)
  origin := (8.012e-7, 7.169e-10)
  valid := by decide +kernel

def round21 : Round where
  number := 21
  bob := [
    ⟨33, some ⟨⟨size110, method145⟩, 1.01e-10, 4.39e-5, 0.3, 1.32e-10, 2944, 0.99,
      ⟨⟨size102, method143⟩, 2, 0.00696, 0.99, 2.47e-12⟩⟩,
     [⟨⟨size102, method143⟩, 2, 7.62e-6, 0.99, 4.98e-12⟩]⟩,
    ⟨34, some ⟨⟨size110, method145⟩, 1.01e-10, 4.389e-5, 0.3, 9.47e-9, 2944, 0.99,
      ⟨⟨size102, method143⟩, 2, 0.00696, 0.99, 1.78e-10⟩⟩,
     [⟨⟨size102, method143⟩, 2, 7.62e-6, 0.99, 3.6e-10⟩]⟩,
    ⟨35, some ⟨⟨size110, method145⟩, 1.01e-10, 4.387e-5, 0.3, 6.85e-7, 2945, 0.991,
      ⟨⟨size102, method143⟩, 2, 0.00696, 0.99, 1.29e-8⟩⟩,
     [⟨⟨size102, method143⟩, 2, 7.62e-6, 0.99, 2.6e-8⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size110, method146⟩, 3, 7.62e-6, 0.99, 7.03e-13⟩]⟩]
  walk := [⟨⟨size110, method147⟩, 2, 7.62e-6, 0.99, 4.8e-12⟩]
  negation := (3.818e-9, 8.935e-6)
  origin := (8.012e-7, 7.613e-12)
  valid := by decide +kernel

def round22 : Round where
  number := 22
  bob := [
    ⟨36, some ⟨⟨size112, method148⟩, 1.01e-10, 2.759e-6, 0.6, 1.08e-9, 2928, 0.987,
      ⟨⟨size110, method146⟩, 2, 0.00174, 0.99, 7.03e-13⟩⟩,
     [⟨⟨size110, method146⟩, 2, 7.62e-6, 0.99, 1.43e-12⟩]⟩,
    ⟨37, some ⟨⟨size112, method148⟩, 1.01e-10, 2.758e-6, 0.6, 7.78e-8, 2928, 0.988,
      ⟨⟨size110, method146⟩, 2, 0.00174, 0.99, 5.06e-11⟩⟩,
     [⟨⟨size110, method146⟩, 2, 7.62e-6, 0.99, 1.03e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size112, method149⟩, 3, 7.62e-6, 0.99, 7.26e-12⟩]⟩]
  walk := [⟨⟨size112, method150⟩, 2, 7.62e-6, 0.99, 4.78e-12⟩]
  negation := (3.818e-9, 2.91e-7)
  origin := (8.012e-7, 3.383e-11)
  valid := by decide +kernel

def round23 : Round where
  number := 23
  bob := [
    ⟨38, some ⟨⟨size114, method151⟩, 1.01e-10, 4.399e-6, 0.5, 7.05e-9, 2910, 0.984,
      ⟨⟨size112, method149⟩, 2, 0.00219, 0.99, 7.26e-12⟩⟩,
     [⟨⟨size112, method149⟩, 2, 7.62e-6, 0.99, 1.48e-11⟩]⟩,
    ⟨39, some ⟨⟨size114, method151⟩, 1.01e-10, 4.399e-6, 0.5, 5.09e-7, 2910, 0.984,
      ⟨⟨size112, method149⟩, 2, 0.00219, 0.99, 5.25e-10⟩⟩,
     [⟨⟨size112, method149⟩, 2, 7.62e-6, 0.99, 1.07e-9⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size114, method149⟩, 2, 7.62e-6, 0.99, 2.72e-9⟩]⟩,
    ⟨3, none, [⟨⟨size114, method149⟩, 3, 7.62e-6, 0.99, 1.96e-7⟩]⟩]
  walk := [⟨⟨size114, method149⟩, 2, 7.62e-6, 0.99, 2.45e-9⟩]
  negation := (3.818e-9, 2.116e-6)
  origin := (8.012e-7, 2.067e-7)
  valid := by decide +kernel

def round24 : Round where
  number := 24
  bob := [
    ⟨40, some ⟨⟨size115, method152⟩, 1.01e-10, 1.747e-7, 0.8, 3.57e-8, 2891, 0.981,
      ⟨⟨size93, method153⟩, 2, 0.000435, 0.281, 3.16e-13⟩⟩,
     [⟨⟨size93, method154⟩, 2, 0.000307, 0.19, 1.8e-11⟩,
      ⟨⟨size114, method149⟩, 2, 7.62e-6, 0.99, 4e-7⟩]⟩,
    ⟨41, some ⟨⟨size115, method155⟩, 1.01e-10, 8.701e-8, 0.9, 2.38e-6, 2891, 0.981,
      ⟨⟨size93, method156⟩, 2, 0.000307, 0.262, 3.21e-11⟩⟩,
     [⟨⟨size93, method157⟩, 2, 0.000244, 0.206, 6.03e-10⟩,
      ⟨⟨size114, method149⟩, 2, 7.62e-6, 0.99, 2.89e-5⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size115, method158⟩, 2, 7.62e-6, 0.99, 2.79e-8⟩]⟩,
    ⟨3, none, [⟨⟨size115, method158⟩, 3, 7.62e-6, 0.99, 2.02e-6⟩]⟩]
  walk := [⟨⟨size115, method158⟩, 2, 7.62e-6, 0.99, 2.5e-8⟩]
  negation := (3.818e-9, 5.566e-6)
  origin := (8.012e-7, 2.129e-6)
  valid := by decide +kernel

def round25 : Round where
  number := 25
  bob := [
    ⟨42, some ⟨⟨size116, method159⟩, 1.01e-10, 1.76e-7, 0.8, 9.16e-8, 2870, 0.977,
      ⟨⟨size94, method160⟩, 2, 0.000435, 0.281, 2.7e-13⟩⟩,
     [⟨⟨size94, method161⟩, 2, 0.000244, 0.281, 2.66e-10⟩,
      ⟨⟨size115, method158⟩, 2, 7.62e-6, 0.99, 4.12e-6⟩]⟩,
    ⟨43, some ⟨⟨size116, method162⟩, 1.01e-10, 8.765e-8, 0.9, 6.11e-6, 2870, 0.977,
      ⟨⟨size94, method163⟩, 2, 0.000307, 0.262, 2.71e-11⟩⟩,
     [⟨⟨size94, method164⟩, 2, 0.000244, 0.196, 5.03e-10⟩,
      ⟨⟨size94, method165⟩, 2, 0.000122, 0.347, 1.66e-5⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size116, method166⟩, 2, 7.62e-6, 0.99, 7.15e-8⟩]⟩,
    ⟨3, none, [⟨⟨size116, method166⟩, 3, 7.62e-6, 0.99, 5.17e-6⟩]⟩]
  walk := [⟨⟨size116, method166⟩, 2, 7.62e-6, 0.99, 6.39e-8⟩]
  negation := (6.313e-8, 1.353e-5)
  origin := (8.012e-7, 5.449e-6)
  valid := by decide +kernel

def round26 : Round where
  number := 26
  bob := [
    ⟨44, some ⟨⟨size117, method162⟩, 1.01e-10, 8.831e-8, 0.9, 2.18e-7, 2849, 0.974,
      ⟨⟨size95, method167⟩, 2, 0.000307, 0.458, 1.47e-12⟩⟩,
     [⟨⟨size95, method168⟩, 2, 0.000122, 0.375, 1.62e-10⟩,
      ⟨⟨size95, method169⟩, 2, 3.84e-5, 0.187, 1.64e-6⟩]⟩,
    ⟨45, some ⟨⟨size117, method162⟩, 1.01e-10, 8.829e-8, 0.9, 1.58e-5, 2849, 0.974,
      ⟨⟨size95, method170⟩, 2, 0.000307, 0.602, 7.25e-11⟩⟩,
     [⟨⟨size95, method167⟩, 2, 0.000244, 0.496, 2.02e-10⟩,
      ⟨⟨size95, method171⟩, 2, 4.84e-5, 0.313, 4.78e-7⟩]⟩]
  alice := [
    ⟨2, none, [⟨⟨size117, method166⟩, 2, 7.62e-6, 0.99, 1.84e-7⟩]⟩,
    ⟨3, none, [⟨⟨size117, method166⟩, 3, 7.62e-6, 0.99, 1.33e-5⟩]⟩]
  walk := [⟨⟨size117, method166⟩, 2, 7.62e-6, 0.99, 1.64e-7⟩]
  negation := (4.129e-8, 3.483e-5)
  origin := (8.012e-7, 1.402e-5)
  valid := by decide +kernel

def round27 : Round where
  number := 27
  bob := [
    ⟨44, some ⟨⟨size118, method172⟩, 1.01e-10, 4.529e-6, 0.6, 4.47e-10, 2827, 0.97,
      ⟨⟨size96, method162⟩, 2, 0.00219, 0.88, 5.34e-13⟩⟩,
     [⟨⟨size96, method168⟩, 2, 0.000122, 0.37, 1.65e-10⟩,
      ⟨⟨size96, method169⟩, 2, 3.84e-5, 0.176, 1.75e-6⟩]⟩,
    ⟨45, some ⟨⟨size118, method172⟩, 1.01e-10, 4.528e-6, 0.6, 3.23e-8, 2827, 0.97,
      ⟨⟨size96, method162⟩, 2, 0.00219, 0.913, 3.72e-11⟩⟩,
     [⟨⟨size96, method167⟩, 2, 0.000244, 0.493, 2.04e-10⟩,
      ⟨⟨size96, method171⟩, 2, 4.84e-5, 0.307, 4.9e-7⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size118, method173⟩, 3, 7.62e-6, 0.99, 2.49e-12⟩]⟩]
  walk := [⟨⟨size118, method174⟩, 2, 7.62e-6, 0.99, 4.67e-12⟩]
  negation := (4.129e-8, 1.451e-7)
  origin := (8.012e-7, 1.464e-11)
  valid := by decide +kernel

def round28 : Round where
  number := 28
  bob := [
    ⟨46, some ⟨⟨size119, method175⟩, 1.01e-10, 7.252e-6, 0.4, 8.52e-10, 2805, 0.966,
      ⟨⟨size118, method173⟩, 2, 0.00276, 0.99, 2.49e-12⟩⟩,
     [⟨⟨size118, method173⟩, 2, 7.62e-6, 0.99, 5.14e-12⟩]⟩,
    ⟨47, some ⟨⟨size119, method175⟩, 1.01e-10, 7.251e-6, 0.4, 6.16e-8, 2805, 0.966,
      ⟨⟨size118, method173⟩, 2, 0.00276, 0.99, 1.8e-10⟩⟩,
     [⟨⟨size118, method173⟩, 2, 7.62e-6, 0.99, 3.72e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size119, method176⟩, 3, 7.62e-6, 0.99, 3.22e-12⟩]⟩]
  walk := [⟨⟨size119, method177⟩, 2, 7.62e-6, 0.99, 4.64e-12⟩]
  negation := (3.818e-9, 4.111e-7)
  origin := (8.012e-7, 1.753e-11)
  valid := by decide +kernel

def round29 : Round where
  number := 29
  bob := [
    ⟨48, some ⟨⟨size121, method178⟩, 1.01e-10, 9.225e-6, 0.4, 6.45e-10, 2783, 0.962,
      ⟨⟨size119, method176⟩, 2, 0.0031, 0.99, 3.22e-12⟩⟩,
     [⟨⟨size119, method176⟩, 2, 7.62e-6, 0.99, 6.7e-12⟩]⟩,
    ⟨49, some ⟨⟨size121, method178⟩, 1.01e-10, 9.223e-6, 0.4, 4.67e-8, 2783, 0.962,
      ⟨⟨size119, method176⟩, 2, 0.0031, 0.99, 2.33e-10⟩⟩,
     [⟨⟨size119, method176⟩, 2, 7.62e-6, 0.99, 4.84e-10⟩]⟩]
  alice := [
    ⟨3, none, [⟨⟨size121, method179⟩, 3, 7.62e-6, 0.99, 2.09e-12⟩]⟩]
  walk := [⟨⟨size121, method180⟩, 2, 7.62e-6, 0.99, 4.62e-12⟩]
  negation := (3.818e-9, 4.218e-7)
  origin := (8.012e-7, 1.299e-11)
  valid := by decide +kernel

def rounds0 : List Round := [
  round0, round1, round2, round3, round4, round5, round6, round7, round8, round9,
  round10, round11, round12, round13, round14, round15, round16, round17, round18, round19,
  round20, round21, round22, round23, round24, round25, round26, round27, round28, round29]

end EKEX.Numbers
