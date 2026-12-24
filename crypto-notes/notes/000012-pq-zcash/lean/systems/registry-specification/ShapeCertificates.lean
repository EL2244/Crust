import BenchmarkShapeBudgets
/-! Round errors of at most 2^-132 for every set of proof parameters in the registry design.
Written by code/systems/registry-specification/certificates.py. -/
namespace CorrAgreeCount.Registry
/-- wallet, 2 inputs, scale S -/
theorem walletS2 : ShapeOK 132 11 1 484 [⟨6,12,49,17,39427,4341,22104,61534164⟩, ⟨4,13,26,18,10145,3161,66394,145654751⟩] := by decide +kernel
/-- one more bit fails -/
example : ¬ ShapeOK 133 11 1 484 [⟨6,12,49,17,39427,4341,22104,61534164⟩, ⟨4,13,26,18,10145,3161,66394,145654751⟩] := by decide +kernel
/-- wallet, 4 inputs, scale S -/
theorem walletS4 : ShapeOK 132 12 1 616 [⟨6,13,44,18,59608,4884,29540,100157170⟩, ⟨4,13,27,18,11666,2906,55124,102750168⟩] := by decide +kernel
/-- wallet, 8 inputs, scale S -/
theorem walletS8 : ShapeOK 132 12 1 424 [⟨6,15,35,21,124780,2041,18771,24577429⟩, ⟨5,13,25,21,9310,2751,60548,106765144⟩] := by decide +kernel
/-- wallet, 2 inputs, scale L -/
theorem walletL2 : ShapeOK 132 11 1 504 [⟨6,12,49,19,40233,4705,23477,70866606⟩, ⟨4,13,26,19,10353,3122,64258,128605586⟩] := by decide +kernel
/-- wallet, 4 inputs, scale L -/
theorem walletL4 : ShapeOK 132 12 1 324 [⟨6,13,44,20,61137,4871,28725,89706694⟩, ⟨5,13,24,22,7971,2779,68580,132324209⟩] := by decide +kernel
/-- wallet, 8 inputs, scale L -/
theorem walletL8 : ShapeOK 132 12 1 472 [⟨6,15,36,19,133511,2679,23682,40709596⟩, ⟨5,13,26,18,10018,3537,75230,170547520⟩] := by decide +kernel
/-- small merge and wrap -/
theorem small : ShapeOK 132 12 1 404 [⟨6,13,46,21,69807,3436,18554,44260722⟩, ⟨5,13,25,20,9087,3061,69020,135466831⟩] := by decide +kernel
/-- large merge -/
theorem large : ShapeOK 132 15 1 392 [⟨6,12,107,19,209743,3060,6395,13596867⟩, ⟨4,12,46,20,34378,5061,27744,90013037⟩, ⟨4,12,28,18,6698,3178,54440,110949720⟩] := by decide +kernel
/-- terminal wrap -/
theorem terminal : ShapeOK 132 11 1 416 [⟨6,14,35,20,61791,2746,25496,44929118⟩, ⟨4,13,25,21,9221,3541,78678,178666913⟩] := by decide +kernel
/-- third wrap -/
theorem third : ShapeOK 132 11 1 416 [⟨6,16,28,19,110562,1419,23574,23207970⟩, ⟨4,15,21,20,16905,2056,83751,110514119⟩] := by decide +kernel
/-- terminal wrap after it -/
theorem thirdTerminal : ShapeOK 132 11 1 312 [⟨6,17,23,27,122743,1114,27396,19585607⟩, ⟨4,17,17,24,26351,744,63039,30220372⟩] := by decide +kernel
/-- tile certificate, shard -/
theorem tileShard : ShapeOK 132 15 1 260 [⟨6,12,96,18,161884,680,1653,726322⟩, ⟨4,11,51,18,20848,2146,10757,16027187⟩, ⟨4,10,34,15,3004,1877,21770,26219606⟩] := by decide +kernel
/-- tile certificate, merge -/
theorem tileMerge : ShapeOK 132 15 1 480 [⟨6,12,118,18,243733,3000,5950,11457678⟩, ⟨4,11,58,18,30206,3976,15639,39850591⟩, ⟨4,10,38,15,4318,4014,36184,93094555⟩] := by decide +kernel
/-- tile certificate, wrap -/
theorem tileWrap : ShapeOK 132 12 1 440 [⟨6,15,35,24,127133,1339,12091,11240866⟩, ⟨5,15,22,22,17825,364,14779,3730151⟩] := by decide +kernel
/-- tile certificate, terminal wrap -/
theorem tileTerminal : ShapeOK 132 11 1 400 [⟨6,14,36,19,61466,1323,12708,11659615⟩, ⟨4,14,23,21,12268,1495,45966,44130214⟩] := by decide +kernel
#print axioms walletS2
#print axioms walletS4
#print axioms walletS8
#print axioms walletL2
#print axioms walletL4
#print axioms walletL8
#print axioms small
#print axioms large
#print axioms terminal
#print axioms third
#print axioms thirdTerminal
#print axioms tileShard
#print axioms tileMerge
#print axioms tileWrap
#print axioms tileTerminal
end CorrAgreeCount.Registry
