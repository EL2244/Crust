import BenchmarkShapeBudgets
/-! Certificates for the two 130-bit wraps over 148-bit merge proofs, the two-to-one merge at the higher rate, and the wallet proof of a payment. -/
namespace CorrAgreeCount
theorem wrap1 : ShapeOK 130 12 1 456 [⟨6,15,34,24,127531,2685,23467,40438728⟩, ⟨5,15,21,20,17699,2965,115335,219406811⟩] := by decide +kernel
theorem wrap2 : ShapeOK 130 11 1 360 [⟨6,18,22,21,182334,1501,47522,45786047⟩, ⟨4,17,17,23,28297,1524,120124,117430614⟩] := by decide +kernel
theorem pair : ShapeOK 128 12 1 512 [⟨6,11,70,19,48469,3987,11795,32673655⟩, ⟨5,11,32,17,5788,3751,42486,110675817⟩] := by decide +kernel
theorem payment : ShapeOK 132 10 1 188 [⟨6,12,40,18,22199,5029,37126,119753751⟩, ⟨4,12,26,18,4465,1351,32257,27944266⟩] := by decide +kernel
example : ¬ ShapeOK 131 11 1 360 [⟨6,18,22,21,182334,1501,47522,45786047⟩, ⟨4,17,17,23,28297,1524,120124,117430614⟩] := by decide +kernel
#print axioms wrap1
#print axioms wrap2
#print axioms pair
#print axioms payment
end CorrAgreeCount
