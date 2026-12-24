import ProjectedQuotients.KernelChecker
/-! Written by code/short-proofs/projected-quotient-testing/lean_rows.py. -/
set_option maxRecDepth 100000
namespace ProjQuotientTest
def tableRows_0 : List Row := [
  ⟨1048576,623,20,2,904,691,2,6,254,.long 1,.distinct 1048576 11,(1,121),(39614081257132168796771975168,210),(1,112),(30242305,140),(19452337,147),9,509,256,255⟩,
  ⟨49152,232,16,2,326,249,3,8,90,.long 113,.distinct 49152 16,(1,140),(1,120),(851700,136),(33250230,145),(21387082,152),11,181,92,91⟩,
  ⟨7340032,447,32,2,609,4,1,4,137,.classes 110 46 (93*2^121+17*2^122) (2^13327),.independent 8388608 8,(1,162),(1,118),(1,110),(33354022,143),(21453843,150),5,10,139,138⟩,
  ⟨1507328,1164,32,1,2582,4,3,4,538,.one 201 44 (2^128-2^65),.strata [(65536,1),(131072,11)],(1,226),(1,125),(1,110),(23471093,153),(26404980,150),1,28,1101,1099⟩]
theorem tableRows_0_ok : tableRows_0.all Row.check := by decide +kernel
/-- The four sets of Appendix A, with the error of the sample at 121, 140, 162 and 226 bits. -/
def tableRows : List Row := tableRows_0
theorem tableRows_ok : tableRows.all Row.check := by
  simp only [tableRows, List.all_append, Bool.and_self, tableRows_0_ok]
end ProjQuotientTest
