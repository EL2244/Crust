import ProjectedQuotients.KernelChecker
set_option maxRecDepth 100000
namespace ProjQuotientTest
/-- The running example with 95 classes (by classes alone), 78 samples from one set, packed,
and 82 packed samples from sets of the size of a class (by the bound for one set, which is weaker). -/
def moreRows : List Row := [
  ⟨230685,413,32,1,729,4,3,4,174,.classes 95 211 (95*(44739242*2^96)) ((44739242*2^96)^95),.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,176,175⟩,
  ⟨230685,413,32,1,729,4,3,4,174,.one 78 53 (2^128-2^65),.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,316,316⟩,
  ⟨230685,413,32,1,729,4,3,4,174,.one 82 53 (51746593*2^96),.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,316,316⟩]
theorem moreRows_ok : moreRows.all Row.check := by decide +kernel
end ProjQuotientTest
