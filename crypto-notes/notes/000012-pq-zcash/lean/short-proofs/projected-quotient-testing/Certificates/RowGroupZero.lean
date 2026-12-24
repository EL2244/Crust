import ProjectedQuotients.KernelChecker
set_option maxRecDepth 100000
namespace ProjQuotientTest
def g0_0 : List Row := [
  ⟨230685,413,32,1,729,4,3,4,174,.unpacked 73 211 (73*(58040098*2^96)) ((58040098*2^96)^73),.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,316,316⟩,
  ⟨230685,413,32,1,729,354,3,4,174,.long 1,.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,176,175⟩,
  ⟨230685,413,32,1,729,354,3,4,174,.long 210,.independent 230685 13,(1,128),(1,125),(1,108),(23487395,153),(26423320,150),4,349,176,175⟩]
theorem g0_0_ok : g0_0.all Row.check := by decide +kernel
def group0 : List Row := g0_0
theorem group0_ok : group0.all Row.check := by
  simp only [group0, List.all_append, Bool.and_self, g0_0_ok]
end ProjQuotientTest
