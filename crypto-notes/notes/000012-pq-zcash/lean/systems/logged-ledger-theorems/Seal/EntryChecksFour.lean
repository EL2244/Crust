import Seal.EntryList
set_option maxRecDepth 100000
namespace Seal
theorem ok4 : e4.all Ent.check := by decide +kernel
theorem ok11 : e11.all Ent.check := by decide +kernel
theorem ok18 : e18.all Ent.check := by decide +kernel
end Seal
