import Seal.EntryList
set_option maxRecDepth 100000
namespace Seal
theorem ok6 : e6.all Ent.check := by decide +kernel
theorem ok13 : e13.all Ent.check := by decide +kernel
theorem ok20 : e20.all Ent.check := by decide +kernel
end Seal
