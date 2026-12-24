import Seal.EntryList
set_option maxRecDepth 100000
namespace Seal
theorem ok2 : e2.all Ent.check := by decide +kernel
theorem ok9 : e9.all Ent.check := by decide +kernel
theorem ok16 : e16.all Ent.check := by decide +kernel
end Seal
