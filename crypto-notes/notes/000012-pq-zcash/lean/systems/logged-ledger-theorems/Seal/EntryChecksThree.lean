import Seal.EntryList
set_option maxRecDepth 100000
namespace Seal
theorem ok3 : e3.all Ent.check := by decide +kernel
theorem ok10 : e10.all Ent.check := by decide +kernel
theorem ok17 : e17.all Ent.check := by decide +kernel
end Seal
