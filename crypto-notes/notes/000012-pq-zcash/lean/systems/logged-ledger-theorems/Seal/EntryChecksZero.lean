import Seal.EntryList
set_option maxRecDepth 100000
namespace Seal
theorem ok0 : e0.all Ent.check := by decide +kernel
theorem ok7 : e7.all Ent.check := by decide +kernel
theorem ok14 : e14.all Ent.check := by decide +kernel
end Seal
