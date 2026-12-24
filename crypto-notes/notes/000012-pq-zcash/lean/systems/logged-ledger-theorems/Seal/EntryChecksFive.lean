import Seal.EntryList
set_option maxRecDepth 100000
namespace Seal
theorem ok5 : e5.all Ent.check := by decide +kernel
theorem ok12 : e12.all Ent.check := by decide +kernel
theorem ok19 : e19.all Ent.check := by decide +kernel
end Seal
