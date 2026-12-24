import Seal.EntryList
set_option maxRecDepth 100000
namespace Seal
theorem ok1 : e1.all Ent.check := by decide +kernel
theorem ok8 : e8.all Ent.check := by decide +kernel
theorem ok15 : e15.all Ent.check := by decide +kernel
end Seal
