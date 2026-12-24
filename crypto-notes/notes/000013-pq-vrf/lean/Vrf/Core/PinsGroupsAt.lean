import Vrf.Core.Witness.GroupsAt
/-! # The witnesses for many users, tags and committees, pinned: the theorems -/
namespace Vrf.Core
theorem pinsGroupRules : Table.GroupRules ∧ Table.GroupCosts := ⟨Table.groupRules, Table.groupCosts⟩
theorem groupsAt : Table.GroupsAt := Table.groupsAt
end Vrf.Core
