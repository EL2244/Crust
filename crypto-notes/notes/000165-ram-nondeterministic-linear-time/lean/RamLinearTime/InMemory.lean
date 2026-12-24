import RamLinearTime.InMemory.Speedup

/-! # The two conventions for the input

The machine of Definition 4.1 and the library's machine simulate each other with a constant number of steps for each step. The
speedup for the paper's machine is in `InMemory/Speedup.lean`. -/

namespace RamLinearTime

open InMemory in
/-- **Definition 4.1.** -/
theorem conventionsCompared : ConventionsCompared :=
  ⟨DTIME_subset.antisymm subset_DTIME, NTIME_subset.antisymm subset_NTIME, fun _ => ⟨InMemory.Easy.library, InMemory.Easy.of_library⟩⟩

end RamLinearTime
