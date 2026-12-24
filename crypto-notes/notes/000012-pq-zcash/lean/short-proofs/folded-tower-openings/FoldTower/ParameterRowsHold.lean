import FoldTower.IntegerRowTest
import FoldTower.ParameterRows
set_option maxRecDepth 100000
namespace FoldTowerTests
theorem rows_hold : rows.length = 31 ∧ ∀ x ∈ rows, x.Holds :=
  ⟨rfl, Row.sound_all (ths := [
    [],
    [1, 1, 459, 435579923960018],
    [1, 1, 401, 393437058721736],
    [1, 1, 361, 363499345863221],
    [1, 1, 1, 1, 1, 648, 4307487561, 564385616211652],
    [1, 1, 1398, 1005074441892090],
    [1, 1, 473579560222380],
    [1, 1, 1, 1, 1, 603, 4051567097, 534933830979516],
    [1, 1, 1599, 1111958869372054],
    [1, 1, 1213, 903622248850417],
    [1, 1, 1, 1, 1, 603, 4051137911, 534884247934032],
    [1, 1, 1625, 1125274348959834],
    [1, 1, 1364, 986902574574284],
    [1, 1, 1, 1, 1, 699, 4596451637, 597378746065175],
    [1, 1, 1629, 1127665250528330],
    [1, 1, 1445, 1030278352260024],
    [1, 1, 1, 1, 1, 702, 4612222711, 599171841444189],
    [1, 1, 466, 440951861319555],
    [1, 1, 1570, 1096777127699717],
    [1, 1, 1302147548509829],
    [1, 1, 1, 1, 1, 701, 4609338615, 598843990907366],
    [1, 1, 1837, 1233745492652283],
    [1, 1, 401, 393940497110026],
    [1, 1, 295, 313017528153027],
    [1, 1, 1, 1, 1, 698, 4590543325, 596706801576664],
    [1, 1, 1798, 1213986733726503],
    [1, 1, 1625, 1125274348959834],
    [1, 1, 362, 364500928653954],
    [],
    [],
    []]
  ) (by decide) (by decide +kernel)⟩

theorem leaves_hold : leaves.length = 2 ∧ ∀ x ∈ leaves, x.Holds :=
  ⟨rfl, fun x hx => Leaf.sound (List.all_eq_true.1 (by decide +kernel : leaves.all Leaf.check = true) x hx)⟩

/-- The worst round of the history proof's inner protocol: list 33, roots 2^31. -/
theorem history_inner : Bits (33 * (2 ^ 31 / 2 ^ 192)) 0 15590 :=
  bits_of (u := 33 * (2 ^ 31 / 2 ^ 192)) (by decide +kernel) (le_of_eq (by push_cast; rfl))

/-- The 27 levels of the `values` way have A < 1.09 √(k n). -/
theorem rows_ratio : (rows.filter fun x => x.wn matches .values ..).length = 27 ∧
    ∀ x ∈ rows.filter fun x => x.wn matches .values .., 10000 * x.A ^ 2 < 11881 * (x.k * x.n) := by
  decide +kernel
end FoldTowerTests
